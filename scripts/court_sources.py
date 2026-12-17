"""Deterministic extraction of official legal text, scoped by source body and text markers."""
from __future__ import annotations

import hashlib
import re
import ssl
import subprocess
import urllib.parse
import urllib.request
from dataclasses import dataclass
from html.parser import HTMLParser

OFFICIAL_HOSTS = {"jdjc.mof.gov.cn", "rsj.beijing.gov.cn", "www.bjdch.gov.cn",
                   "www.court.gov.cn", "court.gov.cn", "cicc.court.gov.cn", "ipc.court.gov.cn",
                   "hrss.jl.gov.cn", "jtyst.jl.gov.cn",
                   "fgk.chinatax.gov.cn", "www.gov.cn", "www.hengqin.gov.cn", "www.sdcourt.gov.cn", "xzfg.moj.gov.cn",
                   "www.ssf.gov.cn", "nync.ln.gov.cn", "www.mee.gov.cn", "chinajob.mohrss.gov.cn",
                   "www.beijing.gov.cn", "www.guide.gov.cn", "jiangsu.chinatax.gov.cn", "rsj.liaoyuan.gov.cn", "www.mof.gov.cn", "rsj.sh.gov.cn", "app.www.gov.cn", "www.shanghai.gov.cn", "www.mohrss.gov.cn", "www.mct.gov.cn", "hrss.zs.gov.cn", "www.sz.gov.cn"}
# 官方来源默认只接受 HTTPS。个别官方站点对正常校验证书的 TLS 客户端不提供
# 可用握手：2026-12-17 实测，www.npc.gov.cn 的首页与文章页在带 SNI 的 HTTPS
# 请求下均返回 TLS alert 40（sslv3 alert handshake failure），而同一文章页的
# 明文 HTTP 返回 200 与完整正文。更换曲线、降低安全等级均未改变该结果；
# 对这些页面而言，明文 HTTP 是实测可用的取文方式。
#
# 复现（Python 3.12.10 / OpenSSL 3.0.16；独立 OpenSSL 3.5.7 的 s_client 结果相同）：
#   curl.exe -sv --max-time 20 https://www.npc.gov.cn/ -o NUL
#     -> curl: (35) schannel: next InitializeSecurityContext failed:
#        SEC_E_ILLEGAL_MESSAGE (0x80090326)
#   python -c "import urllib.request; urllib.request.urlopen('https://www.npc.gov.cn/')"
#     -> URLError: <urlopen error [SSL: SSLV3_ALERT_HANDSHAKE_FAILURE] sslv3 alert handshake failure>
#   curl.exe -s -o NUL -w "%{http_code} %{size_download}\n" \
#       http://www.npc.gov.cn/c2/c30834/202011/t20201119_308800.html
#     -> 200 48085
# 带 SNI 时试过 ECDH 曲线 prime256v1/secp384r1/secp521r1/X25519/secp256k1/ffdhe2048/
# ffdhe3072、TLS 1.0 至 1.3、SECLEVEL=1/0 以及 10 个单套件，全部 alert 40；
# 不带 SNI 虽能握手，但证书 SAN 只有 *.icloudshield.com，校验 www.npc.gov.cn
# 失败，带 Host 的 GET 也读超时、0 字节。
#
# 因此这里只登记确需明文取文的完整 URL：按原样精确匹配，不匹配域名、前缀或
# 通配符，也不做任何规范化。_validate_url 只对登记项放行 http（无凭据、端口
# None/80），重定向目标同样走该校验；明文来源在 _check_pin 中还必须带正文
# SHA-256，缺 pin 直接拒绝。专题 PR 只向本集合各加一行 URL。
PLAINTEXT_OFFICIAL_SOURCES: frozenset[str] = frozenset()
DEFAULT_BODY_SELECTORS = ("class:txt_txt", "id:zoom", "class:TRS_Editor")
BLOCKS = {"article", "blockquote", "br", "div", "h1", "h2", "h3", "h4", "h5",
          "h6", "li", "p", "section", "td", "th"}
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta",
        "param", "source", "track", "wbr"}
IGNORED = {"script", "style", "noscript", "template"}
NUMERAL = r"[零〇一二三四五六七八九十百千万两0-9]+"
ARTICLE = re.compile(rf"^(第{NUMERAL}条(?:之{NUMERAL})?)\s*")
HEADING = re.compile(r"^(?:附则|[一二三四五六七八九十]+[、．.]\s*[^。；]{1,36}|第[一二三四五六七八九十]+[章节编]\s*[^。；]{0,36})$")
WHITESPACE = re.compile(r"[\t\n\r\f \u3000\u00a0]+")


@dataclass(frozen=True)
class OfficialSource:
    url: str
    start_marker: str
    end_marker: str
    body_selector: str | None = None
    start_occurrence: int | None = None
    end_occurrence: int | None = None
    expected_text_sha256: str | None = None
    mark_headings: bool = True
    pdf_running_lines: tuple[str, ...] = ()
    pdf_paragraph_starts: tuple[str, ...] = ()


def _key(value: str) -> str:
    return WHITESPACE.sub("", value)


class _BodyParser(HTMLParser):
    def __init__(self, selector: str):
        super().__init__(convert_charrefs=True)
        kind, sep, key = selector.partition(":")
        if not sep or kind not in ("class", "id") or not key:
            raise ValueError(f"Unsupported body selector: {selector!r}")
        self.kind, self.key = kind, key
        self.matches = 0
        # HTMLParser reports markup inside template and noscript. Track those
        # subtrees even before entering a body, separately from its open tags.
        self.ignored: list[str] = []
        self.stack: list[str] = []
        self.lines: list[str] = []
        self.current: list[str] = []

    def _flush(self) -> None:
        # Whitespace from source layout is not document wording. Preserve
        # punctuation, typography and all non-whitespace codepoints exactly.
        line = WHITESPACE.sub(" ", "".join(self.current)).strip()
        if line:
            self.lines.append(line)
        self.current.clear()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag in IGNORED:
            self.ignored.append(tag)
            return
        if self.ignored:
            return
        value = dict(attrs).get(self.kind) or ""
        matches = self.key in value.split() if self.kind == "class" else self.key == value
        if matches and tag not in VOID:
            # A second matching container is ambiguous even inside the first.
            self.matches += 1
        elif not self.stack:
            return
        if tag in BLOCKS:
            self._flush()
        if tag not in VOID:
            self.stack.append(tag)

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in VOID:
            self.handle_endtag(tag)

    def handle_endtag(self, tag: str) -> None:
        if self.ignored:
            if tag == self.ignored[-1]:
                self.ignored.pop()
            return
        if tag not in self.stack:
            return
        if tag in BLOCKS:
            self._flush()
        while self.stack.pop() != tag:
            pass
        if not self.stack:
            self._flush()

    def handle_data(self, data: str) -> None:
        if self.stack and not self.ignored:
            self.current.append(data)

    def close(self) -> None:
        super().close()
        self._flush()


def official_paragraphs(raw: str, selector: str | None = None) -> list[str]:
    """Return official content-body blocks; never fall back to page-wide text."""
    for candidate in (selector,) if selector else DEFAULT_BODY_SELECTORS:
        parser = _BodyParser(candidate)
        parser.feed(raw)
        parser.close()
        if parser.matches == 1 and parser.lines:
            if parser.stack:
                raise ValueError(f"Unclosed body selector: {candidate}")
            return parser.lines
        if parser.matches > 1:
            raise ValueError(f"Non-unique official body selector {candidate!r}")
    raise ValueError(f"No official content body for {selector or DEFAULT_BODY_SELECTORS!r}")


def _select(lines: list[str], marker: str, occurrence: int | None, start: int = 0) -> int:
    key = _key(marker)
    if not key or occurrence is not None and occurrence < 1:
        raise ValueError(f"Invalid marker or occurrence: {marker!r}, {occurrence!r}")
    matches = [i for i in range(start, len(lines)) if _key(lines[i]).startswith(key)]
    if occurrence is None and len(matches) == 1:
        return matches[0]
    if occurrence is not None and occurrence <= len(matches):
        return matches[occurrence - 1]
    raise ValueError(f"Marker {marker!r}, occurrence {occurrence!r}, matches {len(matches)}")


def extract_official_text(source: OfficialSource, raw: str) -> str:
    lines = official_paragraphs(raw, source.body_selector)
    first = _select(lines, source.start_marker, source.start_occurrence)
    last = _select(lines, source.end_marker, source.end_occurrence, first)
    result = []
    for line in lines[first:last + 1]:
        line = ARTICLE.sub(r"\1 ", line).rstrip()
        if source.mark_headings and HEADING.fullmatch(line):
            line = "## " + line
        result.append(line)
    return _check_pin(source, "\n\n".join(result) + "\n")


def _check_pin(source: OfficialSource, text: str) -> str:
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    if urllib.parse.urlsplit(source.url).scheme == "http" and not source.expected_text_sha256:
        raise ValueError(
            f"Plaintext official source requires a body pin (expected_text_sha256): {source.url}"
        )
    if source.expected_text_sha256 and digest != source.expected_text_sha256:
        raise ValueError(f"Official source text drift at {source.url}: {digest}")
    return text


def extract_official_pdf_text(source: OfficialSource, raw: str) -> str:
    """Unwrap a pinned, single-column Chinese PDF without rewriting its punctuation."""
    if not source.pdf_running_lines or not source.expected_text_sha256:
        raise ValueError(f"PDF text requires running lines and a body pin: {source.url}")
    running = {_key(line) for line in source.pdf_running_lines}
    lines = [_key(line) for line in raw.splitlines() if _key(line)]
    blocks: list[str] = []
    for line in lines:
        if line in running or re.fullmatch(r"-[0-9]+-", line):
            continue
        if (ARTICLE.match(line) or re.match(rf"^（{NUMERAL}）", line)
                or line.startswith(source.pdf_paragraph_starts) or not blocks):
            blocks.append(line)
        else:
            blocks[-1] += line
    first = _select(blocks, source.start_marker, None)
    last = _select(blocks, source.end_marker, None, first)
    body = [ARTICLE.sub(r"\1 ", block) for block in blocks[first:last + 1]]
    return _check_pin(source, "\n\n".join(body) + "\n")


def _validate_url(url: str) -> None:
    parts = urllib.parse.urlsplit(url)
    if parts.scheme == "http":
        # 明文来源只认精确登记的完整 URL，独立于 OFFICIAL_HOSTS，避免为单个
        # 页面放开整个域名；默认端口 :80 的写法须作为另一条完整 URL 单独登记。
        if (url not in PLAINTEXT_OFFICIAL_SOURCES
                or parts.username is not None or parts.password is not None
                or parts.port not in (None, 80)):
            raise ValueError(f"Unsupported official source URL: {url}")
        return
    if parts.scheme != "https" or parts.hostname not in OFFICIAL_HOSTS or (
        parts.username or parts.password or parts.port not in (None, 443)
    ):
        raise ValueError(f"Unsupported official source URL: {url}")


class _OfficialRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        _validate_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def fetch_official_html(url: str) -> str:
    _validate_url(url)
    req = urllib.request.Request(url, headers={"User-Agent": "lean-cn-law corpus fetch"})
    handlers = [_OfficialRedirectHandler]
    if urllib.parse.urlsplit(url).hostname == "www.sz.gov.cn":
        # The gazette server fails to negotiate the default X25519 group.
        context = ssl.create_default_context()
        context.set_ecdh_curve("prime256v1")
        handlers.append(urllib.request.HTTPSHandler(context=context))
    with urllib.request.build_opener(*handlers).open(req, timeout=30) as response:
        _validate_url(response.geturl())
        if response.headers.get_content_type() not in ("text/html", "application/xhtml+xml"):
            raise ValueError(f"Expected official HTML at {url}")
        return response.read().decode(response.headers.get_content_charset() or "utf-8-sig")


def fetch_official_text(source: OfficialSource) -> str:
    if source.pdf_running_lines:
        _validate_url(source.url)
        req = urllib.request.Request(source.url, headers={"User-Agent": "lean-cn-law corpus fetch"})
        with urllib.request.build_opener(_OfficialRedirectHandler).open(req, timeout=30) as response:
            _validate_url(response.geturl())
            raw = response.read()
        if not raw.startswith(b"%PDF-"):
            raise ValueError(f"Expected official PDF at {source.url}")
        result = subprocess.run(
            ["pdftotext", "-layout", "-enc", "UTF-8", "-", "-"],
            input=raw, stdout=subprocess.PIPE, check=True, timeout=30,
        )
        return extract_official_pdf_text(source, result.stdout.decode("utf-8"))
    return extract_official_text(source, fetch_official_html(source.url))
