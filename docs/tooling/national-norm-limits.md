# 核对全国规范库中达到旧长度上限的字段

[旧抽取器](https://github.com/lean-cn-law/lean-cn-law/blob/1c6b5c83afadd8304f5185c3c7bc8c958fc67050/scripts/national_norm_extract.py#L243-L275)曾按固定长度截取字符串，并只保留前六项条件或例外。[抽取器修复](https://github.com/lean-cn-law/lean-cn-law/pull/1213)后，已有数据仍需回查。[存量核对原帖](https://github.com/lean-cn-law/lean-cn-law/issues/2638)列举了两个字段不完整的例子。

在仓库根目录运行以下命令。镜像须检出[固定提交](https://github.com/lexifina/china-law/tree/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f)，包含宪法、法律和决定目录。程序只读本地文件和本地 Git 对象，无需调用模型或构建 Lean。

```sh
python scripts/national_norm_limits.py --mirror /path/to/china-law > limits.json
python -m unittest scripts.tests.test_national_norm_limits
```

查哪些列表的前六项与原文依次相符，后面还有其他项：

```sh
python - <<'PY'
import json
from pathlib import Path

report = json.loads(Path("limits.json").read_bytes())
for row in report["records"]:
    for hit in row["signals"]:
        if hit["status"] == "prefix":
            print(row["title"], row["lean"], row["rank"], hit["field"], hit["remaining_items"])
PY
```

## 怎样复核一条记录

1. 按 `lean` 和从 1 开始的款内序号 `rank` 找到规则。核对 `effective_date`、镜像文件 `source`、款首行 `source_line` 和整款 `paragraph`。文件摘要 `source_sha256` 包含源文件元数据。
2. 对照 `rule` 和 `signals`。同一规则可有多项提示，只出一条记录。字符按 Python 字符串长度计，列表成员的 `item` 从 1 开始。字符数碰到上限只能作为线索。去空白后与整款相同的值标为 `whole_paragraph`。
3. 列表比较只去掉每项开头的项号和末尾的分号或句号。要求从第一项起连续编号、每项一行、内容和顺序相同。六项与全部列项相符记为 `complete`，与前六项相符且有后续项记为 `prefix`，`remaining_items` 给出后续内容。改写、合并、缺号、嵌套多行等不能直接对齐的情况记为 `review`，留给人判断。
4. `numeric` 给出数值与罚则目录行号，未关联时为 `null`。同一款可以有多条规则。程序逐一核对目录实际导出的字段，要求每行只对应一条规则。若 `includes_scope` 为假，该行未导出适用范围，不能推断适用范围也进入了目录。

## 可核对的边界

工具还会从全部规则反查目录。罚则必须入选，其他规则按金额和引文中的数值信号筛选。[旧目录](https://github.com/lean-cn-law/lean-cn-law/blob/1c6b5c83afadd8304f5185c3c7bc8c958fc67050/scripts/compile_national_norms.py#L485-L486)没有 `scope`，直接使用原引文。[新版编译器](../../scripts/compile_national_norms.py)输出 `scope`，即使为空也保留该字段，并在筛选前去除引文中的空白。同批混用两种格式、缺少应收规则或多收其他规则均会报错，即使总行数相同。

以[主干快照](https://github.com/lean-cn-law/lean-cn-law/tree/00454c4fa1791b3aa09af8c66c9bd26da5283b9d)为例：

- 刑法第 140 条第一款在目录第 5819 行，同时命中数额和引文两处上限。生态环境法典第 1242 条第一款第二条规则的主体命中上限，末部法名可与同条规则的引文对照。
- 道路交通安全法第 99 条第一款在目录第 2547 行，条件列表与前六项相符，原文还有两项。公司法第 162 条第一款的例外列表则与全部六项相符。
- 同一版的野生动物保护法第 53 条第二款在目录第 5530 行，引文恰好有 220 个字符，去空白后覆盖整款。

工具按生成器的单行语法读取规则，复用原校验器逐条核验，并在内存中按法重新生成模块，与检出文件逐字节比对。镜像、目录、计数或生成格式不一致时，程序报错退出，不输出部分清单。该检查不替代 Lean 构建和公理审计。

复核时还需判断后续项是否属于该条规则、是否另有规则承载。没有旧抽取记录时，不能只凭字段长度确定原因。程序不补写字段、不改生成文件，也不判断法律本身是否存在缺陷。
