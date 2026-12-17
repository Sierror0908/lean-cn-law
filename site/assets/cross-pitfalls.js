/* Existing question evidence and review leads for one question and result version. */
(() => {
  "use strict";

  const repo = "https://github.com/lean-cn-law/lean-cn-law/";
  // Match the source form used by review_ledger and build_review, with ASCII GitHub anchors.
  const sourcePattern = /^(?:issues|pull|discussions)\/[1-9]\d*(?:#[\w-]+)?(?![\s\S])/;
  const note = value => typeof value === "string" ? value.trim() : "";

  function validSource(link) {
    return link && typeof link.source === "string" && sourcePattern.test(link.source);
  }

  window.CrossPitfalls = ({ question, rows, reviews, comments, t, esc, safeLink }) => {
    const section = (title, items) => items.length
      ? '<h4>' + title + '</h4><ul>' + items.map(item => '<li>' + item + '</li>').join("") + '</ul>'
      : "";
    const item = (label, value) => '<strong>' + label + '</strong> ' + esc(value);
    const publicEvidence = {
      claim: t("认领时的提示", "Claim note"),
      work: t("相关专题", "Related work"),
      opinion: t("公开意见", "Public opinion"),
      objection: t("公开异议", "Public objection"),
      self: t("作者自查", "Author's check"),
      independent: t("独立法学复核", "Independent legal review"),
      adopted: t("维护者采纳", "Maintainer adoption"),
      reopened: t("重新复核", "Reopened"),
      revision: t("模型修订", "Model revision"),
      decision: t("复核处置", "Review disposition"),
    };
    const existing = [
      [t("现有异议", "Existing objection"), question.objection],
      [t("题包说明", "Question notes"), question.summary],
      [t("题包算例（不代表已获法学复核）", "Example in the question (not a legally reviewed finding)"), question.example],
    ].filter(([, value]) => note(value)).map(([label, value]) => item(label, value));

    if (/^CnLaw(?:National)?\/(?:[A-Za-z0-9_]+\/)*[A-Za-z0-9_]+\.lean$/.test(note(question.proof))) {
      const symbol = note(question.theorems?.[0]);
      const line = Number.isSafeInteger(question.line) && question.line > 0 ? "#L" + question.line : "";
      existing.push(safeLink(repo + "blob/main/" + note(question.proof) + line,
        t("主干证明文件", "Proof file on main")) + (symbol ? ' <code>' + esc(symbol) + '</code>' : ""));
    }

    for (const link of Array.isArray(question.links) ? question.links : []) {
      if (!validSource(link) || !Object.hasOwn(publicEvidence, link.kind)) continue;
      const body = [...new Set([note(link.note), note(link.reason)].filter(Boolean))].map(esc).join(" · ");
      const reviewer = note(link.reviewer);
      const edition = note(link.edition);
      const versionLabel = edition && edition !== question.edition
        ? t("其他语料版本", "Different corpus edition")
        : t("语料版本", "Corpus edition");
      const metadata = [reviewer && esc(reviewer), edition && (versionLabel + ' <code>' + esc(edition) + '</code>')]
        .filter(Boolean).join(" · ");
      const pr = Number.isSafeInteger(link.pr) && link.pr > 0 && link.source !== "pull/" + link.pr
        ? " · " + safeLink(repo + "pull/" + link.pr, "PR #" + link.pr) : "";
      existing.push('<strong>' + publicEvidence[link.kind] + '</strong> ' + safeLink(repo + link.source, t("来源", "Source")) +
        pr + (body ? '<p>' + body + '</p>' : "") + (metadata ? '<p>' + metadata + '</p>' : ""));
    }

    const modelLeads = [];
    for (const [field, label] of [
      ["objections", t("异议", "Objection")],
      ["counterexamples", t("反例", "Counterexample")],
      ["open_questions", t("待核问题", "Open question")],
    ]) {
      const groups = new Map();
      for (const row of rows) {
        if (!Array.isArray(row[field])) continue;
        const participant = [note(row.participant), note(row.model)].filter(Boolean).join(" · ");
        for (const value of row[field]) {
          const text = note(value);
          if (!text) continue;
          if (!groups.has(text)) groups.set(text, new Set());
          if (participant) groups.get(text).add(participant);
        }
      }
      for (const [text, participants] of groups) {
        modelLeads.push(item(label, text) + (participants.size ? '<p>' + [...participants].map(esc).join(" / ") + '</p>' : ""));
      }
    }

    const humanLeads = reviews.filter(row => Array.isArray(row.tags) && row.tags.length).map(row => {
      const tags = row.tags.map(key => comments.tagLabel(key)).filter(Boolean);
      if (!tags.length) return "";
      return item(esc(tags.join(" · ")), row.reason) +
        (note(row.evidence) ? '<p>' + item(t("依据", "Evidence"), row.evidence) + '</p>' : "");
    }).filter(Boolean);

    return section(t("题包与公开复核记录", "Question and public review record"), existing) +
      section(t("模型提出的待核线索", "Model leads to check"), modelLeads) +
      section(t("本版人工标注", "Human tags for this version"), humanLeads) +
      section(t("复查方法", "How to check"), [
        t("固定法条版本和其他事实，只改一个关键条件核对边界。", "Hold the legal edition and other facts fixed, and vary one key condition.") +
          " " + safeLink(repo + "issues/1854#issuecomment-7672127671", t("上游复审案例", "Upstream review examples")),
        t("核对适用的司法解释，分别注明具体裁判、行政处罚或实务观察。", "Check applicable judicial interpretations and label decisions, penalties, and practice observations separately.") +
          " " + safeLink(repo + "discussions/1838#discussioncomment-20367700", t("上游实务反馈", "Upstream practice feedback")),
      ]);
  };

  // A lead makes the question worth revisiting. It is not a finding of error.
  window.CrossPitfalls.hasLeads = (question, models, reviews) => Boolean(
    note(question.objection) ||
    (Array.isArray(question.links) && question.links.some(link => validSource(link) &&
      ["objection", "revision", "reopened"].includes(link.kind))) ||
    models.some(model => model.objections?.length || model.counterexamples?.length || model.open_questions?.length) ||
    reviews.some(review => review.tags.length)
  );
})();
