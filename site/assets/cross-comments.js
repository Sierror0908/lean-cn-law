/* Human comments for the cross-review workbench. State lives in this page. */
(() => {
  "use strict";

  const repo = "https://github.com/lean-cn-law/lean-cn-law/";
  const reviewerId = Array.from(window.crypto.getRandomValues(new Uint8Array(16)),
    byte => byte.toString(16).padStart(2, "0")).join("");
  const textLimit = 10000;
  const tagLabels = {
    missing_premise: ["前提缺失", "Missing premise"],
    wrong_source: ["法源有误", "Source error"],
    reasoning_error: ["推理偏差", "Reasoning error"],
    needs_evidence: ["需补材料", "More evidence"],
  };
  const englishChoices = {
    yes: "Supported by the text",
    no: "Unsupported by the text",
    depends: "Depends on specific conditions",
    duty: "Duty and corresponding liability",
    exception: "General rule and exception",
    separate: "Different circumstances",
    compatible: "Can be complied with together",
    priority: "An explicit priority rule applies",
    conflict: "Potential conflict in the same circumstances",
    model: "Reading or extraction error",
    unknown: "Insufficient material",
  };
  const bubble = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 3h16a2 2 0 0 1 2 2v12a2 2 0 0 1-2 2H10l-6 4v-4h0a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2Z M6 8h12 M6 12h8"/></svg>';
  const copyIcon = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="8" y="8" width="12" height="12" rx="2"/><path d="M16 8V6a2 2 0 0 0-2-2H6a2 2 0 0 0-2 2v8a2 2 0 0 0 2 2h2"/></svg>';

  const questionKey = (batch, question) => JSON.stringify([batch.id, batch.sha256, question.id, question.key]);
  const emptyDraft = () => ({ assessment: "", tags: [], reason: "", evidence: "" });
  const contents = ({ assessment, tags, reason, evidence }) => ({ assessment, tags, reason, evidence });
  const same = (left, right) => JSON.stringify(left) === JSON.stringify(right);

  function validContents({ assessment, tags, reason, evidence }, question) {
    return typeof assessment === "string" && assessment !== "" && Object.hasOwn(question.choices, assessment) &&
      Array.isArray(tags) && tags.length <= Object.keys(tagLabels).length &&
      tags.every(tag => typeof tag === "string" && Object.hasOwn(tagLabels, tag)) &&
      new Set(tags).size === tags.length &&
      typeof reason === "string" && reason.length > 0 && reason.length <= textLimit && reason === reason.trim() &&
      typeof evidence === "string" && evidence.length <= textLimit && evidence === evidence.trim();
  }

  function sourceURL(batch, question) {
    if (batch.demo) return null;
    if (question.sides) return repo + "discussions/1023#discussioncomment-20350745";
    return /^[1-9][0-9]*$/.test(String(question.issue)) ? repo + "issues/" + question.issue : null;
  }

  function opinionMetadata(row) {
    return {
      participant: row.participant,
      role: row.role,
      model: row.model,
      model_snapshot: row.model_snapshot ?? null,
      prompt_version: row.prompt_version,
    };
  }

  // Keep free text from creating Markdown structure, mentions, or issue references.
  function plainMarkdown(value) {
    return String(value ?? "").replaceAll("@", "＠").replace(/[\u202a-\u202e\u2066-\u2069]/g, "");
  }

  function inlineMarkdown(value) {
    return plainMarkdown(value).replaceAll("#", "＃").replace(/[\r\n\u2028\u2029]+/g, " ")
      .replace(/[\\`*_{}\[\]<>|~&!().:+=$-]/g, "\\$&");
  }

  function blockMarkdown(value) {
    const body = plainMarkdown(value);
    let ticks = 3;
    let tildes = 3;
    for (const [run] of body.matchAll(/`+|~+/g)) {
      if (run[0] === "`") ticks = Math.max(ticks, run.length + 1);
      else tildes = Math.max(tildes, run.length + 1);
    }
    const fence = ticks <= tildes ? "`".repeat(ticks) : "~".repeat(tildes);
    return `${fence}\n${body}\n${fence}`;
  }

  function shortened(value) {
    return value?.length > 160 ? `${value.slice(0, 159)}…` : value;
  }

  window.CrossComments = ({ en, onChange, modelRows, modelLabel }) => {
    const t = (zh, english) => en ? english : zh;
    const labelChoice = (key, label) => en ? englishChoices[key] ?? label : label;
    const labelTag = key => t(...tagLabels[key]);
    const savedMessage = t("已保存到当前页面。离开前请导出。", "Saved on this page. Export before leaving.");
    const saved = new Map();
    const drafts = new Map();
    const selected = new Map();
    let selectParticipant;
    let revision = 0;
    let exportedRevision = 0;
    let lastExportRevision = 0;

    function markdown(record, choices) {
      const { batch, question, target } = record;
      const line = (label, value) => `- **${label}**: ${inlineMarkdown(value)}`;
      const modelLine = opinion => [opinion.participant, opinion.role, opinion.model,
        opinion.model_snapshot, opinion.prompt_version].filter(Boolean).map(shortened).join(" / ");
      const linkParams = new URLSearchParams({ batch: batch.id, q: question.id, v: batch.replay_sha256 });
      const workbench = `https://lean-cn-law.com/${en ? "en/" : ""}cross-review.html#${linkParams}`;
      const lines = [
        `### ${t("交叉复核 · 人工评论", "Cross-review · Human comment")}`,
        ...(batch.demo ? ["", `**${t("模拟示例。请勿发布到真实复核帖。", "Simulation. Do not post to a real review thread.")}**`] : []),
        "",
        line(t("题目", "Question"), `${shortened(question.title)} (${question.id})`),
        ...(!batch.demo ? [`- [${t("交叉复核工作台原题", "Question in the cross-review workbench")}](${workbench})`] : []),
        line(t("题目版本键", "Question version key"), question.key),
        line(t("语料版本", "Corpus revision"), question.edition || t("未列明", "Unspecified")),
        line(t("批次与轮次", "Batch and round"), `${batch.id} / ${batch.round}`),
        line(t("回放 SHA-256", "Replay SHA-256"), batch.replay_sha256),
        line(t("评论对象", "Comment target"), target.kind === "question"
          ? t("整道题", "Whole question") : modelLine(target)),
        ...(target.kind === "question" && target.participants.length > 8
          ? [line(t("初审参与者人数", "Number of initial reviewers"), target.participants.length)] : []),
        ...(target.kind === "question" ? target.participants.slice(0, 8).map(opinion =>
          line(t("初审参与者", "Initial reviewer"), modelLine(opinion))) : []),
        line(t("人工判断", "Human assessment"), `${labelChoice(record.assessment, choices[record.assessment])} (${record.assessment})`),
        ...(record.tags.length ? [line(t("问题类型", "Issue types"), record.tags.map(labelTag).join(" / "))] : []),
        "",
        `**${t("复核理由", "Reasoning")}**`,
        "",
        blockMarkdown(record.reason),
      ];
      if (record.evidence) lines.push("", `**${t("依据或建议", "Evidence or suggestions")}**`, "", blockMarkdown(record.evidence));
      return lines.join("\n");
    }

    function mount(container, batch, question) {
      const key = questionKey(batch, question);
      const choices = question.choices;
      const replay = batch.replay;
      const opinions = modelRows(batch, question).map(opinionMetadata);
      const targets = new Map(opinions.map(opinion => [`participant:${opinion.participant}`, { kind: "participant", ...opinion }]));
      targets.set("question", { kind: "question", participants: opinions });
      const source = sourceURL(batch, question);

      container.innerHTML = `
        <h2 class="review-comment-header"><span class="review-comment-icon">${bubble}</span>${t("我的复核", "My review")}</h2>
        ${batch.demo ? `<p class="review-comment-intro">${t("演示题，请勿发布到真实复核帖。", "Demo only. Do not post to a live review thread.")}</p>` : ""}
        <form class="review-comment-form" id="review-comment-form">
          <div id="review-comment-scope" hidden>
            <div id="review-comment-context" aria-live="polite">
              <strong id="review-comment-heading"></strong>
              <span id="review-comment-model"></span>
            </div>
            <button type="button" id="review-comment-return">${t("返回整题", "Back to whole question")}</button>
          </div>
          <fieldset class="review-comment-field" id="review-comment-verdict">
            <legend>${t("你的判断", "Your assessment")}</legend>
            <div class="review-choices"></div>
          </fieldset>
          <label class="review-comment-field" for="review-comment-reason">${t("复核理由", "Reasoning")}
            <textarea id="review-comment-reason" rows="3" maxlength="${textLimit}" required
              placeholder="${t("哪句话支持你的判断？哪些条件会改变它？", "What supports your view? Which facts could change it?")}"></textarea>
          </label>
          <fieldset class="review-comment-field">
            <legend>${t("问题类型（可多选）", "Issues (select any)")}</legend>
            <div class="review-comment-tags">${Object.keys(tagLabels).map(tag =>
              `<label class="review-comment-tag"><input type="checkbox" value="${tag}"><span>${labelTag(tag)}</span></label>`).join("")}</div>
          </fieldset>
          <label class="review-comment-field" for="review-comment-evidence">${t("依据或建议", "Evidence or suggestions")}
            <textarea id="review-comment-evidence" rows="3" maxlength="${textLimit}"
              placeholder="${t("请区分司法解释、具体裁判和实务观察。可附公开文号或案号。", "Distinguish judicial interpretations, individual rulings and practice observations. Add public references if available.")}"></textarea>
          </label>
          <div class="review-comment-actions">
            <button type="submit" id="review-comment-save">${t("保存评论", "Save comment")}</button>
            <button type="button" id="review-comment-copy">${copyIcon}${t("复制 GitHub 评论", "Copy GitHub comment")}</button>
            ${source ? `<a class="review-comment-source" id="review-comment-source" target="_blank" rel="noopener noreferrer">${t("打开 GitHub 原帖", "Open original GitHub thread")}</a>` : ""}
          </div>
          <p class="review-comment-status" role="status" id="review-comment-status"></p>
          <textarea class="review-comment-copyFallback" id="review-comment-copy-fallback" rows="7" readonly hidden
            aria-label="${t("手动复制 Markdown", "Markdown to copy manually")}"></textarea>
        </form>`;

      const get = name => container.querySelector(`#review-comment-${name}`);
      const form = get("form");
      const scope = get("scope");
      let target = selected.get(key) ?? "question";
      if (!targets.has(target)) target = "question";
      const verdict = get("verdict");
      const reason = get("reason");
      const evidence = get("evidence");
      const status = get("status");
      const fallback = get("copy-fallback");
      const tags = [...form.querySelectorAll('input[type="checkbox"]')];
      if (source) get("source").href = source;
      const options = verdict.querySelector(".review-choices");
      for (const choice of new Set([...Object.keys(englishChoices), ...Object.keys(choices)])) {
        if (!Object.hasOwn(choices, choice)) continue;
        const label = document.createElement("label");
        const radio = document.createElement("input");
        radio.type = "radio";
        radio.name = "assessment";
        radio.value = choice;
        radio.required = true;
        label.append(radio, labelChoice(choice, choices[choice]));
        options.append(label);
      }

      const selectedChoice = () => verdict.querySelector("input:checked")?.value ?? "";
      let copyAttempt = 0;
      const draftKey = () => JSON.stringify([key, target]);
      const currentSaved = () => saved.get(key)?.get(target);
      const savedFields = () => currentSaved() ? contents(currentSaved()) : emptyDraft();

      function showStatus() {
        status.textContent = drafts.has(draftKey()) ? t("有未保存的编辑。", "There are unsaved edits.")
          : currentSaved() ? savedMessage : "";
      }

      function clearCopy() {
        copyAttempt += 1;
        fallback.value = "";
        fallback.hidden = true;
      }

      function restore() {
        const opinion = targets.get(target);
        scope.dataset.target = target;
        scope.hidden = opinion.kind === "question";
        if (scope.hidden) {
          verdict.removeAttribute("aria-describedby");
        } else {
          const label = modelLabel(opinions.findIndex(row => row.participant === opinion.participant));
          get("heading").textContent = t(`正在评论${label} 的意见`, `Commenting on ${label}`);
          get("model").textContent = `${shortened(opinion.participant)} · ${shortened(opinion.model)}`;
          verdict.setAttribute("aria-describedby", "review-comment-context");
        }
        const values = drafts.get(draftKey()) ?? savedFields();
        for (const radio of verdict.querySelectorAll("input")) radio.checked = radio.value === values.assessment;
        reason.value = values.reason;
        reason.setCustomValidity("");
        evidence.value = values.evidence;
        for (const tag of tags) tag.checked = values.tags.includes(tag.value);
        clearCopy();
        showStatus();
      }

      function values() {
        return {
          assessment: selectedChoice(),
          tags: tags.filter(tag => tag.checked).map(tag => tag.value),
          reason: reason.value,
          evidence: evidence.value,
        };
      }

      function makeRecord() {
        reason.setCustomValidity(reason.value.trim() ? "" : t("请填写复核理由。", "Enter your reasoning."));
        if (!form.reportValidity() || !Object.hasOwn(choices, selectedChoice())) return null;
        return {
          batch: { id: batch.id, demo: batch.demo, schema: replay.schema, round: replay.round, replay_sha256: batch.sha256 },
          question: { id: question.id, key: question.key, edition: question.edition ?? null, title: question.title, source_url: source },
          target: targets.get(target),
          ...values(),
          reason: reason.value.trim(),
          evidence: evidence.value.trim(),
        };
      }

      form.addEventListener("input", () => {
        reason.setCustomValidity("");
        const next = values();
        if (same(next, savedFields())) drafts.delete(draftKey());
        else drafts.set(draftKey(), next);
        clearCopy();
        showStatus();
      });

      function switchTarget(next) {
        if (!targets.has(next)) return false;
        if (next !== target) {
          target = next;
          selected.set(key, target);
          restore();
        }
        return true;
      }

      selectParticipant = participant => switchTarget(`participant:${participant}`);
      get("return").addEventListener("click", () => {
        switchTarget("question");
        (verdict.querySelector("input:checked") || verdict.querySelector("input"))?.focus();
      });

      form.addEventListener("submit", event => {
        event.preventDefault();
        const record = makeRecord();
        if (!record) return;
        const changed = !same(contents(record), savedFields());
        if (changed) {
          if (!saved.has(key)) saved.set(key, new Map());
          saved.get(key).set(target, record);
          revision += 1;
        }
        drafts.delete(draftKey());
        restore();
        if (changed) onChange?.();
      });

      get("copy").addEventListener("click", async () => {
        const record = makeRecord();
        if (!record) return;
        const comment = markdown(record, choices);
        clearCopy();
        const attempt = copyAttempt;
        const stillCurrent = () => form.isConnected && copyAttempt === attempt;
        try {
          await navigator.clipboard.writeText(comment);
          if (stillCurrent()) status.textContent = t("已复制 Markdown。请核对后自行粘贴。", "Markdown copied. Review it before pasting.");
        } catch {
          if (!stillCurrent()) return;
          status.textContent = t("请手动复制下方全文。", "Copy the full text below manually.");
          fallback.value = comment;
          fallback.hidden = false;
          fallback.focus();
          fallback.select();
        }
      });
      restore();
    }

    return {
      mount,
      selectParticipant: participant => selectParticipant?.(participant),
      reviewerId,
      tagLabel: labelTag,
      validContents,
      has: (batch, question) => saved.has(questionKey(batch, question)),
      whole: (batch, question) => saved.get(questionKey(batch, question))?.get("question") ?? null,
      exportAll() {
        lastExportRevision = revision;
        return {
          schema: "cross-review-comments/1",
          reviewer_id: reviewerId,
          comments: [...saved.values()].flatMap(records => [...records.values()]),
        };
      },
      markExported() { exportedRevision = lastExportRevision; },
      dirty: () => drafts.size > 0 || exportedRevision !== revision,
    };
  };
})();
