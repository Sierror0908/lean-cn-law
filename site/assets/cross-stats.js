/* Two separate samples for this exact question. Neither is a judicial outcome. */
(() => {
  "use strict";

  function share(count, total) {
    const value = 100 * count / total;
    // Keep minority shares visible even with very large model rosters.
    if (value < 0.1) return "<0.1%";
    if (value > 99.9 && count < total) return ">99.9%";
    return Number(value.toFixed(1)) + "%";
  }

  window.CrossStats = (root, { batch, question, rows, records, t, esc, judgement, summary, icons, onRecordsChange }) => {
    const state = records.importState(batch, question);
    let human = false;
    let selected = null;
    const find = id => root.querySelector("#cr-stats-" + id);
    root.innerHTML = `
      <div class="cr-stats-head">
        <h3 id="cr-stats-title">${t("判断分布", "Assessment breakdown")}</h3>
        <div class="cr-stats-switch" role="group" aria-labelledby="cr-stats-title">
          <button type="button" id="cr-stats-model">${t("模型初审", "Models")} <span>${rows.length}</span></button>
          <button type="button" id="cr-stats-human">${t("人工复核", "Human reviews")} <span></span></button>
        </div>
      </div>
      <div id="cr-stats-chart">
        <span class="cr-sample"><strong id="cr-stats-total"></strong> <span id="cr-stats-unit"></span></span>
        <div id="cr-stats-groups"></div>
      </div>
      <div id="cr-stats-reasons" hidden></div>
      <div id="cr-stats-model-note">${summary}</div>
      <p id="cr-stats-sample-note">${t("仅统计本版整题的模型初审或人工复核样本，两类分列，不代表裁判比例。", "Only model annotations or human whole-question reviews for this version, counted separately. Not a court outcome rate.")}</p>
      <p id="cr-stats-counting-note">${t("模型按本轮声明的参与者编号每题一份；编号不证明模型独立。人工评论按同版整题的页面来源码去重；重新打开页面会换码，记录数不等于人数。", "Models: one opinion per declared participant ID for this question and round; IDs do not establish model independence. Human reviews: deduplicated by page ID for this whole question and version; IDs reset on reload, so records do not establish the number of people.")}</p>
      <div id="cr-stats-import" hidden>
        <div class="cr-import-actions">
          <input type="file" id="cr-stats-files" accept=".json,application/json" multiple hidden>
          <button type="button" id="cr-stats-add">${t("导入评论 JSON", "Import comment files")}</button>
          <button type="button" id="cr-stats-clear" title="${t("仅清除本题导入", "Only clear imports for this question")}">${t("清除导入", "Clear imports")}</button>
        </div>
        <p id="cr-stats-feedback" role="status"></p>
        <p>${t("清除仅移除本题导入。", "Clearing removes only this question’s imports.")}</p>
      </div>`;

    const groups = find("groups");
    const reasons = find("reasons");
    const files = find("files");
    const modelTab = find("model");
    const humanTab = find("human");

    function showReasons(sample) {
      for (const button of groups.querySelectorAll("button")) {
        button.setAttribute("aria-expanded", String(button.dataset.choice === selected));
      }
      reasons.hidden = selected === null;
      reasons.replaceChildren();
      if (reasons.hidden) return;
      const field = (name, value) => value ? '<p><b>' + name + '</b> ' + esc(value) + '</p>' : "";
      reasons.innerHTML = sample.map((row, i) => {
        if (row.assessment !== selected) return "";
        const who = human
          ? (row.local ? t("本页已保存", "Saved here") : t("导入记录 ", "Imported record ") + (i + 1))
          : row.participant + " · " + row.model;
        const evidence = human ? row.evidence : row.sources?.join("\n");
        return '<article><strong>' + esc(who) + '</strong><p>' + esc(row.reason) + '</p>' +
          (human ? "" : field(t("异议", "Objection"), row.objections?.join("\n")) +
            field(t("反例", "Counterexample"), row.counterexamples?.join("\n"))) +
          field(t("依据", "Evidence"), evidence) + '</article>';
      }).join("");
    }

    function draw() {
      const reviews = records.rows(batch, question);
      const sample = human ? reviews : rows;
      const total = sample.length;
      const counts = new Map();
      for (const row of sample) counts.set(row.assessment, (counts.get(row.assessment) || 0) + 1);
      if (!counts.has(selected)) selected = null;
      humanTab.querySelector("span").textContent = reviews.length;
      modelTab.setAttribute("aria-pressed", String(!human));
      humanTab.setAttribute("aria-pressed", String(human));
      find("total").textContent = total;
      find("unit").textContent = human ? t("份记录", "reviews") : t("份意见", "opinions");
      find("model-note").hidden = human;
      find("import").hidden = !human;
      find("clear").hidden = !reviews.some(row => !row.local);
      find("add").disabled = find("clear").disabled = state.busy;
      find("feedback").textContent = state.message;

      groups.innerHTML = Array.from(counts, ([choice, count]) => {
        const label = judgement(question, { assessment: choice });
        return '<button class="cr-distribution-row" type="button" data-choice="' + esc(choice) +
          '" aria-controls="cr-stats-reasons" title="' + t("展开理由与依据", "Show reasons and evidence") + '">' +
          '<span>' + esc(label) + '</span><span class="cr-bar" aria-hidden="true"><i style="width:' +
          (100 * count / total) + '%"></i></span>' +
          '<span class="cr-stats-count">' + count + t(" 份", " / " + total) + '</span><strong>' +
          esc(share(count, total)) + '</strong>' + icons.down + '</button>';
      }).join("");
      if (!total) groups.textContent = human
        ? t("暂无整题复核。保存对整道题的判断，或导入其他复核者的评论。", "No whole-question reviews yet. Save one here or import comment files.")
        : t("暂无模型意见", "No model annotations");
      groups.onclick = event => {
        const btn = event.target.closest("button[data-choice]");
        if (!btn) return;
        selected = selected === btn.dataset.choice ? null : btn.dataset.choice;
        showReasons(sample);
      };
      showReasons(sample);
    }

    function switchTo(next) {
      if (next === human) return;
      human = next;
      selected = null;
      draw();
    }
    modelTab.onclick = () => switchTo(false);
    humanTab.onclick = () => switchTo(true);
    find("add").onclick = () => files.click();
    files.onchange = async () => {
      if (state.busy || !files.files.length) return;
      const picked = [...files.files];
      files.value = "";
      state.busy = true;
      state.message = t("正在核对本题版本…", "Checking this version…");
      draw();
      try {
        state.message = await records.add(picked, batch, question);
      } catch {
        state.message = t("导入未完成，请检查文件后重试。", "Import incomplete. Check the files and try again.");
      } finally {
        state.busy = false;
        onRecordsChange();
      }
    };
    find("clear").onclick = () => {
      records.clear(batch, question);
      state.message = t("已清除本题的外部记录。", "Cleared imported records for this question.");
      onRecordsChange();
      find("add").focus();
    };
    draw();
    return draw;
  };
})();
