/* Imports saved whole-question human comments into the current page. */
(() => {
  "use strict";

  const maxFiles = 24;
  const maxFileBytes = 2 * 1024 * 1024;
  const maxSelectionBytes = 8 * 1024 * 1024;
  const maxComments = 1000;
  const maxSources = 256;

  const scope = (batch, question) => [batch.id, batch.demo, batch.replay.schema, batch.replay.round,
    batch.sha256, question.id, question.key, question.edition ?? null];

  function matchesScope(record, expected) {
    const batch = record?.batch;
    const question = record?.question;
    const actual = [batch?.id, batch?.demo, batch?.schema, batch?.round, batch?.replay_sha256,
      question?.id, question?.key, question?.edition];
    return actual.every((value, index) => value === expected[index]);
  }

  function project(record, batch, question) {
    return {
      batch: {
        id: batch.id,
        demo: batch.demo,
        schema: batch.replay.schema,
        round: batch.replay.round,
        replay_sha256: batch.sha256,
      },
      question: { id: question.id, key: question.key, edition: question.edition ?? null, title: question.title },
      target: { kind: "question" },
      assessment: record.assessment,
      tags: [...record.tags].sort(),
      reason: record.reason,
      evidence: record.evidence,
      local: false,
    };
  }

  window.CrossRecords = ({ en, comments }) => {
    const t = (zh, english) => en ? english : zh;
    const imported = new Map();
    const importStates = new Map();

    return {
      // The question panel may be remounted while File.text() is still pending.
      importState(batch, question) {
        const key = JSON.stringify(scope(batch, question));
        if (!importStates.has(key)) importStates.set(key, { busy: false, message: "" });
        return importStates.get(key);
      },

      rows(batch, question) {
        const local = comments.whole(batch, question);
        const external = imported.get(JSON.stringify(scope(batch, question)));
        return [
          ...(local ? [{ ...local, local: true }] : []),
          ...(external ? [...external.values()].map(({ record }) => record) : []),
        ];
      },

      async add(files, batch, question) {
        if (!files.length) return t("未选择评论文件。", "No comment files selected.");
        if (files.length > maxFiles) {
          return t(`一次最多可选择 ${maxFiles} 个文件。`, `Select at most ${maxFiles} files at a time.`);
        }
        const selected = Array.from(files);
        if (selected.reduce((total, file) => total + file.size, 0) > maxSelectionBytes) {
          return t("一次所选文件的大小合计不得超过 8 MiB。", "Selected files must total at most 8 MiB.");
        }

        const expected = scope(batch, question);
        const key = JSON.stringify(expected);
        if (!imported.has(key)) imported.set(key, new Map());
        const existing = imported.get(key);
        const candidates = new Map();
        const damagedSources = new Set();
        const counts = { imported: 0, duplicates: 0, incompatible: 0, conflict: 0, damaged: 0, old: 0, limit: 0 };

        for (const file of selected) {
          if (file.size > maxFileBytes) {
            counts.limit += 1;
            continue;
          }
          let payload;
          try {
            payload = JSON.parse(await file.text());
          } catch {
            counts.damaged += 1;
            continue;
          }
          if (payload?.schema !== "cross-review-comments/1") {
            counts.incompatible += 1;
            continue;
          }
          if (!Array.isArray(payload.comments)) {
            counts.damaged += 1;
            continue;
          }
          if (payload.comments.length > maxComments) {
            counts.limit += 1;
            continue;
          }
          if (!Object.hasOwn(payload, "reviewer_id")) {
            counts.old += 1;
            continue;
          }
          const id = payload.reviewer_id;
          if (typeof id !== "string" || id.length !== 32 || !/^[0-9a-f]{32}$/.test(id)) {
            counts.damaged += 1;
            continue;
          }

          const records = payload.comments.filter(record =>
            matchesScope(record, expected) && record?.target?.kind !== "participant");
          if (!records.length) {
            counts.incompatible += 1;
            continue;
          }
          const [record] = records;
          if (records.length !== 1 || record.target?.kind !== "question" || !comments.validContents(record, question)) {
            counts.damaged += 1;
            damagedSources.add(id);
            continue;
          }
          if (id === comments.reviewerId) {
            counts.duplicates += 1;
            continue;
          }

          const normalized = project(record, batch, question);
          const signature = JSON.stringify([normalized.assessment, normalized.tags, normalized.reason, normalized.evidence]);
          if (!candidates.has(id)) candidates.set(id, []);
          candidates.get(id).push({ record: normalized, signature });
        }

        if (imported.get(key) !== existing) {
          return t("已清空本题导入，本次读取已取消。", "The imports for this question were cleared and this import was cancelled.");
        }
        for (const [id, entries] of candidates) {
          if (damagedSources.has(id)) continue;
          const first = entries[0];
          const prior = existing.get(id);
          if (entries.some(entry => entry.signature !== first.signature) || (prior && prior.signature !== first.signature)) {
            counts.conflict += 1;
          } else if (prior) {
            counts.duplicates += entries.length;
          } else if (existing.size >= maxSources) {
            counts.limit += entries.length;
          } else {
            existing.set(id, first);
            counts.imported += 1;
            counts.duplicates += entries.length - 1;
          }
        }

        return [
          t(`已导入 ${counts.imported} 条整题意见。`, `Imported ${counts.imported} whole-question comments.`),
          counts.duplicates && t(`跳过 ${counts.duplicates} 份重复文件或本页导出。`,
            `Skipped ${counts.duplicates} duplicate files or exports from this page.`),
          counts.incompatible && t(`${counts.incompatible} 份文件版本不匹配或没有本题的整题意见。`,
            `${counts.incompatible} files had an incompatible version or no whole-question comment for this question.`),
          counts.conflict && t(`${counts.conflict} 个来源存在修订冲突。若要替换，请清空本题导入后只导入所需版本。`,
            `${counts.conflict} sources had conflicting revisions. To replace a record, clear this question's imports and import only the intended revision.`),
          counts.damaged && t(`${counts.damaged} 份文件损坏，或包含无效及多条同源的整题记录。`,
            `${counts.damaged} files were damaged or contained invalid or multiple whole-question records from one source.`),
          counts.old && t(`${counts.old} 份文件缺少来源码，请从工作台重新导出。`,
            `${counts.old} files lacked a source code. Export them again from the workbench.`),
          counts.limit && t(`${counts.limit} 份文件超出导入上限。单个文件最多 2 MiB、${maxComments} 条记录，每题最多 ${maxSources} 个外部来源。`,
            `${counts.limit} files exceeded import limits. Each file may contain up to 2 MiB and ${maxComments} records, and each question can hold ${maxSources} imported sources.`),
        ].filter(Boolean).join(" ");
      },

      clear(batch, question) {
        imported.delete(JSON.stringify(scope(batch, question)));
      },
    };
  };
})();
