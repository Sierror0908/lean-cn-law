# `corpus/manifest.d/` — 分片语料清单目录（Zero-Conflict Corpus Manifest Shards）

为消除多名协作者并行新增法律、行政法规、司法解释或地方规范文本时在 `corpus/manifest.json` 与 `scripts/build_skeleton.py` 上的合并冲突，所有**新增**语料登记统一采用“一法一分片文件”模式写入本目录。

## 新增语料的零冲突步骤

1. 将逐字核对后的官方文本保存至 `corpus/<corpus_id>.md`（UTF-8 无 BOM、LF 换行）。
2. 在本目录新建单个 JSON 分片文件 `corpus/manifest.d/<corpus_id>.json`（文件名必须与 `"id"` 一致）：

```json
{
  "id": "example_law",
  "department": "Economic",
  "local_file": "corpus/example_law.md",
  "china_law_path": "",
  "source_url": "https://flk.npc.gov.cn/...",
  "title_zh": "中华人民共和国示例法",
  "title_en": "Example Law of the People's Republic of China",
  "norm_level": "nationalLaw",
  "enacted_date": "2020-01-01",
  "amended_date": "2020-01-01",
  "effective_date": "2020-07-01",
  "expected_start_article": 1,
  "parent_law_id": null,
  "sha256": "<64-char-lowercase-sha256>",
  "document_number": "中华人民共和国主席令第XX号"
}
```

- 无需修改 `corpus/manifest.json`，也无需修改 `scripts/build_skeleton.py` 的 `MODULE_NAMES` 映射表——Lean 模块名默认由 `id` 按 PascalCase 自动派生（如 `example_law` 对应 `ExampleLaw`）；如需自定义合法 PascalCase 名称，可在分片中可选填写 `"module_name"`。
- 如为历史修订版归档，请在分片中填写 `"historical_edition_of": "<current_corpus_id>"`，加载器会自动归入 `historical_editions`。
- 如条文较多需要按 120 条拆分 `Part001.lean` 分片，可在分片中可选填写 `"sharded": true`。

3. 仅生成本法对应的独立骨架 Lean 文件，不触碰全局骨架聚合文件：

```bash
python scripts/build_skeleton.py --only <corpus_id>
```

4. 提交 PR 前使用专题核验命令检查（无需改动 `CnLaw/Generated/SkeletonProofs.lean`、`CorpusDigests.lean`、`reports/skeleton_audit.json`、`results/*`、`CnLaw.lean` 或 `CnLaw/AxiomAudit.lean`，这些全局聚合文件会在 PR 合入 `main` 后由 `sync-status.yml` 自动刷新）：

```bash
python scripts/verify_all.py --stage topic --base origin/main
```
