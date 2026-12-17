# Can a Lean proof pass when a legal rule is encoded incorrectly?

Yes. Lean checks the stated proposition. The first legal rule mutation test covered only three injected errors in copies of two modules. The authors reported 0/3 detected by existing proofs and 3/3 by added assertions. This sample cannot establish a repository-wide error rate.

## What can a proof miss?

A theorem may check which legal grounds an autonomous body needs to exercise a power without checking the action assigned to that power. Swapping the labels for exercising autonomy and implementing laws and policies locally can leave that theorem true.

Mutation testing introduces a deliberate mistake in an isolated copy and asks whether existing checks reject it. Running the original and an equivalent rewrite also tests whether a new check rejects valid expressions.

## What changed in the first experiment?

The [first report](https://github.com/lean-cn-law/lean-cn-law/issues/2252#issuecomment-7736075726) compares the models with Articles 1(1) and 115 of the [2018 revision of China’s Constitution](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_175349a7be7e4765a8bbe77b6d161232.html). Line numbers refer to the copies with temporary assertions added. Each row counts one injected change.

| Sample | Model change with source text preserved | Existing proofs | First rejection by added assertion |
| --- | --- | --- | --- |
| A · WrongSubject | Attach the leadership property to another organization instead of the state | Pass | Line 232, wrong subject |
| A · WrongCoordinate | Replace the foundation property on the right of a coordination with a different property | Pass | Line 234, wrong right-hand property |
| B · WrongAction | Swap the actions for statutory autonomy and local implementation | Pass | Line 138, wrong action for the branch |

For example, the temporary assertion below expects the first two branches to exercise authority and the third to implement. Swapping the last two actions violates that expectation. The three rejections detect injected changes. They do not establish three defects in the original models.

```lean
example : functionActions.expected .ordinaryLocalPowers = [.exerciseAuthority] ∧
    functionActions.expected .statutoryAutonomy = [.exerciseAuthority] ∧
    functionActions.expected .localImplementation = [.implement] := by decide
```

## How can I reproduce it?

1. Fetch both commits in a trusted checkout. Inspect [A · StateOrgans.lean](https://github.com/lean-cn-law/lean-cn-law/blob/591eae8afd59029d085d9ee37f1c4b4937f2f6ff/CnLaw/Semantics/Constitution/GeneralPrinciples/StateOrgans.lean#L195-L225) and [B · AutonomousPowers.lean](https://github.com/lean-cn-law/lean-cn-law/blob/a83ddadbe5418735a3fd7fd201bff6bd0ce4d3e6/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/AutonomousPowers.lean#L45-L54). Keep later runs on other versions separate.
2. Review and save `prep.py` and `run.py` from the A/B section of the [scripts and diagnostic logs](https://github.com/lean-cn-law/lean-cn-law/issues/2252#issuecomment-7736077034) in one empty directory. Run the commands below from the repository root, replacing `<scripts>` and `<Lean-bin>` with absolute paths to the script directory and the Lean 4.36.0 binaries. The original used Python 3.12 on Windows. On macOS or Linux, remove the extensions from `lake.exe` and `lean.exe` in the runner.
3. Read each log. The original, equivalent rewrites and unguarded mutations should all pass. Only the three `Wrong…Guard` files should fail at the listed assertions. Build and import errors do not count as detections.

```sh
git fetch origin 591eae8afd59029d085d9ee37f1c4b4937f2f6ff a83ddadbe5418735a3fd7fd201bff6bd0ce4d3e6
python -B -X utf8 "<scripts>/prep.py"
python -B -X utf8 "<scripts>/run.py" "<Lean-bin>" A B
```

## How can I report a difference?

[Share a replication](https://github.com/lean-cn-law/lean-cn-law/issues/2252) with the commits, Lean version, edits, first assertion that rejected each mutation and output others can inspect. Include the controls. The [LeanLawBench discussion](https://github.com/lean-cn-law/lean-cn-law/issues/2000) concerns benchmark design. These three public examples are development samples.

- **Source check (2026-12-16)** covers only the two provisions as amended on 11 March 2018. For a new edition, [trace dependencies](https://github.com/lean-cn-law/lean-cn-law/issues/2147) and recheck the text, expected relationships and affected proofs separately.
- **Proof check.** The authors reported the first run on 2026-12-15. A replay on 2026-12-16 in isolated copies on macOS with Lean 4.36.0 reproduced all three rejection locations.
- **Human review (2026-12-16)** of the legal interpretation and replication instructions remains open for independent legal and Lean contributors.
