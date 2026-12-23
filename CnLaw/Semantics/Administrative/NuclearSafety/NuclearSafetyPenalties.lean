import Init

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Administrative.NuclearSafety.NuclearSafetyCore
/-!
# CnLaw.Semantics.NuclearSafetyPenalties — 《中华人民共和国核安全法》第 77–89 条罚款数额（分）

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`）；骨架文本来源
CnLawNational/N/Administrative/S066/Part002.lean（i_152–i_164），与
`results/national_300_norms/numeric_penalty_catalog.jsonl` 中 `law_id = cn_04_066`
各行 `amt` 字段逐字交叉核对（见下「编号核验列表」）。本模块 conventions 承
CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean：`import Init`、中文逐字引文、外部事实参数、
`decide` 具体算例与 `demoOutput`。

POSITIVE verification 盘点（正向核验声明）：全章第 77–89 条逐条 sweep 完毕，
**未发现任何按营业额、违法所得或货值倍数计罚的倍数型罚款**（无 turnover/gain-multiplier
fines）；本章全部罚款均为固定金额区间（元→分，1 元 = 100 分，1 万元 = 1,000,000 分）。
第 77–89 条中唯一把罚款区间按「情节严重」分成上下限不同两档者为第 86 条：`art86FineRangeFen` 的 `severe` 参数是外部认定的
「情节严重」事实输入，两档在 50 万元（=50000000 分）端点相接、构成连续阶梯；
另注意骨架原文第 77、80 条的罚款区间本身亦以「情节严重的」为触发语（非严重时
分别为警告等措施），第 88 条以「拒不改正的」为触发语，第 89 条为「可以处」裁量
罚款——下表 `fineRangeFen` 只刻画法定数额区间，触发/裁量条件不在本模块建模。

编号核验列表（骨架 i_152–i_164 逐字罚则首句金额短语，与目录 `amt` 字段一致）：
- 第 77 条（i_152）「情节严重的，处二十万元以上一百万元以下的罚款」→ (20000000, 100000000)
- 第 78 条（i_153）「处十万元以上五十万元以下的罚款」→ (10000000, 50000000)
- 第 79 条（i_154）「处一百万元以上五百万元以下的罚款……对直接负责的主管人员和
  其他直接责任人员，处五万元以上二十万元以下的罚款」→ 单位 (100000000, 500000000)，
  责任人员 (5000000, 20000000)
- 第 80 条（i_155）「情节严重的，处五十万元以上二百万元以下的罚款」→ (50000000, 200000000)
- 第 81 条（i_156）「处十万元以上五十万元以下的罚款」→ (10000000, 50000000)
- 第 82 条（i_157）「处二十万元以上一百万元以下的罚款……对直接负责的主管人员和
  其他直接责任人员处十万元以上二十万元以下的罚款」→ 单位 (20000000, 100000000)，
  责任人员 (10000000, 20000000)
- 第 83 条（i_158）「处五十万元以上一百万元以下的罚款……对直接负责的主管人员和
  其他直接责任人员处二万元以上十万元以下的罚款」→ 单位 (50000000, 100000000)，
  责任人员 (2000000, 10000000)
- 第 84 条（i_159）「处十万元以上五十万元以下的罚款……对直接负责的主管人员和
  其他直接责任人员处二万元以上十万元以下的罚款」→ 单位 (10000000, 50000000)，
  责任人员 (2000000, 10000000)
- 第 85 条（i_160）「并处十万元以上五十万元以下的罚款」→ (10000000, 50000000)
- 第 86 条（i_161）「处十万元以上五十万元以下的罚款；情节严重的，处五十万元以上
  二百万元以下的罚款」→ 非严重 (10000000, 50000000)，严重 (50000000, 200000000)
- 第 87 条（i_162）「处十万元以上五十万元以下的罚款；对直接负责的主管人员和其他
  直接责任人员，处二万元以上五万元以下的罚款」→ 单位 (10000000, 50000000)，
  责任人员 (2000000, 5000000)
- 第 88 条（i_163）「拒不改正的，处十万元以上五十万元以下的罚款」→ (10000000, 50000000)
- 第 89 条（i_164）「可以处十万元以上五十万元以下的罚款」→ (10000000, 50000000)

与任务给定目录交叉核对结论：第 77–89 条单位罚款区间（13 项，其中第 86 条含两档）与
第 79、82、83、84、87 条责任人员罚款区间（5 项）合计 18 个条目，骨架、目录 `amt`
字段、本模块常量三方一致，
**无偏差**（偏差清单：空）。

建模边界：金额一律以「分」为整数（1 万元 = 1,000,000 分，1 元 = 100 分）；
本模块只固定法定上下限，不选择具体罚款额，触发条件（情节严重、拒不改正、
可以处之裁量等）为外部认定事实，不在本模块判定。
-/

namespace CnLaw.Semantics.NuclearSafetyPenalties

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

/-- 第 77–89 条单位罚款法定区间（分）：`some (下限, 上限)`；第 77–89 条之外（含
第 75 条处分、第 76 条治安管理处罚）为 `none`。换算：X 万元 = X × 1000000 分。 -/
@[legal_model]
def fineRangeFen (article : Nat) : Option (Nat × Nat) :=
  match article with
  | 77 => some (20000000, 100000000)
  | 78 => some (10000000, 50000000)
  | 79 => some (100000000, 500000000)
  | 80 => some (50000000, 200000000)
  | 81 => some (10000000, 50000000)
  | 82 => some (20000000, 100000000)
  | 83 => some (50000000, 100000000)
  | 84 => some (10000000, 50000000)
  | 85 => some (10000000, 50000000)
  | 86 => some (10000000, 50000000)
  | 87 => some (10000000, 50000000)
  | 88 => some (10000000, 50000000)
  | 89 => some (10000000, 50000000)
  | _ => none

/-- 第 86 条分档区间（分）：`severe` 为外部认定的「情节严重」事实参数；
非严重档与 `fineRangeFen 86` 一致（标准档 10 万–50 万元），严重档 50 万–200 万元。 -/
@[legal_model]
def art86FineRangeFen (severe : Bool) : Nat × Nat :=
  if severe then (50000000, 200000000) else (10000000, 50000000)

/-- 直接负责的主管人员和其他直接责任人员个人罚款区间（分）：
仅第 79、82、83、84、87 条设有双轨个人罚款，其余第 77–89 条为 `none`。 -/
@[legal_model]
def responsiblePersonRangeFen (article : Nat) : Option (Nat × Nat) :=
  match article with
  | 79 => some (5000000, 20000000)
  | 82 => some (10000000, 20000000)
  | 83 => some (2000000, 10000000)
  | 84 => some (2000000, 10000000)
  | 87 => some (2000000, 5000000)
  | _ => none

/-- 标准档七条（第 78、81、84、85、87、88、89 条）单位罚款同为 10 万–50 万元
（目录 `amt` 均为「十万元以上五十万元以下」）。 -/
theorem penalty_standard_tier_concrete :
    fineRangeFen 78 = some (10000000, 50000000) ∧
    fineRangeFen 81 = some (10000000, 50000000) ∧
    fineRangeFen 84 = some (10000000, 50000000) ∧
    fineRangeFen 85 = some (10000000, 50000000) ∧
    fineRangeFen 87 = some (10000000, 50000000) ∧
    fineRangeFen 88 = some (10000000, 50000000) ∧
    fineRangeFen 89 = some (10000000, 50000000) := by
  decide

/-- 第 77 条为情节严重档 20 万–100 万元（骨架 i_152），非标准档。 -/
theorem art77_fine_range_concrete :
    fineRangeFen 77 = some (20000000, 100000000) := by
  decide

/-- 第 79 条单位罚款 100 万–500 万元为本章最高档（骨架 i_154）。 -/
theorem penalty_art79_unit_range_concrete :
    fineRangeFen 79 = some (100000000, 500000000) := by
  decide

/-- 第 80 条情节严重档 50 万–200 万元（骨架 i_155），亦为第 86 条严重档数额。 -/
theorem penalty_art80_range_concrete :
    fineRangeFen 80 = some (50000000, 200000000) := by
  decide

/-- 第 86 条非严重档即标准档（10 万–50 万元），与 `fineRangeFen 86` 一致。 -/
theorem art86_nonsevere_standard_tier :
    art86FineRangeFen false = (10000000, 50000000) ∧
    some (art86FineRangeFen false) = fineRangeFen 86 := by
  decide

/-- 第 86 条两档在共同端点 50000000 分（50 万元）相接：非严重档上限 = 严重档下限。 -/
theorem art86_tier_shared_endpoint :
    (art86FineRangeFen false).2 = (art86FineRangeFen true).1 ∧
    (art86FineRangeFen false).2 = 50000000 ∧
    some (art86FineRangeFen false) = fineRangeFen 86 := by
  decide

/-- 第 86 条严重档上下限均高于非严重档（下限 10 万→50 万元，上限 50 万→200 万元）。 -/
theorem art86_severe_raises_both_bounds :
    (art86FineRangeFen false).1 < (art86FineRangeFen true).1 ∧
    (art86FineRangeFen false).2 < (art86FineRangeFen true).2 ∧
    (art86FineRangeFen true).1 = 50000000 ∧
    (art86FineRangeFen true).2 = 200000000 := by
  decide

/-- 双轨条文（79、82、83、84、87）个人罚款上限均不超过单位罚款下限：
79: 20万 ≤ 100万；82: 20万 ≤ 20万；83: 10万 ≤ 50万；84: 10万 ≤ 10万；87: 5万 ≤ 10万。 -/
theorem dual_track_personal_le_unit_min :
    (responsiblePersonRangeFen 79).map Prod.snd = some 20000000 ∧
    (fineRangeFen 79).map Prod.fst = some 100000000 ∧
    20000000 ≤ 100000000 ∧
    (responsiblePersonRangeFen 82).map Prod.snd = some 20000000 ∧
    (fineRangeFen 82).map Prod.fst = some 20000000 ∧
    20000000 ≤ 20000000 ∧
    (responsiblePersonRangeFen 83).map Prod.snd = some 10000000 ∧
    (fineRangeFen 83).map Prod.fst = some 50000000 ∧
    10000000 ≤ 50000000 ∧
    (responsiblePersonRangeFen 84).map Prod.snd = some 10000000 ∧
    (fineRangeFen 84).map Prod.fst = some 10000000 ∧
    10000000 ≤ 10000000 ∧
    (responsiblePersonRangeFen 87).map Prod.snd = some 5000000 ∧
    (fineRangeFen 87).map Prod.fst = some 10000000 ∧
    5000000 ≤ 10000000 := by
  decide

/-- 端点相接算例：第 82 条个人上限 20 万元恰等于单位下限 20 万元；
第 84 条个人上限 10 万元恰等于单位下限 10 万元（两条双轨上界与单位下界同值）。 -/
theorem penalty_art82_art84_endpoint_touch :
    (responsiblePersonRangeFen 82).map Prod.snd = (fineRangeFen 82).map Prod.fst ∧
    (responsiblePersonRangeFen 84).map Prod.snd = (fineRangeFen 84).map Prod.fst ∧
    (responsiblePersonRangeFen 82).map Prod.snd = some 20000000 ∧
    (responsiblePersonRangeFen 84).map Prod.snd = some 10000000 := by
  decide

/-- 五条责任人员个人罚款区间逐条钉定（分）：79: 5万–20万；82: 10万–20万；
83: 2万–10万；84: 2万–10万；87: 2万–5万。 -/
theorem penalty_responsible_person_ranges_concrete :
    responsiblePersonRangeFen 79 = some (5000000, 20000000) ∧
    responsiblePersonRangeFen 82 = some (10000000, 20000000) ∧
    responsiblePersonRangeFen 83 = some (2000000, 10000000) ∧
    responsiblePersonRangeFen 84 = some (2000000, 10000000) ∧
    responsiblePersonRangeFen 87 = some (2000000, 5000000) := by
  decide

/-- 无个人双轨罚款的条文：77、78、80、81、85、86、88、89 条个人区间均为 `none`
（骨架罚则首句未设直接负责的主管人员和其他直接责任人员罚款项）。 -/
theorem penalty_no_personal_track_concrete :
    responsiblePersonRangeFen 77 = none ∧ responsiblePersonRangeFen 78 = none ∧
    responsiblePersonRangeFen 80 = none ∧ responsiblePersonRangeFen 81 = none ∧
    responsiblePersonRangeFen 85 = none ∧ responsiblePersonRangeFen 86 = none ∧
    responsiblePersonRangeFen 88 = none ∧ responsiblePersonRangeFen 89 = none := by
  decide

/-- 第 77–89 条单位罚款区间逐条良构（`some true` = 下限 ≤ 上限）：无下限大于上限者。 -/
theorem penalty_range_wellformed :
    (fineRangeFen 77).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 78).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 79).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 80).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 81).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 82).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 83).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 84).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 85).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 86).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 87).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 88).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 89).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (art86FineRangeFen false).1 ≤ (art86FineRangeFen false).2 ∧
    (art86FineRangeFen true).1 ≤ (art86FineRangeFen true).2 ∧
    (responsiblePersonRangeFen 79).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (responsiblePersonRangeFen 82).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (responsiblePersonRangeFen 83).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (responsiblePersonRangeFen 84).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (responsiblePersonRangeFen 87).map (fun p => decide (p.1 ≤ p.2)) = some true := by
  decide

/-- 章界：本罚款表只及第 77–89 条；第 76 条（治安管理处罚）与第 90 条均不在表内。
第 75 条骨架为「依法给予处分」、第 76 条为「依法给予治安管理处罚」，均无本表数额。 -/
theorem penalty_out_of_chapter_none :
    fineRangeFen 76 = none ∧ fineRangeFen 90 = none := by
  decide

/-- 第 75 条为处分而非本表罚款，其单位罚款区间同为 `none`（与第 76 条同属章界外）。 -/
theorem penalty_art75_out_of_table :
    fineRangeFen 75 = none := by
  decide

/-- 罚款表的作用范围（全称）：凡不在第 77–89 条区间内的条号，单位罚款区间一律为 `none`；
在区间内的条号一律为 `some`。这是本表「只及第 77–89 条」的全称刻画，而不是单点算例。 -/
theorem penalty_table_scope (a : Nat) :
    (fineRangeFen a = none ↔ a < 77 ∨ 89 < a) ∧
      (responsiblePersonRangeFen a = none ↔
        a ≠ 79 ∧ a ≠ 82 ∧ a ≠ 83 ∧ a ≠ 84 ∧ a ≠ 87) := by
  unfold fineRangeFen responsiblePersonRangeFen
  constructor
  · split <;> simp_all <;> omega
  · split <;> simp_all <;> omega

/-- 双轨包含（全称）：凡设有个人罚款轨的条号必设有单位罚款轨——个人轨不独立于单位轨。 -/
theorem responsible_track_requires_unit_track (a lo hi : Nat)
    (h : responsiblePersonRangeFen a = some (lo, hi)) :
    ∃ lo' hi', fineRangeFen a = some (lo', hi') := by
  unfold responsiblePersonRangeFen fineRangeFen at *
  split at h <;> simp_all <;> split <;> simp_all

/-- Main.lean 演示输出入口（可执行演示入口，可由 Main 接入调用；本专题 PR 不修改 Main.lean）：第 77–89 条标准档/高档区间、
第 86 条双档端点、双轨个人区间与端点相接算例。 -/
@[legal_auxiliary "可执行演示输出，不承载法律判断"]
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第77-89条罚款区间(分): 标准档78/81/84/85/87/88/89=(10000000,50000000); 77=(20000000,100000000); 79=(100000000,500000000); 80=(50000000,200000000); 82=(20000000,100000000); 83=(50000000,100000000); 86非严重/严重=(10000000,50000000)/(50000000,200000000)"
  IO.println s!"    - 第86条端点相接: 非严重上限={(art86FineRangeFen false).2} 严重下限={(art86FineRangeFen true).1}; 第82条个人上限/单位下限={(responsiblePersonRangeFen 82).map Prod.snd}/{(fineRangeFen 82).map Prod.fst}; 第84条个人上限/单位下限={(responsiblePersonRangeFen 84).map Prod.snd}/{(fineRangeFen 84).map Prod.fst}"
  IO.println s!"    - 责任人员个人区间(分): 79={responsiblePersonRangeFen 79} 82={responsiblePersonRangeFen 82} 83={responsiblePersonRangeFen 83} 84={responsiblePersonRangeFen 84} 87={responsiblePersonRangeFen 87}; 章界76/90={fineRangeFen 76}/{fineRangeFen 90}"


/-! ## 法源与解释绑定

罚款区间逐字原文：第 77–85、87、88 条取自仓内骨架 `Part002.lean` 条首；第 86、89 条条首
骨架仅有片段（i_161、i_164），完整条首另按全国人大法律法规数据库官本核对（见模块头注）。
第 77 条条首复用 Core 的 `art77p1`，金额一律以分为单位。 -/

@[legal_source] def art77p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 77, "1"⟩, "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门或者其他有关部门责令改正，给予警告；情节严重的，处二十万元以上一百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿：\n（一）核设施营运单位未设置核设施纵深防御体系的；\n（二）核设施营运单位或者为其提供设备、工程以及服务等的单位未建立或者未实施质量保证体系的；\n（三）核设施营运单位未按照要求控制辐射照射剂量的；\n（四）核设施营运单位未建立核安全经验反馈体系的；\n（五）核设施营运单位未就涉及公众利益的重大核安全事项征求利益相关方意见的。"⟩
@[legal_source] def art79p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 79, "1"⟩, "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，处一百万元以上五百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿；有违法所得的，没收违法所得；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担；对直接负责的主管人员和其他直接责任人员，处五万元以上二十万元以下的罚款：\n（一）未经许可，从事核设施建造、运行或者退役等活动的；\n（二）未经许可，变更许可文件规定条件的；\n（三）核设施运行许可证有效期届满，未经审查批准，继续运行核设施的；\n（四）未经审查批准，进口核设施的。"⟩

@[legal_source] def art78p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 78, "1"⟩, "违反本法规定，在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施或者人口密集场所的，由国务院核安全监督管理部门责令限期拆除，恢复原状，处十万元以上五十万元以下的罚款。"⟩
@[legal_source] def art80p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 80, "1"⟩, "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，给予警告；情节严重的，处五十万元以上二百万元以下的罚款；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担：\n（一）未对核设施进行定期安全评价，或者不接受国务院核安全监督管理部门审查的；\n（二）核设施终止运行后，未采取安全方式进行停闭管理，或者未确保退役所需的基本功能、技术人员和文件的；\n（三）核设施退役时，未将构筑物、系统或者设备的放射性水平降低至满足标准的要求的；\n（四）未将产生的放射性固体废物或者不能经净化排放的放射性废液转变为稳定的、标准化的固体废物，及时送交放射性废物处置单位处置的；\n（五）未对产生的放射性废气进行处理，或者未达到国家放射性污染防治标准排放的。"⟩
@[legal_source] def art81p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 81, "1"⟩, "违反本法规定，核设施营运单位未对核设施周围环境中所含的放射性核素的种类、浓度或者核设施流出物中的放射性核素总量实施监测，或者未按照规定报告监测结果的，由国务院环境保护主管部门或者所在地省、自治区、直辖市人民政府环境保护主管部门责令改正，处十万元以上五十万元以下的罚款。"⟩
@[legal_source] def art82p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 82, "1"⟩, "违反本法规定，受委托的技术支持单位出具虚假技术评价结论的，由国务院核安全监督管理部门处二十万元以上一百万元以下的罚款；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员处十万元以上二十万元以下的罚款。"⟩
@[legal_source] def art83p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 83, "1"⟩, "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门责令改正，处五十万元以上一百万元以下的罚款；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款：\n（一）未经许可，为核设施提供核安全设备设计、制造、安装或者无损检验服务的；\n（二）未经注册，境外机构为境内核设施提供核安全设备设计、制造、安装或者无损检验服务的。"⟩
@[legal_source] def art84p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 84, "1"⟩, "违反本法规定，核设施营运单位或者核安全设备制造、安装、无损检验单位聘用未取得相应资格证书的人员从事与核设施安全专业技术有关的工作的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；拒不改正的，暂扣或者吊销许可证，对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款。"⟩
@[legal_source] def art85p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 85, "1"⟩, "违反本法规定，未经许可持有核材料的，由国务院核工业主管部门没收非法持有的核材料，并处十万元以上五十万元以下的罚款；有违法所得的，没收违法所得。"⟩

@[legal_source] def art86p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 86, "1"⟩, "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担：\n（一）未经许可，从事放射性废物处理、贮存、处置活动的；\n（二）未建立放射性废物处置情况记录档案，未如实记录与处置活动有关的事项，或者未永久保存记录档案的；\n（三）对应当关闭的放射性废物处置设施，未依法办理关闭手续的；\n（四）关闭放射性废物处置设施，未在划定的区域设置永久性标记的；\n（五）未编制放射性废物处置设施关闭安全监护计划的；\n（六）放射性废物处置设施关闭后，未按照经批准的安全监护计划进行安全监护的。"⟩
@[legal_source] def art87p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 87, "1"⟩, "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，处二万元以上五万元以下的罚款：\n（一）未按照规定制定场内核事故应急预案的；\n（二）未按照应急预案配备应急设备，未开展应急工作人员培训或者演练的；\n（三）未按照核事故应急救援工作的要求，实施应急响应支援的。"⟩
@[legal_source] def art88p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 88, "1"⟩, "违反本法规定，核设施营运单位未按照规定公开相关信息的，由国务院核安全监督管理部门责令改正；拒不改正的，处十万元以上五十万元以下的罚款。"⟩
@[legal_source] def art89p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 89, "1"⟩, "违反本法规定，对国务院核安全监督管理部门或者其他有关部门依法进行的监督检查，从事核安全活动的单位拒绝、阻挠的，由国务院核安全监督管理部门或者其他有关部门责令改正，可以处十万元以上五十万元以下的罚款；拒不改正的，暂扣或者吊销其许可证；构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"⟩

@[legal_model] def modelFineRanges : LegalModel (Nat → Option (Nat × Nat)) := LegalModel.mk
  { source := art77p1
    methods := [.literal, .systematic]
    supporting := [⟨art78p1, .relatedProvision, "第78条固定区间"⟩,
                   ⟨art79p1, .relatedProvision, "第79条单位与责任人员双轨区间"⟩,
                   ⟨art80p1, .relatedProvision, "第80条情节严重档"⟩,
                   ⟨art81p1, .relatedProvision, "第81条固定区间"⟩,
                   ⟨art82p1, .relatedProvision, "第82条双轨区间"⟩,
                   ⟨art83p1, .relatedProvision, "第83条双轨区间"⟩,
                   ⟨art84p1, .relatedProvision, "第84条双轨区间"⟩,
                   ⟨art85p1, .relatedProvision, "第85条固定区间"⟩,
                   ⟨art86p1, .relatedProvision, "第86条非严重档"⟩,
                   ⟨art87p1, .relatedProvision, "第87条双轨区间"⟩,
                   ⟨art88p1, .relatedProvision, "第88条拒不改正档"⟩,
                   ⟨art89p1, .relatedProvision, "第89条可以处罚款档"⟩]
    conclusion := "第77–89条单位罚款均为固定金额区间（分），无营业额、违法所得或货值倍数计罚；区间只记法定上下限，不选择具体数额。"
    scopeNote := "主法源锚点为第77条，第78–89条以 supporting 逐条提供；下游若按 provision 归属整表会只落到第77条，故本模型只用于区间数值核验。触发条件、裁量、并处没收与责任人员处分不在本模型内。"
    assumptions := ["一万元折一百万分，一万元=1,000,000分。"]
    externalFacts := ["个案罚款数额与情节严重、拒不改正等触发事实。"] } fineRangeFen

@[legal_model] def modelArt86 : LegalModel (Bool → Nat × Nat) := LegalModel.mk
  { source := art86p1
    methods := [.literal]
    conclusion := "第86条按「情节严重」分成非严重档十万元至五十万元与严重档五十万元至二百万元两档，两档共享五十万元端点。"
    scopeNote := "仅第86条罚款区间分档；情节严重为外部认定，造成环境污染的治理措施不在本模型内。"
    assumptions := ["两档区间均含端点。"]
    externalFacts := ["是否情节严重。"] } art86FineRangeFen

@[legal_model] def modelResponsiblePersons : LegalModel (Nat → Option (Nat × Nat)) := LegalModel.mk
  { source := art79p1
    methods := [.literal, .systematic]
    supporting := [⟨art82p1, .relatedProvision, "第82条责任人员区间"⟩,
                   ⟨art83p1, .relatedProvision, "第83条责任人员区间"⟩,
                   ⟨art84p1, .relatedProvision, "第84条责任人员区间"⟩,
                   ⟨art87p1, .relatedProvision, "第87条责任人员区间"⟩]
    conclusion := "直接负责的主管人员和其他直接责任人员的罚款区间仅见第79、82、83、84、87条，且个人上限均不高于同条单位下限。"
    scopeNote := "主法源锚点为第79条，第82、83、84、87条以 supporting 提供；只核验责任人员罚款区间，人员适格、过错与并处规则不在本模型内。"
    assumptions := ["只固定法定上下限。"]
    externalFacts := ["责任人员身份与个案数额。"] } responsiblePersonRangeFen

/-! ### 第 77–89 条全量官方条款单元映射与 NormVerify 结构化对照 -/

/-- 第 77–89 条全部官方款项规范单元标识。 -/
@[legal_model, legal_non_action]
inductive PenaltyNormUnit where
  | art77p1Intro | art77p1Item1 | art77p1Item2 | art77p1Item3 | art77p1Item4 | art77p1Item5
  | art78p1
  | art79p1Intro | art79p1Item1 | art79p1Item2 | art79p1Item3 | art79p1Item4
  | art80p1Intro | art80p1Item1 | art80p1Item2 | art80p1Item3 | art80p1Item4 | art80p1Item5
  | art81p1
  | art82p1
  | art83p1Intro | art83p1Item1 | art83p1Item2
  | art84p1
  | art85p1
  | art86p1Intro | art86p1PolluterCost
  | art86p1Item1 | art86p1Item2 | art86p1Item3 | art86p1Item4 | art86p1Item5 | art86p1Item6
  | art87p1Intro | art87p1Item1 | art87p1Item2 | art87p1Item3
  | art88p1
  | art89p1Admin | art89p1Security
  deriving DecidableEq, Repr

/-! #### 第 77 条 -/

@[legal_model] def art77p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 77, "1"⟩,
     "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门或者其他有关部门责令改正，给予警告；情节严重的，处二十万元以上一百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿："⟩
    "第77条条首规定有列举情形之一的责令改正、警告、情节严重罚款及拒不改正停建停产整顿。"
    "仅核对第77条第1款导语与抽取记录对照；五项情形另按子项映射。"
    [.art77p1Intro]

@[legal_model] def art77p1UnitMapping : EnumerationMapping art77p1UnitModel :=
  art77p1UnitModel.mapSingleExplicit
    "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门或者其他有关部门责令改正，给予警告；情节严重的，处二十万元以上一百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿："
    [.art77p1Intro]

@[norm_projection] def art77p1UnitProjection : EnumerationProjection art77p1UnitModel :=
  art77p1UnitMapping.statement .penalty "国务院核安全监督管理部门或者其他有关部门"
    (decode := art77p1UnitMapping.decodeWrapped "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门或者其他有关部门" "：")
    (prerequisites := ["违反本法规定，有列举情形之一"])
    (quantityConstraint := some "二十万元以上一百万元以下")

@[legal_model] def art77p1ItemsModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal art77p1
    "第77条第1款列明五项触发责令改正、警告与罚款的核安全违法情形。"
    "逐项覆盖第77条第1款第（一）项至第（五）项全部实质原文。"
    [.art77p1Item1, .art77p1Item2, .art77p1Item3, .art77p1Item4, .art77p1Item5]
    (supporting := [
      .related (art77p1.atPosition 77 "1.1" "（一）核设施营运单位未设置核设施纵深防御体系的；") "第77条第1款第（一）项",
      .related (art77p1.atPosition 77 "1.2" "（二）核设施营运单位或者为其提供设备、工程以及服务等的单位未建立或者未实施质量保证体系的；") "第77条第1款第（二）项",
      .related (art77p1.atPosition 77 "1.3" "（三）核设施营运单位未按照要求控制辐射照射剂量的；") "第77条第1款第（三）项",
      .related (art77p1.atPosition 77 "1.4" "（四）核设施营运单位未建立核安全经验反馈体系的；") "第77条第1款第（四）项",
      .related (art77p1.atPosition 77 "1.5" "（五）核设施营运单位未就涉及公众利益的重大核安全事项征求利益相关方意见的。") "第77条第1款第（五）项"])

@[legal_model] def art77p1ItemsMapping : EnumerationMapping art77p1ItemsModel :=
  art77p1ItemsModel.mapAtoms [
    ("（一）核设施营运单位未设置核设施纵深防御体系的；", .art77p1Item1),
    ("（二）核设施营运单位或者为其提供设备、工程以及服务等的单位未建立或者未实施质量保证体系的；", .art77p1Item2),
    ("（三）核设施营运单位未按照要求控制辐射照射剂量的；", .art77p1Item3),
    ("（四）核设施营运单位未建立核安全经验反馈体系的；", .art77p1Item4),
    ("（五）核设施营运单位未就涉及公众利益的重大核安全事项征求利益相关方意见的。", .art77p1Item5)]

/-! #### 第 78 条 -/

@[legal_model] def art78p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  art78p1.literalModel
    "第78条规定在规划限制区内违规建设威胁核设施安全的设施或场所的拆除恢复与罚款。"
    "仅核对第78条第1款全文与抽取记录对照。"
    [.art78p1]

@[legal_model] def art78p1UnitMapping : EnumerationMapping art78p1UnitModel :=
  art78p1UnitModel.mapSingleExplicit
    "违反本法规定，在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施或者人口密集场所的，由国务院核安全监督管理部门责令限期拆除，恢复原状，处十万元以上五十万元以下的罚款。"
    [.art78p1]

@[norm_projection] def art78p1UnitProjection : EnumerationProjection art78p1UnitModel :=
  art78p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art78p1UnitMapping.decodeWrapped
      "违反本法规定，在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施或者人口密集场所的，由国务院核安全监督管理部门" "。")
    (prerequisites := ["违反本法规定，在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施或者人口密集场所"])
    (proceduralTiming := some "限期")
    (quantityConstraint := some "十万元以上五十万元以下")

/-! #### 第 79 条 -/

@[legal_model] def art79p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 79, "1"⟩,
     "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，处一百万元以上五百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿；有违法所得的，没收违法所得；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担；对直接负责的主管人员和其他直接责任人员，处五万元以上二十万元以下的罚款："⟩
    "第79条条首规定核设施营运单位有列举情形之一的双轨罚款、没收违法所得与代履行治理。"
    "仅核对第79条第1款导语与抽取记录对照；四项情形另按子项映射。"
    [.art79p1Intro]

@[legal_model] def art79p1UnitMapping : EnumerationMapping art79p1UnitModel :=
  art79p1UnitModel.mapSingleExplicit
    "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，处一百万元以上五百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿；有违法所得的，没收违法所得；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担；对直接负责的主管人员和其他直接责任人员，处五万元以上二十万元以下的罚款："
    [.art79p1Intro]

@[norm_projection] def art79p1UnitProjection : EnumerationProjection art79p1UnitModel :=
  art79p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art79p1UnitMapping.decodeWrapped "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门" "：")
    (prerequisites := ["违反本法规定，核设施营运单位有列举情形之一"])
    (proceduralTiming := some "限期")
    (quantityConstraint := some "一百万元以上五百万元以下；直接负责的主管人员和其他直接责任人员五万元以上二十万元以下")

@[legal_model] def art79p1ItemsModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal art79p1
    "第79条第1款列明四项核设施营运单位无证或超期运行、擅自变更许可条件及未经批准进口核设施的违法情形。"
    "逐项覆盖第79条第1款第（一）项至第（四）项全部实质原文。"
    [.art79p1Item1, .art79p1Item2, .art79p1Item3, .art79p1Item4]
    (supporting := [
      .related (art79p1.atPosition 79 "1.1" "（一）未经许可，从事核设施建造、运行或者退役等活动的；") "第79条第1款第（一）项",
      .related (art79p1.atPosition 79 "1.2" "（二）未经许可，变更许可文件规定条件的；") "第79条第1款第（二）项",
      .related (art79p1.atPosition 79 "1.3" "（三）核设施运行许可证有效期届满，未经审查批准，继续运行核设施的；") "第79条第1款第（三）项",
      .related (art79p1.atPosition 79 "1.4" "（四）未经审查批准，进口核设施的。") "第79条第1款第（四）项"])

@[legal_model] def art79p1ItemsMapping : EnumerationMapping art79p1ItemsModel :=
  art79p1ItemsModel.mapAtoms [
    ("（一）未经许可，从事核设施建造、运行或者退役等活动的；", .art79p1Item1),
    ("（二）未经许可，变更许可文件规定条件的；", .art79p1Item2),
    ("（三）核设施运行许可证有效期届满，未经审查批准，继续运行核设施的；", .art79p1Item3),
    ("（四）未经审查批准，进口核设施的。", .art79p1Item4)]

/-! #### 第 80 条 -/

@[legal_model] def art80p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 80, "1"⟩,
     "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，给予警告；情节严重的，处五十万元以上二百万元以下的罚款；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担："⟩
    "第80条条首规定核设施营运单位有列举情形之一的责令改正、警告、情节严重罚款与代履行治理。"
    "仅核对第80条第1款导语与抽取记录对照；五项情形另按子项映射。"
    [.art80p1Intro]

@[legal_model] def art80p1UnitMapping : EnumerationMapping art80p1UnitModel :=
  art80p1UnitModel.mapSingleExplicit
    "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，给予警告；情节严重的，处五十万元以上二百万元以下的罚款；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担："
    [.art80p1Intro]

@[norm_projection] def art80p1UnitProjection : EnumerationProjection art80p1UnitModel :=
  art80p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art80p1UnitMapping.decodeWrapped "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门" "：")
    (prerequisites := ["违反本法规定，核设施营运单位有列举情形之一"])
    (proceduralTiming := some "限期")
    (quantityConstraint := some "五十万元以上二百万元以下")

@[legal_model] def art80p1Item1Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 80, "1.1"⟩,
     "（一）未对核设施进行定期安全评价，或者不接受国务院核安全监督管理部门审查的；"⟩
    "第80条第（一）项列明未定期安全评价或不接受审查的情形。" "仅映射第80条第1款第（一）项官方子项。" [.art80p1Item1]
@[legal_model] def art80p1Item1Mapping : EnumerationMapping art80p1Item1Model :=
  art80p1Item1Model.mapSingleExplicit "（一）未对核设施进行定期安全评价，或者不接受国务院核安全监督管理部门审查的；" [.art80p1Item1]

@[legal_model] def art80p1Item2Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 80, "1.2"⟩,
     "（二）核设施终止运行后，未采取安全方式进行停闭管理，或者未确保退役所需的基本功能、技术人员和文件的；"⟩
    "第80条第（二）项列明终止运行后未安全停闭管理或未确保退役保障的情形。" "仅映射第80条第1款第（二）项官方子项。" [.art80p1Item2]
@[legal_model] def art80p1Item2Mapping : EnumerationMapping art80p1Item2Model :=
  art80p1Item2Model.mapSingleExplicit "（二）核设施终止运行后，未采取安全方式进行停闭管理，或者未确保退役所需的基本功能、技术人员和文件的；" [.art80p1Item2]

@[legal_model] def art80p1Item3Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 80, "1.3"⟩,
     "（三）核设施退役时，未将构筑物、系统或者设备的放射性水平降低至满足标准的要求的；"⟩
    "第80条第（三）项列明退役时未将放射性水平降低至满足标准要求的情形。" "仅映射第80条第1款第（三）项官方子项。" [.art80p1Item3]
@[legal_model] def art80p1Item3Mapping : EnumerationMapping art80p1Item3Model :=
  art80p1Item3Model.mapSingleExplicit "（三）核设施退役时，未将构筑物、系统或者设备的放射性水平降低至满足标准的要求的；" [.art80p1Item3]

@[legal_model] def art80p1Item4Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 80, "1.4"⟩,
     "（四）未将产生的放射性固体废物或者不能经净化排放的放射性废液转变为稳定的、标准化的固体废物，及时送交放射性废物处置单位处置的；"⟩
    "第80条第（四）项列明未按规定处理送交放射性固体废物或废液的情形。" "仅映射第80条第1款第（四）项官方子项。" [.art80p1Item4]
@[legal_model] def art80p1Item4Mapping : EnumerationMapping art80p1Item4Model :=
  art80p1Item4Model.mapSingleExplicit "（四）未将产生的放射性固体废物或者不能经净化排放的放射性废液转变为稳定的、标准化的固体废物，及时送交放射性废物处置单位处置的；"
  [.art80p1Item4]

@[legal_model] def art80p1Item5Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 80, "1.5"⟩,
     "（五）未对产生的放射性废气进行处理，或者未达到国家放射性污染防治标准排放的。"⟩
    "第80条第（五）项列明未处理放射性废气或未达标排放的情形。" "仅映射第80条第1款第（五）项官方子项。" [.art80p1Item5]
@[legal_model] def art80p1Item5Mapping : EnumerationMapping art80p1Item5Model :=
  art80p1Item5Model.mapSingleExplicit "（五）未对产生的放射性废气进行处理，或者未达到国家放射性污染防治标准排放的。" [.art80p1Item5]

/-! #### 第 81–85 条 -/

@[legal_model] def art81p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  art81p1.literalModel
    "第81条规定未实施放射性核素监测或未按规定报告监测结果的责令改正与罚款。"
    "仅核对第81条第1款全文与抽取记录对照。"
    [.art81p1]

@[legal_model] def art81p1UnitMapping : EnumerationMapping art81p1UnitModel :=
  art81p1UnitModel.mapSingleExplicit
    "违反本法规定，核设施营运单位未对核设施周围环境中所含的放射性核素的种类、浓度或者核设施流出物中的放射性核素总量实施监测，或者未按照规定报告监测结果的，由国务院环境保护主管部门或者所在地省、自治区、直辖市人民政府环境保护主管部门责令改正，处十万元以上五十万元以下的罚款。"
    [.art81p1]

@[norm_projection] def art81p1UnitProjection : EnumerationProjection art81p1UnitModel :=
  art81p1UnitMapping.statement .penalty "国务院环境保护主管部门或者所在地省、自治区、直辖市人民政府环境保护主管部门"
    (decode := art81p1UnitMapping.decodeWrapped
      "违反本法规定，核设施营运单位未对核设施周围环境中所含的放射性核素的种类、浓度或者核设施流出物中的放射性核素总量实施监测，或者未按照规定报告监测结果的，由国务院环境保护主管部门或者所在地省、自治区、直辖市人民政府环境保护主管部门" "。")
    (prerequisites := ["违反本法规定，核设施营运单位未对核设施周围环境中所含的放射性核素的种类、浓度或者核设施流出物中的放射性核素总量实施监测，或者未按照规定报告监测结果"])
    (quantityConstraint := some "十万元以上五十万元以下")

@[legal_model] def art82p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  art82p1.literalModel
    "第82条规定受委托技术支持单位出具虚假技术评价结论的双轨罚款与没收违法所得。"
    "仅核对第82条第1款全文与抽取记录对照。"
    [.art82p1]

@[legal_model] def art82p1UnitMapping : EnumerationMapping art82p1UnitModel :=
  art82p1UnitModel.mapSingleExplicit
    "违反本法规定，受委托的技术支持单位出具虚假技术评价结论的，由国务院核安全监督管理部门处二十万元以上一百万元以下的罚款；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员处十万元以上二十万元以下的罚款。"
    [.art82p1]

@[norm_projection] def art82p1UnitProjection : EnumerationProjection art82p1UnitModel :=
  art82p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art82p1UnitMapping.decodeWrapped
      "违反本法规定，受委托的技术支持单位出具虚假技术评价结论的，由国务院核安全监督管理部门" "。")
    (prerequisites := ["违反本法规定，受委托的技术支持单位出具虚假技术评价结论"])
    (quantityConstraint := some "二十万元以上一百万元以下；直接负责的主管人员和其他直接责任人员十万元以上二十万元以下")

@[legal_model] def art83p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 83, "1"⟩,
     "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门责令改正，处五十万元以上一百万元以下的罚款；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款："⟩
    "第83条条首规定未经许可或未经注册提供核安全设备服务的双轨罚款与没收违法所得。"
    "仅核对第83条第1款导语与抽取记录对照；两项情形另按子项映射。"
    [.art83p1Intro]

@[legal_model] def art83p1UnitMapping : EnumerationMapping art83p1UnitModel :=
  art83p1UnitModel.mapSingleExplicit
    "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门责令改正，处五十万元以上一百万元以下的罚款；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款："
    [.art83p1Intro]

@[norm_projection] def art83p1UnitProjection : EnumerationProjection art83p1UnitModel :=
  art83p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art83p1UnitMapping.decodeWrapped "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门" "：")
    (prerequisites := ["违反本法规定，有列举情形之一"])
    (quantityConstraint := some "五十万元以上一百万元以下；直接负责的主管人员和其他直接责任人员二万元以上十万元以下")

@[legal_model] def art83p1Item1Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 83, "1.1"⟩,
     "（一）未经许可，为核设施提供核安全设备设计、制造、安装或者无损检验服务的；"⟩
    "第83条第（一）项列明未经许可提供核安全设备服务的情形。" "仅映射第83条第1款第（一）项官方子项。" [.art83p1Item1]
@[legal_model] def art83p1Item1Mapping : EnumerationMapping art83p1Item1Model :=
  art83p1Item1Model.mapSingleExplicit "（一）未经许可，为核设施提供核安全设备设计、制造、安装或者无损检验服务的；" [.art83p1Item1]

@[legal_model] def art83p1Item2Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 83, "1.2"⟩,
     "（二）未经注册，境外机构为境内核设施提供核安全设备设计、制造、安装或者无损检验服务的。"⟩
    "第83条第（二）项列明境外机构未经注册提供核安全设备服务的情形。" "仅映射第83条第1款第（二）项官方子项。" [.art83p1Item2]
@[legal_model] def art83p1Item2Mapping : EnumerationMapping art83p1Item2Model :=
  art83p1Item2Model.mapSingleExplicit "（二）未经注册，境外机构为境内核设施提供核安全设备设计、制造、安装或者无损检验服务的。" [.art83p1Item2]

@[legal_model] def art84p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  art84p1.literalModel
    "第84条规定聘用未取得相应资格证书人员从事核设施安全专业技术工作的处罚与双轨罚款。"
    "仅核对第84条第1款全文与抽取记录对照。"
    [.art84p1]

@[legal_model] def art84p1UnitMapping : EnumerationMapping art84p1UnitModel :=
  art84p1UnitModel.mapSingleExplicit
    "违反本法规定，核设施营运单位或者核安全设备制造、安装、无损检验单位聘用未取得相应资格证书的人员从事与核设施安全专业技术有关的工作的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；拒不改正的，暂扣或者吊销许可证，对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款。"
    [.art84p1]

@[norm_projection] def art84p1UnitProjection : EnumerationProjection art84p1UnitModel :=
  art84p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art84p1UnitMapping.decodeWrapped
      "违反本法规定，核设施营运单位或者核安全设备制造、安装、无损检验单位聘用未取得相应资格证书的人员从事与核设施安全专业技术有关的工作的，由国务院核安全监督管理部门" "。")
    (prerequisites := ["违反本法规定，核设施营运单位或者核安全设备制造、安装、无损检验单位聘用未取得相应资格证书的人员从事与核设施安全专业技术有关的工作"])
    (quantityConstraint := some "十万元以上五十万元以下；直接负责的主管人员和其他直接责任人员二万元以上十万元以下")

@[legal_model] def art85p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  art85p1.literalModel
    "第85条规定未经许可持有核材料的没收核材料、罚款与没收违法所得。"
    "仅核对第85条第1款全文与抽取记录对照。"
    [.art85p1]

@[legal_model] def art85p1UnitMapping : EnumerationMapping art85p1UnitModel :=
  art85p1UnitModel.mapSingleExplicit
    "违反本法规定，未经许可持有核材料的，由国务院核工业主管部门没收非法持有的核材料，并处十万元以上五十万元以下的罚款；有违法所得的，没收违法所得。"
    [.art85p1]

@[norm_projection] def art85p1UnitProjection : EnumerationProjection art85p1UnitModel :=
  art85p1UnitMapping.statement .penalty "国务院核工业主管部门"
    (decode := art85p1UnitMapping.decodeWrapped "违反本法规定，未经许可持有核材料的，由国务院核工业主管部门" "。")
    (prerequisites := ["违反本法规定，未经许可持有核材料"])
    (quantityConstraint := some "十万元以上五十万元以下")

/-! #### 第 86–89 条 -/

@[legal_model] def art86p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 86, "1"⟩,
     "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担："⟩
    "第86条条首规定放射性废物相关违法行为的分档罚款及环境污染治理与代履行。"
    "仅核对第86条第1款导语与第一条抽取记录对照；费用承担子句及六项情形另行映射。"
    [.art86p1Intro]

@[legal_model] def art86p1UnitMapping : EnumerationMapping art86p1UnitModel :=
  art86p1UnitModel.mapSingleExplicit
    "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担："
    [.art86p1Intro]

@[norm_projection] def art86p1UnitProjection : EnumerationProjection art86p1UnitModel :=
  art86p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art86p1UnitMapping.decodeWrapped "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门" "：")
    (prerequisites := ["违反本法规定，有下列情形之一"])
    (quantityConstraint := some "十万元以上五十万元以下；情节严重的，五十万元以上二百万元以下")

@[legal_model] def art86p1PolluterCostModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 86, "1"⟩, "所需费用由污染者承担"⟩
    "第86条第1款后段规定代履行治理所需费用由污染者承担。"
    "仅核对第86条第1款第二条抽取记录（污染者承担治理费用）。"
    [.art86p1PolluterCost]

@[legal_model] def art86p1PolluterCostMapping : EnumerationMapping art86p1PolluterCostModel :=
  art86p1PolluterCostModel.mapSingleExplicit "所需费用由污染者承担" [.art86p1PolluterCost]

@[norm_projection] def art86p1PolluterCostProjection : EnumerationProjection art86p1PolluterCostModel :=
  art86p1PolluterCostMapping.statement .penalty "污染者"
    (decode := art86p1PolluterCostMapping.decodeExact "承担治理费用" "所需费用由污染者承担")
    (prerequisites := ["造成环境污染，逾期不采取治理措施，由指定单位代为履行"])

@[legal_model] def art86p1ItemsModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal art86p1
    "第86条第1款列明六项放射性废物处理、贮存、处置与关闭安全监护违法情形。"
    "逐项覆盖第86条第1款第（一）项至第（六）项全部实质原文。"
    [.art86p1Item1, .art86p1Item2, .art86p1Item3, .art86p1Item4, .art86p1Item5, .art86p1Item6]
    (supporting := [
      .related (art86p1.atPosition 86 "1.1" "（一）未经许可，从事放射性废物处理、贮存、处置活动的；") "第86条第1款第（一）项",
      .related (art86p1.atPosition 86 "1.2" "（二）未建立放射性废物处置情况记录档案，未如实记录与处置活动有关的事项，或者未永久保存记录档案的；") "第86条第1款第（二）项",
      .related (art86p1.atPosition 86 "1.3" "（三）对应当关闭的放射性废物处置设施，未依法办理关闭手续的；") "第86条第1款第（三）项",
      .related (art86p1.atPosition 86 "1.4" "（四）关闭放射性废物处置设施，未在划定的区域设置永久性标记的；") "第86条第1款第（四）项",
      .related (art86p1.atPosition 86 "1.5" "（五）未编制放射性废物处置设施关闭安全监护计划的；") "第86条第1款第（五）项",
      .related (art86p1.atPosition 86 "1.6" "（六）放射性废物处置设施关闭后，未按照经批准的安全监护计划进行安全监护的。") "第86条第1款第（六）项"])

@[legal_model] def art86p1ItemsMapping : EnumerationMapping art86p1ItemsModel :=
  art86p1ItemsModel.mapAtoms [
    ("（一）未经许可，从事放射性废物处理、贮存、处置活动的；", .art86p1Item1),
    ("（二）未建立放射性废物处置情况记录档案，未如实记录与处置活动有关的事项，或者未永久保存记录档案的；", .art86p1Item2),
    ("（三）对应当关闭的放射性废物处置设施，未依法办理关闭手续的；", .art86p1Item3),
    ("（四）关闭放射性废物处置设施，未在划定的区域设置永久性标记的；", .art86p1Item4),
    ("（五）未编制放射性废物处置设施关闭安全监护计划的；", .art86p1Item5),
    ("（六）放射性废物处置设施关闭后，未按照经批准的安全监护计划进行安全监护的。", .art86p1Item6)]

@[legal_model] def art87p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 87, "1"⟩,
     "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，处二万元以上五万元以下的罚款："⟩
    "第87条条首规定核设施营运单位核事故应急违法行为的双轨罚款。"
    "仅核对第87条第1款导语与抽取记录对照；三项情形另按子项映射。"
    [.art87p1Intro]

@[legal_model] def art87p1UnitMapping : EnumerationMapping art87p1UnitModel :=
  art87p1UnitModel.mapSingleExplicit
    "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，处二万元以上五万元以下的罚款："
    [.art87p1Intro]

@[norm_projection] def art87p1UnitProjection : EnumerationProjection art87p1UnitModel :=
  art87p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art87p1UnitMapping.decodeWrapped "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门" "：")
    (prerequisites := ["违反本法规定，核设施营运单位有下列情形之一"])
    (quantityConstraint := some "十万元以上五十万元以下；直接责任人员二万元以上五万元以下")

@[legal_model] def art87p1Item1Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 87, "1.1"⟩, "（一）未按照规定制定场内核事故应急预案的；"⟩
    "第87条第（一）项列明未按规定制定场内核事故应急预案的情形。" "仅映射第87条第1款第（一）项官方子项。" [.art87p1Item1]
@[legal_model] def art87p1Item1Mapping : EnumerationMapping art87p1Item1Model :=
  art87p1Item1Model.mapSingleExplicit "（一）未按照规定制定场内核事故应急预案的；" [.art87p1Item1]

@[legal_model] def art87p1Item2Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 87, "1.2"⟩, "（二）未按照应急预案配备应急设备，未开展应急工作人员培训或者演练的；"⟩
    "第87条第（二）项列明未配备应急设备或未开展培训演练的情形。" "仅映射第87条第1款第（二）项官方子项。" [.art87p1Item2]
@[legal_model] def art87p1Item2Mapping : EnumerationMapping art87p1Item2Model :=
  art87p1Item2Model.mapSingleExplicit "（二）未按照应急预案配备应急设备，未开展应急工作人员培训或者演练的；" [.art87p1Item2]

@[legal_model] def art87p1Item3Model : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 87, "1.3"⟩, "（三）未按照核事故应急救援工作的要求，实施应急响应支援的。"⟩
    "第87条第（三）项列明未按要求实施应急响应支援的情形。" "仅映射第87条第1款第（三）项官方子项。" [.art87p1Item3]
@[legal_model] def art87p1Item3Mapping : EnumerationMapping art87p1Item3Model :=
  art87p1Item3Model.mapSingleExplicit "（三）未按照核事故应急救援工作的要求，实施应急响应支援的。" [.art87p1Item3]

@[legal_model] def art88p1UnitModel : LegalModel (List PenaltyNormUnit) :=
  art88p1.literalModel
    "第88条规定核设施营运单位未按规定公开相关信息的责令改正与拒不改正罚款。"
    "仅核对第88条第1款全文与抽取记录对照。"
    [.art88p1]

@[legal_model] def art88p1UnitMapping : EnumerationMapping art88p1UnitModel :=
  art88p1UnitModel.mapSingleExplicit
    "违反本法规定，核设施营运单位未按照规定公开相关信息的，由国务院核安全监督管理部门责令改正；拒不改正的，处十万元以上五十万元以下的罚款。"
    [.art88p1]

@[norm_projection] def art88p1UnitProjection : EnumerationProjection art88p1UnitModel :=
  art88p1UnitMapping.statement .penalty "国务院核安全监督管理部门"
    (decode := art88p1UnitMapping.decodeWrapped "违反本法规定，核设施营运单位未按照规定公开相关信息的，由国务院核安全监督管理部门" "。")
    (prerequisites := ["违反本法规定，核设施营运单位未按照规定公开相关信息"])
    (quantityConstraint := some "十万元以上五十万元以下")

@[legal_model] def art89p1AdminModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 89, "1"⟩,
     "违反本法规定，对国务院核安全监督管理部门或者其他有关部门依法进行的监督检查，从事核安全活动的单位拒绝、阻挠的，由国务院核安全监督管理部门或者其他有关部门责令改正，可以处十万元以上五十万元以下的罚款；拒不改正的，暂扣或者吊销其许可证；"⟩
    "第89条前段规定拒绝、阻挠监督检查的责令改正、裁量罚款与暂扣吊销许可证。"
    "仅核对第89条第1款前段与第一条抽取记录对照。"
    [.art89p1Admin]

@[legal_model] def art89p1AdminMapping : EnumerationMapping art89p1AdminModel :=
  art89p1AdminModel.mapSingleExplicit
    "违反本法规定，对国务院核安全监督管理部门或者其他有关部门依法进行的监督检查，从事核安全活动的单位拒绝、阻挠的，由国务院核安全监督管理部门或者其他有关部门责令改正，可以处十万元以上五十万元以下的罚款；拒不改正的，暂扣或者吊销其许可证；"
    [.art89p1Admin]

@[norm_projection] def art89p1AdminProjection : EnumerationProjection art89p1AdminModel :=
  art89p1AdminMapping.statement .penalty "国务院核安全监督管理部门或者其他有关部门"
    (decode := art89p1AdminMapping.decodeWrapped
      "违反本法规定，对国务院核安全监督管理部门或者其他有关部门依法进行的监督检查，从事核安全活动的单位拒绝、阻挠的，由国务院核安全监督管理部门或者其他有关部门" "；")
    (prerequisites := ["违反本法规定，对依法进行的监督检查拒绝、阻挠"])
    (quantityConstraint := some "十万元以上五十万元以下")

@[legal_model] def art89p1SecurityModel : LegalModel (List PenaltyNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 89, "1"⟩,
     "构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"⟩
    "第89条后段规定构成违反治安管理行为的由公安机关依法给予治安管理处罚。"
    "仅核对第89条第1款后段与第二条抽取记录对照。"
    [.art89p1Security]

@[legal_model] def art89p1SecurityMapping : EnumerationMapping art89p1SecurityModel :=
  art89p1SecurityModel.mapSingleExplicit "构成违反治安管理行为的，由公安机关依法给予治安管理处罚。" [.art89p1Security]

@[norm_projection] def art89p1SecurityProjection : EnumerationProjection art89p1SecurityModel :=
  art89p1SecurityMapping.statement .penalty "公安机关"
    (decode := art89p1SecurityMapping.decodeWrapped "构成违反治安管理行为的，由公安机关" "。")
    (prerequisites := ["构成违反治安管理行为"])

end CnLaw.Semantics.NuclearSafetyPenalties
