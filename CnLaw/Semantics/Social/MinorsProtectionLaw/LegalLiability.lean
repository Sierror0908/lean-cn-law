import CnLaw.Semantics.Social.MinorsProtectionLaw.Editions

/-!
# 《中华人民共和国未成年人保护法》第八章 法律责任（第 117–129 条）

本模块以**精确整数“分”（`Nat`，`1 元 = 100 分`）**形式化《中华人民共和国未成年人保护法》
（2024-04-26 第二次修正版）第八章法律责任全部 13 个条文（第 117–129 条），完整刻画每一条的：
- 触发条文范围（含第 119 条与第 127 条原文精确列举清单）、
- 初犯轻档与“拒不改正 / 情节严重 / 造成严重后果”重档的分级跃迁、
- 强制“并处”与裁量“可以并处”的法定区别、
- 违法所得 100 万元（`100_000_000 分`）比例倍数罚款（1–10 倍）与定额区间罚款（10 万–100 万元）切换（第 121、127 条）、
- 单位罚款与直接负责主管人员/其他直接责任人员个人罚款及处分的双轨结构（第 117、119、126、127、128 条）、
- 民事赔偿、治安管理处罚与刑事责任三轨并行规则（第 129 条）。

基于本模块建立的纯内核精确模型，高密度罚则断崖、条文衔接漏列与强制/裁量不对称等反例证明统一收束于 `DefectAnalysis.lean`。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.LegalLiability

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.MinorsProtectionLaw

/-! ## 公共精确罚则输出结构（单位：人民币“分”） -/

/-- 行政/处分法律责任的结构化精确刻画（所有金额单位均为整数“分”，`1 元 = 100 分`）。 -/
@[legal_model] structure PenaltyBand where
  orderRectify : Bool
  warning : Bool
  confiscateIllegalGains : Bool
  fineMinFen : Nat
  fineMaxFen : Nat
  fineMandatory : Bool
  suspendOrRevokeBusiness : Bool
  disciplinarySanction : Bool
  personalFineMinFen : Nat := 0
  personalFineMaxFen : Nat := 0
  deriving DecidableEq, Repr

/-! ## 第 117 条：未履行第 11 条第 2 款强制报告义务造成严重后果的处分 -/

/-- 第 117 条：违反第 11 条第 2 款未履行报告义务且“造成严重后果”的，由上级主管部门或所在单位对直接责任人员依法给予处分（无行政罚款）。 -/
@[legal_model] def art117MandatoryReportSanction :
    LegalModel (FactStatus → FactStatus → Option PenaltyBand) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 117) "1"
       "违反本法第十一条第二款规定，未履行报告义务造成严重后果的，由上级主管部门或者所在单位对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "须同时确证违反第 11 条第 2 款强制报告义务与“造成严重后果”，方触发对直接责任人员的依法处分；本条未规定任何行政罚款或停业吊销证照措施。"
     scopeNote := "任一要件未获确证（否定或未明）时返回 `none`；非公办密切接触单位缺乏行政/政务处分体系的衔接问题见缺陷分析模块。"
     externalFacts := ["是否违反第 11 条第 2 款强制报告义务、是否造成严重后果。"] },
   fun breachedArt11p2 seriousConsequence =>
     if breachedArt11p2 == .established && seriousConsequence == .established then
       some ⟨false, false, false, 0, 0, false, false, true, 0, 0⟩
     else none⟩

theorem art117_requires_serious_consequence (b s : FactStatus) :
    (art117MandatoryReportSanction.expected b s).isSome = true ↔
      b = .established ∧ s = .established := by
  cases b <;> cases s <;> decide

/-! ## 第 118 条：监护人失职或侵权的居村委会劝诫报告与公检法训诫 -/

/-- 第 118 条监护失职两阶处置输入。 -/
@[legal_model] structure Art118GuardianMisconductInput where
  guardianFailedOrInfringed : FactStatus
  seriousCircumstance : FactStatus
  policeReceivedReport : FactStatus
  discoveredInJudicialCase : FactStatus

/-- 第 118 条：依次输出（1）居/村委会劝诫制止、（2）情节严重报公安、（3）公安/检察/法院应当训诫并可责令接受家庭教育指导。 -/
@[legal_model] def art118GuardianMisconductEscalation :
    LegalModel (Art118GuardianMisconductInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 118) "1"
       "未成年人的父母或者其他监护人不依法履行监护职责或者侵犯未成年人合法权益的，由其居住地的居民委员会、村民委员会予以劝诫、制止；情节严重的，居民委员会、村民委员会应当及时向公安机关报告。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 118) "2"
         "公安机关接到报告或者公安机关、人民检察院、人民法院在办理案件过程中发现未成年人的父母或者其他监护人存在上述情形的，应当予以训诫，并可以责令其接受家庭教育指导。",
        .relatedProvision, "第 2 款明确公安接报或公检法办案发现后的强制训诫与可责令家庭教育指导。"⟩]
     methods := [.literal]
     conclusion := "居委会、村委会常态劝诫制止，情节严重方报公安；公安接报或公检法办案发现上述情形即“应当”训诫并“可以”责令接受家庭教育指导。"
     scopeNote := "家庭教育指导令亦与《家庭教育促进法》第 49 条协同适用。"
     externalFacts := ["监护人失职侵权事实、情节是否严重、公安接报及公检法办案发现事实。"] },
   fun x =>
     let admonish := x.guardianFailedOrInfringed
     let reportPolice := x.guardianFailedOrInfringed.and x.seriousCircumstance
     let reprimand := x.guardianFailedOrInfringed.and
       (x.policeReceivedReport.or x.discoveredInJudicialCase)
     (admonish, reportPolice, reprimand)⟩

theorem art118_two_stage_reprimand_iff (x : Art118GuardianMisconductInput) :
    ((art118GuardianMisconductEscalation.expected x).2.2 = .established ↔
      x.guardianFailedOrInfringed = .established ∧
      (x.policeReceivedReport = .established ∨ x.discoveredInJudicialCase = .established)) ∧
    ((art118GuardianMisconductEscalation.expected x).2.2 = .negated ↔
      x.guardianFailedOrInfringed = .negated ∨
      (x.policeReceivedReport = .negated ∧ x.discoveredInJudicialCase = .negated)) := by
  simp [art118GuardianMisconductEscalation,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 119 条：学校、幼儿园等违反第 27、28、39 条的责令改正与处分 -/

/-- 第 119 条原文精确列举的三项触发条文（不含第 40 条性侵害报告义务等）。 -/
@[legal_model, legal_non_action] inductive Art119CoveredArticle where
  | art27 | art28 | art39
  deriving DecidableEq, Repr

@[legal_model] def art119CoveredArticles : LegalModel (List Art119CoveredArticle) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 119) "1"
       "学校、幼儿园、婴幼儿照护服务等机构及其教职员工违反本法第二十七条、第二十八条、第三十九条规定的，由公安、教育、卫生健康、市场监督管理等部门按照职责分工责令改正；拒不改正或者情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "第 119 条正文严格仅列举第 27 条（体罚侮辱）、第 28 条（违规开除与辍学劝返）与第 39 条（学生欺凌），未列入第 40 条（预防与不得隐瞒性侵害性骚扰）及第 33、35、38 条。"
     scopeNote := "本条漏列第 40 条造成的罚则不对称另在缺陷分析模块专门证明。" },
   [.art27, .art28, .art39]⟩

@[legal_model] def art119CoveredArticlesMapping :
    LegalModel.EnumerationMapping art119CoveredArticles where
  entries := [("第二十七条", [.art27]),
              ("第二十八条", [.art28]),
              ("第三十九条", [.art39])]

/-- 第 119 条：违反所列三条之一即触发责令改正；拒不改正或情节严重叠加对直接责任人员依法处分（无行政罚款）。 -/
@[legal_model] def art119SchoolViolationSanction :
    LegalModel ((Art119CoveredArticle → FactStatus) → FactStatus → FactStatus → Option PenaltyBand) :=
  ⟨{ source := art119CoveredArticles.reading.source
     methods := [.literal]
     conclusion := "任一明列条文（27、28、39 条）违规即触发责令改正；拒不改正或情节严重任一成立即叠加依法处分。"
     scopeNote := "仅忠实反映第 119 条正文范围，不擅自扩张至未列条文；加重档事实处于 `.undetermined` 且未被另一加重项确证覆盖时返回 `none`，避免静默坍缩为 `.negated`。"
     externalFacts := ["是否违反第 27、28 或 39 条、是否拒不改正或情节严重。"] },
   fun breached refusedToRectify seriousCircumstance =>
     if anyOf art119CoveredArticles.expected breached != .established then none
     else match refusedToRectify.or seriousCircumstance with
       | .established => some ⟨true, false, false, 0, 0, false, false, true, 0, 0⟩
       | .negated => some ⟨true, false, false, 0, 0, false, false, false, 0, 0⟩
       | .undetermined => none⟩

theorem art119_covered_articles_exact (b : Art119CoveredArticle → FactStatus) (r s : FactStatus) :
    (art119SchoolViolationSanction.expected b r s).isSome = true ↔
      (b .art27 = .established ∨ b .art28 = .established ∨ b .art39 = .established) ∧
      r.or s ≠ .undetermined := by
  cases hr : r.or s <;>
    simp [art119SchoolViolationSanction, art119CoveredArticles, anyOf, hr,
      factStatus_or_established_iff] <;>
    (cases b .art27 <;> cases b .art28 <;> simp)

/-! ## 第 120 条：未给予免费或优惠待遇的阶梯罚款 -/

/-- 第 120 条：违反第 44、45、47 条未给予免费或优惠待遇——一档责令限期改正+警告，拒不改正二档并处 1 万至 10 万元罚款（`1_000_000..10_000_000` 分）。 -/
@[legal_model] def art120ConcessionDenialFine :
    LegalModel (FactStatus → FactStatus → Option PenaltyBand) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 120) "1"
       "违反本法第四十四条、第四十五条、第四十七条规定，未给予未成年人免费或者优惠待遇的，由市场监督管理、文化和旅游、交通运输等部门按照职责分工责令限期改正，给予警告；拒不改正的，处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "初犯无罚款（仅责令限期改正与警告）；拒不改正触发强制 10,000 元至 100,000 元罚款，且不设情节严重直接跳档通道。"
     scopeNote := "所有金额以整数分表示：`10_000 元 = 1_000_000 分`，`100_000 元 = 10_000_000 分`；`refusedToRectify` 为 `.undetermined` 时返回 `none`，不坍缩为一档轻罚。"
     externalFacts := ["是否违反第 44、45 或 47 条未给优惠、是否拒不改正。"] },
   fun breached refusedToRectify =>
     if breached != .established then none
     else match refusedToRectify with
       | .established =>
         some ⟨true, true, false, 1000000, 10000000, true, false, false, 0, 0⟩
       | .negated =>
         some ⟨true, true, false, 0, 0, false, false, false, 0, 0⟩
       | .undetermined => none⟩

theorem art120_fine_band_iff :
    art120ConcessionDenialFine.expected .established .negated =
      some ⟨true, true, false, 0, 0, false, false, false, 0, 0⟩ ∧
    art120ConcessionDenialFine.expected .established .established =
      some ⟨true, true, false, 1000000, 10000000, true, false, false, 0, 0⟩ ∧
    art120ConcessionDenialFine.expected .established .undetermined = none := by
  decide

/-! ## 第 121 条：违反第 50、51 条的阶梯与 100 万元违法所得比例罚款 -/

/-- 第 121 条：一档责令限期改正+警告+没收违法所得+可并处 10 万元以下罚款；拒不改正或情节严重二档停产吊销，违法所得 ≥ 100 万元并处 1–10 倍罚款，不足 100 万元或无违法所得并处 10 万–100 万元罚款。 -/
@[legal_model] def art121HarmfulPublicationPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Option PenaltyBand) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 121) "1"
       "违反本法第五十条、第五十一条规定的，由新闻出版、广播电视、电影、网信等部门按照职责分工责令限期改正，给予警告，没收违法所得，可以并处十万元以下罚款；拒不改正或者情节严重的，责令暂停相关业务、停产停业或者吊销营业执照、吊销相关许可证，违法所得一百万元以上的，并处违法所得一倍以上十倍以下的罚款，没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "重档以违法所得 `100_000_000 分`（100 万元）为精确分界：`gain < 100_000_000` 固定为 `[10_000_000, 100_000_000]` 分，`gain ≥ 100_000_000` 切换为 `[gain, 10 * gain]` 分。"
     scopeNote := "999,999.99 元至 1,000,000.00 元的 1 分 10 倍断崖跃迁及 10 万元档位重叠在缺陷分析模块严格证明；加重要件为 `.undetermined` 且未被另一加重项确证覆盖时返回 `none`，不坍缩为一档轻罚。"
     externalFacts := ["是否违反第 50 或 51 条、是否拒不改正或情节严重、核定违法所得（分）。"] },
   fun breached refusedToRectify seriousCircumstance illegalGainFen =>
     if breached != .established then none
     else match refusedToRectify.or seriousCircumstance with
       | .established =>
         if illegalGainFen ≥ 100000000 then
           some ⟨true, true, true, illegalGainFen, 10 * illegalGainFen, true, true, false, 0, 0⟩
         else
           some ⟨true, true, true, 10000000, 100000000, true, true, false, 0, 0⟩
       | .negated =>
         some ⟨true, true, true, 0, 10000000, false, false, false, 0, 0⟩
       | .undetermined => none⟩

theorem art121_tier_and_gain_bounds (g : Nat) :
    (g < 100000000 →
      art121HarmfulPublicationPenalty.expected .established .established .negated g =
        some ⟨true, true, true, 10000000, 100000000, true, true, false, 0, 0⟩) ∧
    (100000000 ≤ g →
      art121HarmfulPublicationPenalty.expected .established .established .negated g =
        some ⟨true, true, true, g, 10 * g, true, true, false, 0, 0⟩) := by
  constructor
  · intro h
    have hnot : ¬ (g ≥ 100000000) := by omega
    simp [art121HarmfulPublicationPenalty, FactStatus.or, hnot]
  · intro h
    simp [art121HarmfulPublicationPenalty, FactStatus.or, h]

/-- 三值回归定理：第 121 条加重档要件未明（`.undetermined`）且未被另一加重项确证覆盖时返回 `none`
（严禁静默坍缩为 `.negated` 从而错误适用一档 10 万元封顶轻罚）；仅双项均否定返回一档，任一项已确证即确定进入重档。 -/
theorem art121_undetermined_aggravation_does_not_collapse_to_tier1 :
    art121HarmfulPublicationPenalty.expected .established .undetermined .undetermined 200_000_000 = none ∧
    art121HarmfulPublicationPenalty.expected .established .negated .undetermined 200_000_000 = none ∧
    art121HarmfulPublicationPenalty.expected .established .undetermined .negated 200_000_000 = none ∧
    art121HarmfulPublicationPenalty.expected .established .negated .negated 200_000_000 =
      some ⟨true, true, true, 0, 10000000, false, false, false, 0, 0⟩ ∧
    art121HarmfulPublicationPenalty.expected .established .established .undetermined 200_000_000 =
      some ⟨true, true, true, 200000000, 2000000000, true, true, false, 0, 0⟩ := by
  decide

/-- 第 121 条全分量全称刻画：对任意违规三态 `b`、拒不改正 `r`、情节严重 `s` 与违法所得 `g`，
完整锁定未成立、加重未明返回 `none`、一档及二档（`< 100 万元` 固定与 `≥ 100 万元` 一至十倍）全部十个字段。 -/
theorem art121HarmfulPublicationPenalty_spec (b r s : FactStatus) (g : Nat) :
    (b ≠ .established → art121HarmfulPublicationPenalty.expected b r s g = none) ∧
    (b = .established → r.or s = .undetermined →
      art121HarmfulPublicationPenalty.expected b r s g = none) ∧
    (b = .established → r = .negated → s = .negated →
      art121HarmfulPublicationPenalty.expected b r s g =
        some ⟨true, true, true, 0, 10000000, false, false, false, 0, 0⟩) ∧
    (b = .established → (r = .established ∨ s = .established) → g < 100000000 →
      art121HarmfulPublicationPenalty.expected b r s g =
        some ⟨true, true, true, 10000000, 100000000, true, true, false, 0, 0⟩) ∧
    (b = .established → (r = .established ∨ s = .established) → 100000000 ≤ g →
      art121HarmfulPublicationPenalty.expected b r s g =
        some ⟨true, true, true, g, 10 * g, true, true, false, 0, 0⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hb; cases b <;> simp_all [art121HarmfulPublicationPenalty]
  · intro hb hu; subst hb; simp [art121HarmfulPublicationPenalty, hu]
  · intro hb hr hs; subst hb; subst hr; subst hs; simp [art121HarmfulPublicationPenalty, FactStatus.or]
  · intro hb hor hlt
    have hnot : ¬ (g ≥ 100000000) := by omega
    subst hb
    rcases hor with hr | hs
    · subst hr; cases s <;> simp [art121HarmfulPublicationPenalty, FactStatus.or, hnot]
    · subst hs; cases r <;> simp [art121HarmfulPublicationPenalty, FactStatus.or, hnot]
  · intro hb hor hge
    subst hb
    rcases hor with hr | hs
    · subst hr; cases s <;> simp [art121HarmfulPublicationPenalty, FactStatus.or, hge]
    · subst hs; cases r <;> simp [art121HarmfulPublicationPenalty, FactStatus.or, hge]

/-! ## 第 122–126 条：公共场所/住宿、娱乐烟酒刀具、禁烟禁酒、用工与入职查询罚则 -/

/-- 第 122 条：违反第 56 条第 2 款或第 57 条——一档责令限期改正+警告；拒不改正或造成严重后果二档停业整顿或吊销证照并处 1 万至 10 万元罚款。 -/
@[legal_model] def art122VenueAlertAndLodgingPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus → Option PenaltyBand) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 122) "1"
       "场所运营单位违反本法第五十六条第二款规定、住宿经营者违反本法第五十七条规定的，由市场监督管理、应急管理、公安等部门按照职责分工责令限期改正，给予警告；拒不改正或者造成严重后果的，责令停业整顿或者吊销营业执照、吊销相关许可证，并处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "仅覆盖第 56 条第 2 款（大型场所走失警报）与第 57 条（住宿入住询问报告），二档触发条件为拒不改正或造成严重后果。"
     scopeNote := "第 56 条第 1、3 款未纳入本条罚则；加重要件为 `.undetermined` 且未被另一加重项确证覆盖时返回 `none`，不坍缩为一档。"
     externalFacts := ["是否违反第 56 条第 2 款或第 57 条、是否拒不改正或造成严重后果。"] },
   fun breached refusedToRectify seriousConsequence =>
     if breached != .established then none
     else match refusedToRectify.or seriousConsequence with
       | .established =>
         some ⟨true, true, false, 1000000, 10000000, true, true, false, 0, 0⟩
       | .negated =>
         some ⟨true, true, false, 0, 0, false, false, false, 0, 0⟩
       | .undetermined => none⟩

theorem art122_aggravated_fine_iff :
    art122VenueAlertAndLodgingPenalty.expected .established .negated .established =
      some ⟨true, true, false, 1000000, 10000000, true, true, false, 0, 0⟩ ∧
    art122VenueAlertAndLodgingPenalty.expected .established .negated .negated =
      some ⟨true, true, false, 0, 0, false, false, false, 0, 0⟩ ∧
    art122VenueAlertAndLodgingPenalty.expected .established .undetermined .negated = none := by
  decide

/-- 第 123 条：违反第 58 条、第 59 条第 1 款或第 60 条——一档可并处 5 万元以下罚款；拒不改正或情节严重二档停业吊销且“可以并处”5 万至 50 万元罚款（裁量性罚款）。 -/
@[legal_model] def art123UnsuitableVenueTobaccoKnifePenalty :
    LegalModel (FactStatus → FactStatus → FactStatus → Option PenaltyBand) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 123) "1"
       "相关经营者违反本法第五十八条、第五十九条第一款、第六十条规定的，由文化和旅游、市场监督管理、烟草专卖、公安等部门按照职责分工责令限期改正，给予警告，没收违法所得，可以并处五万元以下罚款；拒不改正或者情节严重的，责令停业整顿或者吊销营业执照、吊销相关许可证，可以并处五万元以上五十万元以下罚款。"
     methods := [.literal]
     conclusion := "一档（`0..5_000_000` 分）与二档（`5_000_000..50_000_000` 分）原文均写作“可以并处”（`fineMandatory = false`），区别于第 125、126 条重档强制“并处”。"
     scopeNote := "精确记录 `50_000 元` 处的上下档重叠与裁量性质；加重要件为 `.undetermined` 且未被另一加重项确证覆盖时返回 `none`，不坍缩为一档。"
     externalFacts := ["是否违反第 58 条、第 59 条第 1 款或第 60 条、是否拒不改正或情节严重。"] },
   fun breached refusedToRectify seriousCircumstance =>
     if breached != .established then none
     else match refusedToRectify.or seriousCircumstance with
       | .established =>
         some ⟨true, true, true, 5000000, 50000000, false, true, false, 0, 0⟩
       | .negated =>
         some ⟨true, true, true, 0, 5000000, false, false, false, 0, 0⟩
       | .undetermined => none⟩

theorem art123_discretionary_tier2_fine :
    (art123UnsuitableVenueTobaccoKnifePenalty.expected .established .established .negated).map
      (fun b => (b.fineMinFen, b.fineMaxFen, b.fineMandatory)) =
    some (5000000, 50000000, false) ∧
    art123UnsuitableVenueTobaccoKnifePenalty.expected .established .undetermined .undetermined = none := by
  decide

/-- 第 124 条：违反第 59 条第 2 款吸烟饮酒的双主体罚则——前项为个人（责令改正+警告+可并处 500 元以下），后项为未及时制止的场所管理者（警告+并处 1 万元以下）。 -/
@[legal_model] def art124SmokingDrinkingPenalty :
    LegalModel (FactStatus → FactStatus → Option PenaltyBand × Option PenaltyBand) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 124) "1"
       "违反本法第五十九条第二款规定，在学校、幼儿园和其他未成年人集中活动的公共场所吸烟、饮酒的，由卫生健康、教育、市场监督管理等部门按照职责分工责令改正，给予警告，可以并处五百元以下罚款；场所管理者未及时制止的，由卫生健康、教育、市场监督管理等部门按照职责分工给予警告，并处一万元以下罚款。"
     methods := [.literal]
     conclusion := "个人罚款为裁量性 `≤ 50_000` 分（500 元），场所管理者未及时制止为强制“并处” `≤ 1_000_000` 分（1 万元，但无正数法定下限）。"
     scopeNote := "分别输出吸烟饮酒行为人罚则与场所管理者罚则。"
     externalFacts := ["集中场所吸烟饮酒事实、场所管理者是否未及时制止。"] },
   fun personViolated managerFailedToStop =>
     let pBand := if personViolated == .established then
         some ⟨true, true, false, 0, 50000, false, false, false, 0, 0⟩
       else none
     let mBand := if personViolated == .established && managerFailedToStop == .established then
         some ⟨false, true, false, 0, 1000000, true, false, false, 0, 0⟩
       else none
     (pBand, mBand)⟩

theorem art124_dual_subject_fines :
    art124SmokingDrinkingPenalty.expected .established .established =
      (some ⟨true, true, false, 0, 50000, false, false, false, 0, 0⟩,
       some ⟨false, true, false, 0, 1000000, true, false, false, 0, 0⟩) := by
  decide

/-- 第 125 条：违反第 61 条招用未成年人或有害表演——一档可并处 10 万元以下罚款；拒不改正或情节严重二档停产吊销并处 10 万至 100 万元强制罚款。 -/
@[legal_model] def art125ChildLaborPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus → Option PenaltyBand) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 125) "1"
       "违反本法第六十一条规定的，由文化和旅游、人力资源和社会保障、市场监督管理等部门按照职责分工责令限期改正，给予警告，没收违法所得，可以并处十万元以下罚款；拒不改正或者情节严重的，责令停产停业或者吊销营业执照、吊销相关许可证，并处十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "一档为裁量罚款 `0..10_000_000` 分（10 万元以下），二档转为强制并处 `10_000_000..100_000_000` 分（10 万至 100 万元）并停产停业或吊销证照。"
     scopeNote := "与《禁止使用童工规定》按月定额罚款规则的竞合另依特别法与择一重处原则核定；加重要件为 `.undetermined` 且未被另一加重项确证覆盖时返回 `none`，不坍缩为一档。"
     externalFacts := ["是否违反第 61 条、是否拒不改正或情节严重。"] },
   fun breached refusedToRectify seriousCircumstance =>
     if breached != .established then none
     else match refusedToRectify.or seriousCircumstance with
       | .established =>
         some ⟨true, true, true, 10000000, 100000000, true, true, false, 0, 0⟩
       | .negated =>
         some ⟨true, true, true, 0, 10000000, false, false, false, 0, 0⟩
       | .undetermined => none⟩

theorem art125_child_labor_fine_tiers :
    (art125ChildLaborPenalty.expected .established .negated .negated).map
      (fun b => (b.fineMaxFen, b.fineMandatory)) = some (10000000, false) ∧
    (art125ChildLaborPenalty.expected .established .negated .established).map
      (fun b => (b.fineMinFen, b.fineMaxFen, b.fineMandatory)) = some (10000000, 100000000, true) ∧
    art125ChildLaborPenalty.expected .established .negated .undetermined = none := by
  decide

/-- 第 126 条：密切接触未成年人单位违反第 62 条入职查询或录用/续聘禁业人员——一档即强制“并处”5 万元以下罚款；拒不改正或造成严重后果二档停业吊销+强制并处 5 万至 50 万元罚款+对直接责任人员处分。 -/
@[legal_model] def art126CloseContactQueryPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus → Option PenaltyBand) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 126) "1"
       "密切接触未成年人的单位违反本法第六十二条规定，未履行查询义务，或者招用、继续聘用具有相关违法犯罪记录人员的，由教育、人力资源和社会保障、市场监督管理等部门按照职责分工责令限期改正，给予警告，并处五万元以下罚款；拒不改正或者造成严重后果的，责令停业整顿或者吊销营业执照、吊销相关许可证，并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "一档即采取强制并处 50,000 元以下罚款（无正数下限）；二档须“拒不改正”或“造成严重后果”，同时叠加停业吊销、50,000–500,000 元强制罚款与责任人员处分。"
     scopeNote := "一档强制并处与第 125 条童工一档“可以并处”形成法定力度对照；加重要件为 `.undetermined` 且未被另一加重项确证覆盖时返回 `none`，不坍缩为一档。"
     externalFacts := ["是否违反第 62 条查询或禁业录用续聘规则、是否拒不改正或造成严重后果。"] },
   fun breached refusedToRectify seriousConsequence =>
     if breached != .established then none
     else match refusedToRectify.or seriousConsequence with
       | .established =>
         some ⟨true, true, false, 5000000, 50000000, true, true, true, 0, 0⟩
       | .negated =>
         some ⟨true, true, false, 0, 5000000, true, false, false, 0, 0⟩
       | .undetermined => none⟩

theorem art126_mandatory_tier1_and_tier2_iff :
    (art126CloseContactQueryPenalty.expected .established .negated .negated).map
      (fun b => (b.fineMaxFen, b.fineMandatory, b.disciplinarySanction)) =
      some (5000000, true, false) ∧
    (art126CloseContactQueryPenalty.expected .established .established .negated).map
      (fun b => (b.fineMinFen, b.fineMaxFen, b.fineMandatory, b.disciplinarySanction)) =
      some (5000000, 50000000, true, true) ∧
    art126CloseContactQueryPenalty.expected .established .undetermined .negated = none := by
  decide

/-! ## 第 127 条：网络保护高额罚则（精准列举 7 条 + 100 万元断崖 + 个人双罚） -/

/-- 第 127 条原文精确列举的 7 个网络保护触发条文（漏列第 69、78 条）。 -/
@[legal_model, legal_non_action] inductive Art127CoveredArticle where
  | art72 | art73 | art74 | art75 | art76 | art77 | art80
  deriving DecidableEq, Repr

@[legal_model] def art127CoveredArticles : LegalModel (List Art127CoveredArticle) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 127) "1"
       "信息处理者违反本法第七十二条规定，或者网络产品和服务提供者违反本法第七十三条、第七十四条、第七十五条、第七十六条、第七十七条、第八十条规定的，由公安、网信、电信、新闻出版、广播电视、文化和旅游等有关部门按照职责分工责令改正，给予警告，没收违法所得，违法所得一百万元以上的，并处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他责任人员处一万元以上十万元以下罚款；拒不改正或者情节严重的，并可以责令暂停相关业务、停业整顿、关闭网站、吊销营业执照或者吊销相关许可证。"
     methods := [.literal]
     conclusion := "第 127 条精确覆盖信息处理者违反第 72 条及网络产品服务提供者违反第 73、74、75、76、77、80 条，未包含第 69 条保护软件与第 78 条投诉举报渠道（后由《未成年人网络保护条例》第 51、53 条补齐）。"
     scopeNote := "针对第 77 条第 1 款实施网络欺凌的自然人主体亦不适用本条。" },
   [.art72, .art73, .art74, .art75, .art76, .art77, .art80]⟩

@[legal_model] def art127CoveredArticlesMapping :
    LegalModel.EnumerationMapping art127CoveredArticles where
  entries := [("第七十二条", [.art72]),
              ("第七十三条", [.art73]),
              ("第七十四条", [.art74]),
              ("第七十五条", [.art75]),
              ("第七十六条", [.art76]),
              ("第七十七条", [.art77]),
              ("第八十条", [.art80])]

/-- 第 127 条：无轻档免罚缓冲，初犯即强制并处高额单位罚款（以违法所得 100 万元为界分 1–10 倍或 10 万–100 万元）与 1 万–10 万元个人罚款；拒不改正或情节严重可并处停业关站吊销证照（`suspendOrRevokeBusiness = true` 表示附加裁量可用，`false` 仅在两项加重均否定 `.negated` 时输出，任一加重未明且无另一项确证时返回 `none`）。 -/
@[legal_model] def art127NetworkViolationPenalty :
    LegalModel ((Art127CoveredArticle → FactStatus) → FactStatus → FactStatus → Nat → Option PenaltyBand) :=
  ⟨{ source := art127CoveredArticles.reading.source
     methods := [.literal]
     conclusion := "与第 121 条初犯可免罚不同，第 127 条初犯即直接触发强制单位罚款及直接责任人员 `1_000_000..10_000_000` 分（1 万–10 万元）双罚制；同样在违法所得 `100_000_000` 分处存在 10 倍跳跃断崖。"
     scopeNote := "拒不改正或情节严重时，暂停业务、停业整顿、关闭网站、吊销证照写作“并可以责令”（`suspendOrRevokeBusiness = true` 表征该附加措施具备法定可用性）；仅当两项加重均 `.negated` 时输出 `suspendOrRevokeBusiness = false`（确定不适用）；加重要件为 `.undetermined` 且未被另一加重项确证覆盖时返回 `none`，严禁以布尔 `false` 混同事实未明与确定不适用。"
     externalFacts := ["违规条文、是否拒不改正或情节严重、核定违法所得（分）。"] },
   fun breached refusedToRectify seriousCircumstance illegalGainFen =>
     if anyOf art127CoveredArticles.expected breached != .established then none
     else match refusedToRectify.or seriousCircumstance with
       | .established =>
         if illegalGainFen ≥ 100000000 then
           some ⟨true, true, true, illegalGainFen, 10 * illegalGainFen, true, true, false, 1000000, 10000000⟩
         else
           some ⟨true, true, true, 10000000, 100000000, true, true, false, 1000000, 10000000⟩
       | .negated =>
         if illegalGainFen ≥ 100000000 then
           some ⟨true, true, true, illegalGainFen, 10 * illegalGainFen, true, false, false, 1000000, 10000000⟩
         else
           some ⟨true, true, true, 10000000, 100000000, true, false, false, 1000000, 10000000⟩
       | .undetermined => none⟩

/-- 第 127 条全称触发、全分量罚则区间与附加裁量可用性定理：
对任意 7 条违规向量（`b`）、拒不改正（`r`）、情节严重（`s`）与核定违法所得分（`g`），同时证明：
1. 触发与三值边界：返回 `some` 当且仅当第 72/73/74/75/76/77/80 条任一已确证且 `r.or s ≠ .undetermined`；
2. 全 10 分量精确区间：分别在 `r = .established ∨ s = .established`（`suspendOrRevokeBusiness = true`，附加裁量可用）与 `r = .negated ∧ s = .negated`（`suspendOrRevokeBusiness = false`，附加措施确定不适用）下，对 `g < 100_000_000` 与 `100_000_000 ≤ g` 锁定全部十个分量；未触发或 `r.or s = .undetermined` 均返回 `none`；
3. 具体反模型复验：覆盖仅第 75 条双否 100 万元、信息处理者仅第 72 条不拒改但情节严重且无所得（拒绝 `or -> and` 与“仅看第 75 条”两类改写）及仅第 72 条加重未明返回 `none`。 -/
theorem art127_network_fine_and_personal_penalty
    (b : Art127CoveredArticle → FactStatus) (r s : FactStatus) (g : Nat) :
    let triggered : Prop :=
      b .art72 = .established ∨ b .art73 = .established ∨ b .art74 = .established ∨
      b .art75 = .established ∨ b .art76 = .established ∨ b .art77 = .established ∨
      b .art80 = .established
    let onlyArt72 : Art127CoveredArticle → FactStatus :=
      fun a => if a = .art72 then .established else .negated
    let onlyArt75 : Art127CoveredArticle → FactStatus :=
      fun a => if a = .art75 then .established else .negated
    ((art127NetworkViolationPenalty.expected b r s g).isSome = true ↔
      triggered ∧ r.or s ≠ .undetermined) ∧
    (triggered → (r = .established ∨ s = .established) → g < 100000000 →
      art127NetworkViolationPenalty.expected b r s g =
        some ⟨true, true, true, 10000000, 100000000, true, true, false, 1000000, 10000000⟩) ∧
    (triggered → (r = .established ∨ s = .established) → 100000000 ≤ g →
      art127NetworkViolationPenalty.expected b r s g =
        some ⟨true, true, true, g, 10 * g, true, true, false, 1000000, 10000000⟩) ∧
    (triggered → r = .negated → s = .negated → g < 100000000 →
      art127NetworkViolationPenalty.expected b r s g =
        some ⟨true, true, true, 10000000, 100000000, true, false, false, 1000000, 10000000⟩) ∧
    (triggered → r = .negated → s = .negated → 100000000 ≤ g →
      art127NetworkViolationPenalty.expected b r s g =
        some ⟨true, true, true, g, 10 * g, true, false, false, 1000000, 10000000⟩) ∧
    ((¬ triggered ∨ r.or s = .undetermined) →
      art127NetworkViolationPenalty.expected b r s g = none) ∧
    art127NetworkViolationPenalty.expected onlyArt75 .negated .negated 100000000 =
      some ⟨true, true, true, 100000000, 1000000000, true, false, false, 1000000, 10000000⟩ ∧
    art127NetworkViolationPenalty.expected onlyArt72 .negated .established 0 =
      some ⟨true, true, true, 10000000, 100000000, true, true, false, 1000000, 10000000⟩ ∧
    art127NetworkViolationPenalty.expected onlyArt72 .negated .undetermined 0 = none := by
  have htrig : anyOf art127CoveredArticles.expected b = .established ↔
      (b .art72 = .established ∨ b .art73 = .established ∨ b .art74 = .established ∨
       b .art75 = .established ∨ b .art76 = .established ∨ b .art77 = .established ∨
       b .art80 = .established) := by
    simp [art127CoveredArticles, anyOf, factStatus_or_established_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · by_cases ha : anyOf art127CoveredArticles.expected b = .established
    · have ht := htrig.mp ha
      cases hr : r.or s <;> by_cases hg : 100000000 ≤ g <;>
        simp [art127NetworkViolationPenalty, ha, hr, hg, ht]
    · have hnt : ¬ (b .art72 = .established ∨ b .art73 = .established ∨ b .art74 = .established ∨
          b .art75 = .established ∨ b .art76 = .established ∨ b .art77 = .established ∨
          b .art80 = .established) := fun h => ha (htrig.mpr h)
      simp [art127NetworkViolationPenalty, ha, hnt]
  · intro ht hrs hlt
    have ha : anyOf art127CoveredArticles.expected b = .established := htrig.mpr ht
    have hr : r.or s = .established := (factStatus_or_established_iff r s).mpr hrs
    have hnot : ¬ (100000000 ≤ g) := by omega
    simp [art127NetworkViolationPenalty, ha, hr, hnot]
  · intro ht hrs hge
    have ha : anyOf art127CoveredArticles.expected b = .established := htrig.mpr ht
    have hr : r.or s = .established := (factStatus_or_established_iff r s).mpr hrs
    simp [art127NetworkViolationPenalty, ha, hr, hge]
  · intro ht hrn hsn hlt
    have ha : anyOf art127CoveredArticles.expected b = .established := htrig.mpr ht
    have hnot : ¬ (100000000 ≤ g) := by omega
    simp [art127NetworkViolationPenalty, ha, hrn, hsn, FactStatus.or, hnot]
  · intro ht hrn hsn hge
    have ha : anyOf art127CoveredArticles.expected b = .established := htrig.mpr ht
    simp [art127NetworkViolationPenalty, ha, hrn, hsn, FactStatus.or, hge]
  · intro h
    rcases h with hnt | hru
    · have ha : anyOf art127CoveredArticles.expected b ≠ .established := fun h => hnt (htrig.mp h)
      simp [art127NetworkViolationPenalty, ha]
    · by_cases ha : anyOf art127CoveredArticles.expected b = .established <;>
        simp [art127NetworkViolationPenalty, ha, hru]

/-! ## 第 128–129 条：国家机关工作人员渎职处分与民事/治安/刑事三轨追责 -/

/-- 第 128 条：国家机关工作人员玩忽职守、滥用职权、徇私舞弊损害未成年人合法权益，依法给予处分。 -/
@[legal_model] def art128OfficialMisconductSanction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 128) "1"
       "国家机关工作人员玩忽职守、滥用职权、徇私舞弊，损害未成年人合法权益的，依法给予处分。"
     methods := [.literal]
     conclusion := "国家机关工作人员具备玩忽职守、滥用职权、徇私舞弊之一并造成损害未成年人合法权益结果的，即触发依法处分。"
     scopeNote := "构成犯罪的另依第 129 条第 2 款及刑法渎职罪追究刑事责任。"
     externalFacts := ["国家机关工作人员身份、三类渎职行为及损害未成年人合法权益事实。"] },
   fun isOfficial neglect abuse favoritism harmedMinorRights =>
     checked isOfficial
       ((neglect.or (abuse.or favoritism)).and harmedMinorRights)⟩

theorem art128_official_sanction_iff (o n a f h : FactStatus) (ho : o = .established) :
    (art128OfficialMisconductSanction.expected o n a f h = .established ↔
      (n = .established ∨ a = .established ∨ f = .established) ∧ h = .established) ∧
    (art128OfficialMisconductSanction.expected o n a f h = .negated ↔
      (n = .negated ∧ a = .negated ∧ f = .negated) ∨ h = .negated) := by
  simp [art128OfficialMisconductSanction, ho, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 129 条：违反本法造成损害的民事责任、构成违反治安管理行为的治安管理处罚及构成犯罪的刑事责任三轨并存。 -/
@[legal_model] def art129CivilPublicSecurityCriminal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 129) "1"
       "违反本法规定，侵犯未成年人合法权益，造成人身、财产或者其他损害的，依法承担民事责任。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 129) "2"
         "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。",
        .relatedProvision, "第 2 款规定违反治安管理处罚与刑事责任衔接。"⟩]
     methods := [.literal]
     conclusion := "民事赔偿、治安管理处罚与刑事责任三项追责轨道分别按各自法定要件独立触发，不互相排斥。"
     scopeNote := "行政罚款与民事赔偿、罚金折抵等竞合规则另见《行政处罚法》与《民法典》。"
     externalFacts := ["违反本法事实、造成人身财产或其他损害、构成违反治安管理行为及构成犯罪认定。"] },
   fun breachedLaw causedDamage publicSecurityViolation constitutesCrime =>
     (breachedLaw.and causedDamage,
      breachedLaw.and publicSecurityViolation,
      breachedLaw.and constitutesCrime)⟩

theorem art129_three_liability_tracks_iff (b d p c : FactStatus) (hb : b = .established) :
    art129CivilPublicSecurityCriminal.expected b d p c = (d, p, c) := by
  simp [art129CivilPublicSecurityCriminal, hb, FactStatus.established_and]

end CnLaw.Semantics.Social.MinorsProtectionLaw.LegalLiability
