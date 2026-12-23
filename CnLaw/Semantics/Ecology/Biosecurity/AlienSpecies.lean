import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国生物安全法 · 外来物种禁令与行政责任
2020-10-17 通过，2021-04-15 施行，2024-04-26 修正并于公布当日施行。
https://www.mee.gov.cn/ywgz/fgbz/fl/202612/t20261209_1189054.shtml
https://www.forestry.gov.cn/c/www/xxyd/559916.jhtml

第60条第3款按主体、行为及其批准范围判断禁令，第81条逐款核对附随措施和罚款（分）。
一次输入只对应一个行为。事实未明保留待核，不裁判管辖、一般减免或数行为的处罚合并。
-/

namespace CnLaw.Semantics.Biosecurity
open CnLaw CnLaw.Organization

@[legal_source] def art60p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_018", "2024-04-26", 60, "3"⟩
  quotation := "任何单位和个人未经批准，不得擅自引进、释放或者丢弃外来物种。"

/-- 禁令同时约束单位和自然人。 -/
@[legal_model, legal_non_action] inductive Actor where
  | organization | individual
  deriving DecidableEq

@[legal_model] def actors : LegalModel (List Actor) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "任何分别修饰单位和个人，二者均受约束。"
     scopeNote := "只区分本款主体，不按营利目的细分。" }, [.organization, .individual]⟩

@[legal_model] def actorTerms : LegalModel.EnumerationMapping actors :=
  { entries := [("单位", [.organization]), ("个人", [.individual])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 引进、释放、丢弃分别核定，前一行为的批准不自动传递。 -/
@[legal_model, legal_action] inductive Act where
  | introduce | release | discard
  deriving DecidableEq

@[legal_model] def acts : LegalModel (List Act) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "或者连接三个独立行为，单项即可进入审查。"
     scopeNote := "仅指本款所涉外来物种的行为。" }, [.introduce, .release, .discard]⟩

@[legal_model] def actTerms : LegalModel.EnumerationMapping acts :=
  { entries := [("引进", [.introduce]), ("释放", [.release]), ("丢弃", [.discard])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 共享词汇只表达实施行为这一上位概念。具体动作在 Act 中保留。 -/
@[legal_model] def concepts : LegalModel (Act → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "三项均指主体实施的行为，不指机关批准行为。"
     scopeNote := "共享 conduct 不决定处罚分流，也不表示三项同义。" }, fun _ => [.conduct]⟩

/-- alien 为外来物种属性，done 为该行为发生，approved 为批准覆盖本次行为。
将擅自理解为未获相应批准而自行实施，不另推定明知或危害结果。 -/
@[legal_model] def violation (who : Actor) (act : Act) (alien done approved : FactStatus) :
    FactStatus :=
  if who ∈ actors.expected ∧ act ∈ acts.expected then
    (alien.and done).and approved.not
  else .negated

@[legal_model] def ban : LegalModel (Actor → Act → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "未经批准限定三项行为，客体是外来物种，不附加入侵物种名录条件。"
     scopeNote := "本款禁令，不据此反推批准制度或其他行为的合法性。"
     assumptions := ["擅自按未经相应批准自行实施理解。"]
     externalFacts := ["主体、物种属性、具体行为及批准的效力和范围逐项核定。"] }, violation⟩

/-- 对两类主体、三项行为都必须同时满足三项事实。 -/
theorem ban_iff (w : Actor) (a : Act) (x d p : FactStatus) :
    ban.expected w a x d p = .established ↔
      x = .established ∧ d = .established ∧ p = .negated := by
  have h : w ∈ actors.expected ∧ a ∈ acts.expected := by cases w <;> cases a <;> decide
  change violation w a x d p = _ ↔ _
  rw [violation, ite_eq_left h]
  cases x <;> cases d <;> cases p <;> decide

/-- 任一要件被排除即否定本款路径，未知批准不能充当未获批准。 -/
theorem excluded_iff (w : Actor) (a : Act) (x d p : FactStatus) :
    ban.expected w a x d p = .negated ↔
      x = .negated ∨ d = .negated ∨ p = .established := by
  have h : w ∈ actors.expected ∧ a ∈ acts.expected := by cases w <;> cases a <;> decide
  change violation w a x d p = _ ↔ _
  rw [violation, ite_eq_left h]
  cases x <;> cases d <;> cases p <;> decide

@[legal_source] def art81p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_018", "2024-04-26", 81, "1"⟩
  quotation := "违反本法规定，未经批准，擅自引进外来物种的，由县级以上人民政府有关部门根据职责分工，没收引进的外来物种，并处五万元以上二十五万元以下的罚款。"

@[legal_source] def art81p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_018", "2024-04-26", 81, "2"⟩
  quotation := "违反本法规定，未经批准，擅自释放或者丢弃外来物种的，由县级以上人民政府有关部门根据职责分工，责令限期捕回、找回释放或者丢弃的外来物种，处一万元以上五万元以下的罚款。"

/-- 对拟处罚金额的核对与两项措施分别输出。recovery 指责令限期捕回、找回，
不判定已经找回。金额不合档不消灭相关措施。 -/
@[legal_model] structure Check where
  confiscation : FactStatus
  recovery : FactStatus
  fineFits : FactStatus
  deriving DecidableEq

@[legal_model] def check (who : Actor) (act : Act) (alien done approved : FactStatus)
    (fen : Nat) : Check :=
  let v := ban.expected who act alien done approved
  match act with
  | .introduce =>
    ⟨v, .negated, if 5000000 ≤ fen ∧ fen ≤ 25000000 then v else .negated⟩
  | .release | .discard =>
    ⟨.negated, v, if 1000000 ≤ fen ∧ fen ≤ 5000000 then v else .negated⟩

@[legal_model] def sanction :
    LegalModel (Actor → Act → FactStatus → FactStatus → FactStatus → Nat → Check) :=
  ⟨{ source := art81p1
     supporting := [⟨art81p2, .relatedProvision, "释放、丢弃共用第二款的措施和金额。"⟩,
                    ⟨art60p3, .relatedProvision, "三行为对应同版禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "引进没收，释放或丢弃责令限期捕回、找回。两款均须罚款，以上以下含本数。"
     scopeNote := "只核对本条通常法定幅度及措施，不认定具体执法机关和个案减免。"
     externalFacts := ["同一行为的第60条事实，拟罚金额以分计。"] }, check⟩

/-- 第1款的没收不取决于拟罚金额是否合档。 -/
theorem introduction (w : Actor) (x d p : FactStatus) (n : Nat) :
    let r := sanction.expected w .introduce x d p n
    r.confiscation = ban.expected w .introduce x d p ∧ r.recovery = .negated ∧
    (r.fineFits = .established ↔
      x = .established ∧ d = .established ∧ p = .negated ∧ 5000000 ≤ n ∧ n ≤ 25000000) := by
  simp [sanction, check] <;> split <;> simp_all [ban_iff]

/-- 两款分别列举的行为即使同额也不会触发相同的处置措施。 -/
theorem recovery_cases (w : Actor) (a : Act) (x d p : FactStatus) (n : Nat)
    (ha : a = .release ∨ a = .discard) :
    let r := sanction.expected w a x d p n
    r.confiscation = .negated ∧ r.recovery = ban.expected w a x d p ∧
    (r.fineFits = .established ↔
      x = .established ∧ d = .established ∧ p = .negated ∧ 1000000 ≤ n ∧ n ≤ 5000000) := by
  rcases ha with rfl | rfl <;>
    simp [sanction, check] <;> split <;> simp_all [ban_iff]

/-- 三项分别违法时，三者能共同接受的罚款恰为五万元。 -/
theorem shared_fine_iff (w : Actor) (n : Nat) :
    let fits := fun a => (sanction.expected w a .established .established .negated n).fineFits
    (fits .introduce = .established ∧ fits .release = .established ∧
     fits .discard = .established) ↔ n = 5000000 := by
  dsimp only
  rw [(introduction w _ _ _ n).2.2, (recovery_cases w .release _ _ _ n (.inl rfl)).2.2,
    (recovery_cases w .discard _ _ _ n (.inr rfl)).2.2]
  simp only [true_and]
  omega

/-- 批准待核时，合档金额仍待核，越界金额可以直接排除。 -/
theorem approval_pending (w : Actor) (a : Act) (n : Nat) :
    (sanction.expected w a .established .established .undetermined n).fineFits =
      if (if a = .introduce then 5000000 ≤ n ∧ n ≤ 25000000
          else 1000000 ≤ n ∧ n ≤ 5000000) then FactStatus.undetermined else .negated := by
  cases w <;> cases a <;>
    simp [sanction, check, ban, violation, actors, acts, FactStatus.and, FactStatus.not]

example :
    let test := fun a n => sanction.expected .individual a .established .established .negated n
    test .introduce 5000000 = ⟨.established, .negated, .established⟩ ∧
    test .release 5000000 = ⟨.negated, .established, .established⟩ ∧
    (test .introduce 4999999).fineFits = .negated ∧
    (test .discard 5000001).fineFits = .negated ∧
    (test .introduce 25000000).fineFits = .established ∧
    (test .introduce 25000001).fineFits = .negated ∧
    (test .release 1000000).fineFits = .established ∧
    (test .release 999999).fineFits = .negated ∧
    (test .discard 0).fineFits = .negated := by decide

example :
    let test := fun p => sanction.expected .organization .discard .established .established p 1000000
    test .established = ⟨.negated, .negated, .negated⟩ ∧
    test .undetermined = ⟨.negated, .undetermined, .undetermined⟩ := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第60、81条） -/

/-- 第60条第1款前段：国家防范应对外来物种入侵与保护生物多样性义务。 -/
@[legal_model, legal_non_action] inductive Art60p1StateDuty where
  | preventInvasiveSpecies
  deriving DecidableEq, Repr

@[legal_model] def art60p1StateScope : LegalModel (List Art60p1StateDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_018", "2024-04-26"⟩ (.ordinary 60) "1"
    "国家加强对外来物种入侵的防范和应对，保护生物多样性。").literalModel
    "国家加强对外来物种入侵的防范和应对，保护生物多样性。"
    "对应第60条第1款第1句。"
    [.preventInvasiveSpecies]

@[legal_model] def art60p1StateMapping : LegalModel.EnumerationMapping art60p1StateScope :=
  art60p1StateScope.mapSingle "国家加强对外来物种入侵的防范和应对，保护生物多样性。"

@[norm_projection] def art60p1StateProjection :
    LegalModel.EnumerationProjection art60p1StateScope :=
  art60p1StateMapping.statement .duty "国家"
    (decode := art60p1StateMapping.decodeExact
      "加强对外来物种入侵的防范和应对，保护生物多样性"
      "国家加强对外来物种入侵的防范和应对，保护生物多样性。")

/-- 第60条第1款后段：国务院农业农村主管部门会同有关部门制定名录与管理办法。 -/
@[legal_model, legal_non_action] inductive Art60p1CatalogDuty where
  | formulateCatalogAndRules
  deriving DecidableEq, Repr

@[legal_model] def art60p1CatalogScope : LegalModel (List Art60p1CatalogDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_018", "2024-04-26"⟩ (.ordinary 60) "1"
    "国务院农业农村主管部门会同国务院其他有关部门制定外来入侵物种名录和管理办法。").literalModel
    "国务院农业农村主管部门会同国务院其他有关部门制定外来入侵物种名录和管理办法。"
    "对应第60条第1款第2句。"
    [.formulateCatalogAndRules]

@[legal_model] def art60p1CatalogMapping : LegalModel.EnumerationMapping art60p1CatalogScope :=
  art60p1CatalogScope.mapSingle
    "国务院农业农村主管部门会同国务院其他有关部门制定外来入侵物种名录和管理办法。"

@[norm_projection] def art60p1CatalogProjection :
    LegalModel.EnumerationProjection art60p1CatalogScope :=
  art60p1CatalogMapping.statement .duty "国务院农业农村主管部门会同国务院其他有关部门"
    (decode := art60p1CatalogMapping.decodeExact
      "制定外来入侵物种名录和管理办法"
      "国务院农业农村主管部门会同国务院其他有关部门制定外来入侵物种名录和管理办法。")

/-- 第60条第2款：国务院有关部门加强外来入侵物种调查监测评估清除及生态修复。 -/
@[legal_model, legal_non_action] inductive Art60p2MonitoringDuty where
  | monitorAndRestore
  deriving DecidableEq, Repr

@[legal_model] def art60p2Scope : LegalModel (List Art60p2MonitoringDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_018", "2024-04-26"⟩ (.ordinary 60) "2"
    "国务院有关部门根据职责分工，加强对外来入侵物种的调查、监测、预警、控制、评估、清除以及生态修复等工作。").literalModel
    "国务院有关部门依职责分工加强外来入侵物种调查监测评估清除与生态修复。"
    "对应第60条第2款。"
    [.monitorAndRestore]

@[legal_model] def art60p2Mapping : LegalModel.EnumerationMapping art60p2Scope :=
  art60p2Scope.mapSingle
    "国务院有关部门根据职责分工，加强对外来入侵物种的调查、监测、预警、控制、评估、清除以及生态修复等工作。"

@[norm_projection] def art60p2Projection :
    LegalModel.EnumerationProjection art60p2Scope :=
  art60p2Mapping.statement .duty "国务院有关部门"
    (decode := art60p2Mapping.decodeExact
      "根据职责分工，加强对外来入侵物种的调查、监测、预警、控制、评估、清除以及生态修复等工作"
      "国务院有关部门根据职责分工，加强对外来入侵物种的调查、监测、预警、控制、评估、清除以及生态修复等工作。")

/-- 第60条第3款：未经批准不得擅自引进、释放或者丢弃外来物种禁令投影。 -/
@[legal_model, legal_non_action] inductive Art60p3BanClause where
  | banUnapprovedAlienSpecies
  deriving DecidableEq, Repr

@[legal_model] def art60p3Scope : LegalModel (List Art60p3BanClause) :=
  art60p3.literalModel
    "任何单位和个人未经批准不得擅自引进、释放或者丢弃外来物种。"
    "对应第60条第3款禁令全文。"
    [.banUnapprovedAlienSpecies]

@[legal_model] def art60p3Mapping : LegalModel.EnumerationMapping art60p3Scope :=
  art60p3Scope.mapSingle "任何单位和个人未经批准，不得擅自引进、释放或者丢弃外来物种。"

@[norm_projection] def art60p3Projection :
    LegalModel.EnumerationProjection art60p3Scope :=
  art60p3Mapping.statement .prohibition "任何单位和个人"
    (decode := art60p3Mapping.decodeExact
      "未经批准，不得擅自引进、释放或者丢弃外来物种"
      "任何单位和个人未经批准，不得擅自引进、释放或者丢弃外来物种。")
    (prerequisites := ["未经批准"])

/-- 第81条第1款：擅自引进外来物种的没收与罚款（上游抽取省略「根据职责分工」，该职责限定另作无投影字符映射，第81条诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art81p1PenaltyClause where
  | triggerAndAuthority
  | confiscateAndFineIntroduction
  deriving DecidableEq, Repr

@[legal_model] def art81p1Scope : LegalModel (List Art81p1PenaltyClause) :=
  art81p1.literalModel
    "擅自引进外来物种的没收与五万元以上二十五万元以下罚款（不含上游抽取省略的职责分工限定）。"
    "仅核对第81条第1款上游抽取已提取的违法情形、处罚机关层级与没收罚款部分；「根据职责分工」单独映射且不附投影。"
    [.triggerAndAuthority, .confiscateAndFineIntroduction]

@[legal_model] def art81p1Mapping : LegalModel.EnumerationMapping art81p1Scope :=
  art81p1Scope.mapAtoms
    [("违反本法规定，未经批准，擅自引进外来物种的，由县级以上人民政府有关部门", .triggerAndAuthority),
     ("没收引进的外来物种，并处五万元以上二十五万元以下的罚款。", .confiscateAndFineIntroduction)]

theorem art81p1Mapping_decode_pinned :
    art81p1Mapping.decode "违反本法规定，未经批准，擅自引进外来物种的，由县级以上人民政府有关部门" = some [.triggerAndAuthority] ∧
    art81p1Mapping.decode "没收引进的外来物种，并处五万元以上二十五万元以下的罚款。" = some [.confiscateAndFineIntroduction] := by
  simp [art81p1Mapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms,
    LegalModel.EnumerationMapping.decode]

@[norm_projection] def art81p1Projection :
    LegalModel.EnumerationProjection art81p1Scope :=
  art81p1Mapping.statement .penalty "县级以上人民政府有关部门"
    (decode := fun text => do
      guard (text == "没收引进的外来物种，并处罚款")
      let a ← art81p1Mapping.decode "违反本法规定，未经批准，擅自引进外来物种的，由县级以上人民政府有关部门"
      let b ← art81p1Mapping.decode "没收引进的外来物种，并处五万元以上二十五万元以下的罚款。"
      return a ++ b)
    (prerequisites := ["违反本法规定，未经批准，擅自引进外来物种"])
    (quantityConstraint := some "五万元以上二十五万元以下的罚款")

/-- 第81条第1款职责分工限定字符映射（上游抽取省略「根据职责分工」，不附投影以防止支撑整条完整结论）。 -/
@[legal_model, legal_non_action] inductive Art81p1DutyDivisionGapClause where
  | dutyDivisionQualification
  deriving DecidableEq, Repr

@[legal_model] def art81p1DutyDivisionGapScope : LegalModel (List Art81p1DutyDivisionGapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_018", "2024-04-26"⟩ (.ordinary 81) "1"
    "根据职责分工").literalModel
    "县级以上人民政府有关部门查处擅自引进外来物种须根据职责分工。"
    "仅补齐第81条第1款上游抽取省略的职责分工限定原文字符映射，待复核且不计完整核验。"
    [.dutyDivisionQualification]

@[legal_model] def art81p1DutyDivisionGapMapping :
    LegalModel.EnumerationMapping art81p1DutyDivisionGapScope :=
  art81p1DutyDivisionGapScope.mapSingle "根据职责分工"

/-- 第81条第2款：擅自释放或丢弃外来物种的限期捕回找回与罚款（上游抽取省略「根据职责分工」，该职责限定另作无投影字符映射，第81条诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art81p2PenaltyClause where
  | triggerAndAuthority
  | orderRecoveryAndFine
  deriving DecidableEq, Repr

@[legal_model] def art81p2Scope : LegalModel (List Art81p2PenaltyClause) :=
  art81p2.literalModel
    "擅自释放或者丢弃外来物种的责令限期捕回找回与一万元以上五万元以下罚款（不含上游抽取省略的职责分工限定）。"
    "仅核对第81条第2款上游抽取已提取的违法情形、处罚机关层级与责令捕回找回及罚款部分；「根据职责分工」单独映射且不附投影。"
    [.triggerAndAuthority, .orderRecoveryAndFine]

@[legal_model] def art81p2Mapping : LegalModel.EnumerationMapping art81p2Scope :=
  art81p2Scope.mapAtoms
    [("违反本法规定，未经批准，擅自释放或者丢弃外来物种的，由县级以上人民政府有关部门", .triggerAndAuthority),
     ("责令限期捕回、找回释放或者丢弃的外来物种，处一万元以上五万元以下的罚款。", .orderRecoveryAndFine)]

theorem art81p2Mapping_decode_pinned :
    art81p2Mapping.decode "违反本法规定，未经批准，擅自释放或者丢弃外来物种的，由县级以上人民政府有关部门" = some [.triggerAndAuthority] ∧
    art81p2Mapping.decode "责令限期捕回、找回释放或者丢弃的外来物种，处一万元以上五万元以下的罚款。" = some [.orderRecoveryAndFine] := by
  simp [art81p2Mapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms,
    LegalModel.EnumerationMapping.decode]

@[norm_projection] def art81p2Projection :
    LegalModel.EnumerationProjection art81p2Scope :=
  art81p2Mapping.statement .penalty "县级以上人民政府有关部门"
    (decode := fun text => do
      guard (text == "责令限期捕回、找回释放或者丢弃的外来物种，并处罚款")
      let a ← art81p2Mapping.decode "违反本法规定，未经批准，擅自释放或者丢弃外来物种的，由县级以上人民政府有关部门"
      let b ← art81p2Mapping.decode "责令限期捕回、找回释放或者丢弃的外来物种，处一万元以上五万元以下的罚款。"
      return a ++ b)
    (prerequisites := ["违反本法规定，未经批准，擅自释放或者丢弃外来物种"])
    (quantityConstraint := some "一万元以上五万元以下的罚款")

/-- 第81条第2款职责分工限定字符映射（上游抽取省略「根据职责分工」，不附投影以防止支撑整条完整结论）。 -/
@[legal_model, legal_non_action] inductive Art81p2DutyDivisionGapClause where
  | dutyDivisionQualification
  deriving DecidableEq, Repr

@[legal_model] def art81p2DutyDivisionGapScope : LegalModel (List Art81p2DutyDivisionGapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_018", "2024-04-26"⟩ (.ordinary 81) "2"
    "根据职责分工").literalModel
    "县级以上人民政府有关部门查处擅自释放或丢弃外来物种须根据职责分工。"
    "仅补齐第81条第2款上游抽取省略的职责分工限定原文字符映射，待复核且不计完整核验。"
    [.dutyDivisionQualification]

@[legal_model] def art81p2DutyDivisionGapMapping :
    LegalModel.EnumerationMapping art81p2DutyDivisionGapScope :=
  art81p2DutyDivisionGapScope.mapSingle "根据职责分工"

end CnLaw.Semantics.Biosecurity
