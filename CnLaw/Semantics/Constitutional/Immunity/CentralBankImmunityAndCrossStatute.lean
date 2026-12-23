import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitutional.ForeignRelations.ForeignRelationsGeneralAndOrgans
import CnLaw.Semantics.Constitutional.ForeignRelations.ForeignRelationsTasksRegimesGuarantees
import CnLaw.Semantics.Constitutional.TreatyProcedure.TreatyProcedureFull
import CnLaw.Semantics.Constitutional.AntiForeignSanctions.AntiForeignSanctionsComplement

/-!
# 《中华人民共和国外国中央银行财产司法强制措施豁免法》第4条施行边界与涉外宪法相关法四法跨法对照

本模块完成两项核心任务：
1. **补齐 `cn_02_038` 最后 1 条未覆盖条款（第4条）**：《中华人民共和国外国中央银行财产司法强制措施豁免法》
   （2005年10月25日第十届全国人民代表大会常务委员会第十八次会议通过、同日公布并自公布之日起施行）第1至3条
   已由 `CnLaw.Semantics.StateProperty` 覆盖；本模块通过 `CnLaw.Kernel.TimePeriod.Ymd` 精确刻画第4条公布兼施行
   时间边界（`2005-10-25`，零施行缓冲期）、非法公历日期失败关闭（`.undetermined`），以及司法强制措施
   （财产保全或执行）落入本法生效时间窗口的三态判定，使 `cn_02_038` 达到 4/4 条 100% 全覆盖。
2. **四部涉外宪法相关法跨法结构对照**（衔接本目录前四个模块）：
   - 对照《对外关系法》第10条第1款与《缔结条约程序法》第3条第2、3款在条约和重要协定批准废除主体与二步制上的文本张力；
   - 验证四部法律（1990-12-28、2005-10-25、2021-06-10、2023-07-01）精确公历施行时间顺序及历史窗口效力矩阵；
   - 联动《外国中央银行财产司法强制措施豁免法》第4条与《对外关系法》第36条第2款，证明在存在国内单行豁免法
     但无双边条约时的跨法解释分歧。
-/

namespace CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.CentralBankImmunityAndCrossStatute

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod
open CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.ForeignRelationsGeneralAndOrgans
open CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.ForeignRelationsTasksRegimesGuarantees
open CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.TreatyProcedureFull
open CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.AntiForeignSanctionsComplement

/-! ## `cn_02_038` 第4条：施行日期精确公历边界与司法强制措施时态适用 -/

/-- `cn_02_038` 第4条规定的公布兼施行日期（2005年10月25日，中华人民共和国主席令第四十一号）。 -/
@[legal_model] def centralBankImmunityEffectiveYmd : Ymd :=
  ⟨2005, 10, 25⟩

/-- 第4条生效时间判定（`CnLaw.Kernel.TimePeriod.Ymd` 精确公历，非法公历日期失败关闭返回 `.undetermined`）。 -/
@[legal_model] def cn02038Art4InForceOn (queryDate : Ymd) : FactStatus :=
  if !queryDate.valid then .undetermined
  else FactStatus.ofBool (centralBankImmunityEffectiveYmd.le queryDate)

/-- 针对特定财产保全或执行措施审查其是否落入 `cn_02_038` 第4条生效时间窗口的输入。 -/
@[legal_model] structure Art4TemporalCase where
  measureDate : Ymd
  isJudicialCompulsoryMeasure : FactStatus
  isForeignCentralBankProperty : FactStatus
  deriving DecidableEq, Repr

/-- 第4条时态适用判定：司法强制措施（财产保全或执行）针对外国中央银行财产且发生日期不早于 `2005-10-25` 时，
落入本法生效后的时态适用区间；非法日期或未核定事由保持 `.undetermined`，早于 `2005-10-25` 返回 `.negated`。 -/
@[legal_model] def cn02038Art4TemporallyApplicable (c : Art4TemporalCase) : FactStatus :=
  FactStatus.all
    [cn02038Art4InForceOn c.measureDate, c.isJudicialCompulsoryMeasure, c.isForeignCentralBankProperty]

@[legal_model] def cn02038Art4InForceModel : LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_038", "2005-10-25", .ordinary 4, "1"⟩,
     "本法自公布之日起施行。"⟩
    "《外国中央银行财产司法强制措施豁免法》于2005年10月25日通过并同日公布，自公布之日起即行施行（零施行缓冲期）；非法公历日期保持未决。"
    "仅判定本法施行时间起点与时态适用窗口；具体书面放弃、指定用于保全执行与对等原则仍由既有 CnLaw.Semantics.StateProperty 判定。"
    cn02038Art4InForceOn
    (assumptions := ["公布日期核对为2005年10月25日（中华人民共和国主席令第四十一号）。"])
    (externalFacts := ["待审查财产保全或执行措施作出的实际公历日期。"])

@[legal_model] def cn02038Art4TemporalModel : LegalModel (Art4TemporalCase → FactStatus) :=
  cn02038Art4InForceModel.withExpected cn02038Art4TemporallyApplicable
    "本法自2005年10月25日起对外国中央银行财产司法强制措施发生时态效力；施行日前一日不产生本法施行后效力，未核定性质或非法日期保持未决。"
    "不推定对2005年10月25日前已终结司法强制措施的溯及力。"

theorem cn02038_art4_in_force_full_characterization (d : Ymd) :
    (cn02038Art4InForceOn d = .established ↔
      d.valid = true ∧ centralBankImmunityEffectiveYmd.le d = true) ∧
    (cn02038Art4InForceOn d = .negated ↔
      d.valid = true ∧ centralBankImmunityEffectiveYmd.le d = false) ∧
    (cn02038Art4InForceOn d = .undetermined ↔ d.valid = false) := by
  unfold cn02038Art4InForceOn
  cases d.valid <;> cases centralBankImmunityEffectiveYmd.le d <;> decide

theorem cn02038_art4_effective_boundary :
    cn02038Art4InForceOn ⟨2005, 10, 24⟩ = .negated ∧
    cn02038Art4InForceOn ⟨2005, 10, 25⟩ = .established ∧
    cn02038Art4InForceOn ⟨2005, 2, 29⟩ = .undetermined := by
  decide

theorem cn02038_art4_temporal_applicable_iff (c : Art4TemporalCase) :
    (cn02038Art4TemporallyApplicable c = .established ↔
      c.measureDate.valid = true ∧
      centralBankImmunityEffectiveYmd.le c.measureDate = true ∧
      c.isJudicialCompulsoryMeasure = .established ∧
      c.isForeignCentralBankProperty = .established) ∧
    (cn02038Art4TemporallyApplicable c = .negated ↔
      (c.measureDate.valid = true ∧ centralBankImmunityEffectiveYmd.le c.measureDate = false) ∨
      c.isJudicialCompulsoryMeasure = .negated ∨
      c.isForeignCentralBankProperty = .negated) := by
  unfold cn02038Art4TemporallyApplicable cn02038Art4InForceOn
  cases hv : c.measureDate.valid
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and, false_or]
    cases c.isJudicialCompulsoryMeasure <;> cases c.isForeignCentralBankProperty <;> decide
  · cases hle : centralBankImmunityEffectiveYmd.le c.measureDate <;>
      cases c.isJudicialCompulsoryMeasure <;>
      cases c.isForeignCentralBankProperty <;> decide

/-- 三态与否定边界全称刻画：非法日期（如 2005-02-29）或生效日后事实未核定时保持 `.undetermined`；
合法且早于 2005-10-25 的日期对任意措施与财产状态均返回 `.negated`。 -/
theorem cn02038_art4_undetermined_and_pre_effective_boundaries (c : Art4TemporalCase) :
    (c.measureDate.valid = false →
      c.isJudicialCompulsoryMeasure ≠ .negated →
      c.isForeignCentralBankProperty ≠ .negated →
      cn02038Art4TemporallyApplicable c = .undetermined) ∧
    (c.measureDate.valid = true →
      centralBankImmunityEffectiveYmd.le c.measureDate = false →
      cn02038Art4TemporallyApplicable c = .negated) ∧
    (c.measureDate.valid = true →
      centralBankImmunityEffectiveYmd.le c.measureDate = true →
      c.isJudicialCompulsoryMeasure = .established →
      c.isForeignCentralBankProperty = .undetermined →
      cn02038Art4TemporallyApplicable c = .undetermined) := by
  unfold cn02038Art4TemporallyApplicable cn02038Art4InForceOn
  refine ⟨?_, ?_, ?_⟩
  · intro hv hm hp
    rw [hv]
    cases hm' : c.isJudicialCompulsoryMeasure <;> cases hp' : c.isForeignCentralBankProperty <;>
      simp_all [FactStatus.all, FactStatus.and]
  · intro hv hle
    rw [hv, hle]
    cases c.isJudicialCompulsoryMeasure <;> cases c.isForeignCentralBankProperty <;> decide
  · intro hv hle hm hp
    rw [hv, hle, hm, hp]
    decide

/-! ## 四法跨法结构对照与显性张力定理 -/

/-- 对外关系法第45条精确公历施行日（2023年7月1日，通过日2023-06-28，存3日施行缓冲期）。 -/
@[legal_model] def foreignRelationsEffectiveYmd : Ymd :=
  ⟨2023, 7, 1⟩

@[legal_model] def foreignRelationsInForceOnYmd (queryDate : Ymd) : FactStatus :=
  if !queryDate.valid then .undetermined
  else FactStatus.ofBool (foreignRelationsEffectiveYmd.le queryDate)

@[legal_model] def foreignRelationsEffectiveYmdModel : LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_051", "2023-07-01", .ordinary 45, "1"⟩,
     "本法自2023年7月1日起施行。"⟩
    "以公历 Ymd 精确刻画《对外关系法》2023年7月1日施行起点，便于与其余三部公布即施行法律作精确公历序对照。"
    "本绑定仅用于四法跨法时间窗口对照，不重复登记第45条覆盖分片。"
    foreignRelationsInForceOnYmd
    (externalFacts := ["待对照查询的实际公历日期。"])

theorem foreignRelations_in_force_ymd_full_characterization (d : Ymd) :
    (foreignRelationsInForceOnYmd d = .established ↔
      d.valid = true ∧ foreignRelationsEffectiveYmd.le d = true) ∧
    (foreignRelationsInForceOnYmd d = .negated ↔
      d.valid = true ∧ foreignRelationsEffectiveYmd.le d = false) ∧
    (foreignRelationsInForceOnYmd d = .undetermined ↔ d.valid = false) := by
  unfold foreignRelationsInForceOnYmd
  cases d.valid <;> cases foreignRelationsEffectiveYmd.le d <;> decide

/-- 跨法定理一：《对外关系法》第10条第1款 vs.《缔结条约程序法》第3条第2、3款——
《对外关系法》第10条第1款将“批准和废除同外国缔结的条约和重要协定”归于“全国人民代表大会及其常务委员会”，
而《缔结条约程序法》第3条严格区分全国人大常委会“决定批准和废除”（第2款）与国家主席“根据常委会决定，批准和废除”（第3款），
常委会并不直接行使第3款“批准和废除”动作。该表述差异留交法学专家结合宪法第67、81条复核定性。 -/
theorem cross_art10_vs_treaty_art3_ratification_asymmetry (dec lead : FactStatus) :
    art9To15PowerAuthorized ⟨.npcAndNpcsCommittee, .ratifyOrAbrogateImportantTreaty, .established, .established⟩ = .established ∧
    art3RoleAuthorized ⟨.npcStandingCommittee, .decideRatificationOrAbrogation, dec, lead⟩ = .established ∧
    art3RoleAuthorized ⟨.npcStandingCommittee, .ratifyOrAbrogatePursuantToDecision, dec, lead⟩ = .negated ∧
    art3RoleAuthorized ⟨.presidentOfPRC, .ratifyOrAbrogatePursuantToDecision, .negated, lead⟩ = .negated := by
  cases dec <;> cases lead <;> decide

/-- 跨法定理二：四部涉外宪法相关法精确公历施行时间严格递增链
（1990-12-28 < 2005-10-25 < 2021-06-10 < 2023-07-01）及 2005-10-25 当日四法效力窗口矩阵。 -/
theorem cross_four_statutes_chronological_commencement_chain :
    treatyLawEffectiveYmd.toOrdinal < centralBankImmunityEffectiveYmd.toOrdinal ∧
    centralBankImmunityEffectiveYmd.toOrdinal < antiForeignSanctionsEffectiveYmd.toOrdinal ∧
    antiForeignSanctionsEffectiveYmd.toOrdinal < foreignRelationsEffectiveYmd.toOrdinal ∧
    art21InForceOn ⟨2005, 10, 25⟩ = .established ∧
    cn02038Art4InForceOn ⟨2005, 10, 25⟩ = .established ∧
    art16InForceOn ⟨2005, 10, 25⟩ = .negated ∧
    foreignRelationsInForceOnYmd ⟨2005, 10, 25⟩ = .negated := by
  decide

/-- 跨法定理三：在 2023-07-01 之后，对仅具国内单行法依据（`cn_02_038` 已生效适用）
而与所属外国并无适用双边豁免条约的外国中央银行财产，两部法律在时态上同时生效，
且《对外关系法》第36条第2款的严格合取读法与体系析取读法对该情形给出相反结果。 -/
theorem cross_art36_and_cn02038_immunity_basis_window :
    cn02038Art4TemporallyApplicable ⟨⟨2024, 1, 15⟩, .established, .established⟩ = .established ∧
    foreignRelationsInForceOnYmd ⟨2024, 1, 15⟩ = .established ∧
    (art36Evaluate .strictConjunctive ⟨.foreignStateAndProperty, .established, .negated⟩).para2StatePropertyImmunity = .negated ∧
    (art36Evaluate .systematicDisjunctive ⟨.foreignStateAndProperty, .established, .negated⟩).para2StatePropertyImmunity = .established := by
  decide

/-! ## 匿名边界回归 -/

example :
    cn02038Art4TemporallyApplicable ⟨⟨2005, 10, 24⟩, .established, .established⟩ = .negated ∧
    cn02038Art4TemporallyApplicable ⟨⟨2005, 10, 25⟩, .established, .undetermined⟩ = .undetermined ∧
    cn02038Art4TemporallyApplicable ⟨⟨2005, 10, 25⟩, .established, .established⟩ = .established := by
  decide

end CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.CentralBankImmunityAndCrossStatute
