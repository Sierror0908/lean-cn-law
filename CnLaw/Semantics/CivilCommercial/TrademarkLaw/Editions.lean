import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国商标法》版本身份、主管机关、收费与施行过渡

法源：《中华人民共和国商标法》（2019 年 4 月 23 日第四次修正，2019 年 11 月 1 日起施行，
全国法律编号 `cn_03_002`，固定正文摘要对齐 `lexifina/china-law@8cfb75cf/法律/商标法`）。
2026 年修订本（主席令第 77 号，2027 年 1 月 1 日起施行）不在本专题当前生效版别内，另行核验。

## 本模块覆盖条款与边界
- 唯一集中版别家族 `family`（`@[legal_edition_family]`），供 `TrademarkLaw` 全部专题模块统一引用；
- 第 1 条：立法目的与质量、信誉、利益保障边界；
- 第 2 条：商标局与商标评审委员会的法定职责分工（忠实保留 2019 年法条原文机构表述，
  并在解释范围中注明 2018 年国务院机构改革后由国家知识产权局及市场监管部门承接职能的现实衔接）；
- 第 72 条：申请商标注册及办理其他商标事宜的缴费义务（具体收费标准另定）；
- 第 73 条：1983 年 3 月 1 日原法施行日、1963 年《商标管理条例》废止及施行前已注册商标继续有效，
  区分原法 1983 年施行日与 2019 年第四次修正决定的 2019-11-01 施行起点（避免将 2019 年新增条款溯及 1983 年）。
-/

namespace CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions

open CnLaw CnLaw.Organization CnLaw.Edition

/-- 《中华人民共和国商标法》本专题登记的生效版别标识。 -/
inductive Revision where
  | v2019
  deriving DecidableEq, Repr

/-- 2019 年第四次修正版固定正文与施行起点（2019-11-01）。个案跨期过渡规则另核。 -/
@[legal_auxiliary "全国目录固定正文与2019年第四次修正版施行起点，不替代个案适用判断"]
def v2019Edition : Edition.Version :=
  ⟨"cn_03_002", "lexifina/china-law@8cfb75cf/法律/商标法",
   "5a5cd7c905482bfe8412875d892f4d838be83ae67b0ae691a5af87d5a667d05d", 20191101, none⟩

/-- 《中华人民共和国商标法》（`cn_03_002`）全仓唯一集中版别家族。
版别键 `2019-11-01` 与既有商标专题模块（转让许可、撤销无效等）保持一致。 -/
@[legal_edition_family] def family : Edition.Family Revision :=
  let r : Edition.Reference := ⟨v2019Edition.instrument, "2019-11-01"⟩
  ⟨r.instrument,
   [(.v2019, ⟨r, "中华人民共和国商标法"⟩)],
   by decide, by decide, by decide, by decide,
   [(.v2019, ⟨r, v2019Edition⟩)]⟩

/-! ## 第 1 条：立法目的与保护对象 -/

/-- 第 1 条所涉行为或争议是否落入本法调整目标（商标管理、专用权保护、商品服务质量与信誉及消费与经营利益）。 -/
@[legal_model] structure LegislativeScopeFacts where
  involvesTrademarkGovernanceOrRight : FactStatus
  implicatesQualityOrReputation : FactStatus
  deriving DecidableEq, Repr

/-- 第 1 条：检验事项是否落入商标法保护专用权与维护质量信誉的核心调整目标。 -/
@[legal_model] def withinLegislativePurpose :
    LegalModel (LegislativeScopeFacts → FactStatus) :=
  ⟨{ source := family.source .v2019 1 "1"
       "为了加强商标管理，保护商标专用权，促使生产、经营者保证商品和服务质量，维护商标信誉，以保障消费者和生产、经营者的利益，促进社会主义市场经济的发展，特制定本法。"
     methods := [.literal, .purposive]
     conclusion := "涉及商标管理或商标专用权保护，且关涉商品服务质量、商标信誉及消费者与生产经营者利益的事项，落入本法立法目的范围。"
     scopeNote := "第1条系立法目的条款，提供目的解释基准，本身不创设独立请求权或行政处罚依据。"
     externalFacts := ["待审查事项是否涉及商标管理或专用权保护，以及是否关涉商品服务质量与商标信誉。"] },
   fun f => f.involvesTrademarkGovernanceOrRight.and f.implicatesQualityOrReputation⟩

theorem art1_purpose_iff (f : LegislativeScopeFacts) :
    (withinLegislativePurpose.expected f = .established ↔
      f.involvesTrademarkGovernanceOrRight = .established ∧
      f.implicatesQualityOrReputation = .established) ∧
    (withinLegislativePurpose.expected f = .negated ↔
      f.involvesTrademarkGovernanceOrRight = .negated ∨
      f.implicatesQualityOrReputation = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

theorem art1_purpose_outside_without_trademark (q : FactStatus) :
    withinLegislativePurpose.expected ⟨.negated, q⟩ = .negated := rfl

/-! ## 第 2 条：全国商标注册管理与商标争议主管职责分工 -/

/-- 第 2 条规定的两类法定职权事项：全国商标注册和管理工作 vs. 商标争议事宜。 -/
@[legal_model, legal_non_action] inductive StatutoryCompetenceMatter where
  | nationalRegistrationAndManagement
  | trademarkDisputes
  deriving DecidableEq, Repr

@[legal_model] def competenceMatters : LegalModel (List StatutoryCompetenceMatter) :=
  ⟨{ source := family.source .v2019 2 "1"
       "国务院工商行政管理部门商标局主管全国商标注册和管理的工作。"
     supporting := [
       ⟨family.source .v2019 2 "2"
         "国务院工商行政管理部门设立商标评审委员会，负责处理商标争议事宜。",
        .relatedProvision, "第2条第2款规定商标评审委员会处理商标争议事宜。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第2条将全国商标行政职能划分为全国商标注册管理工作（第1款）与商标争议处理事宜（第2款）。"
     scopeNote := "忠实保留2019年修正文本中的法定机构名称；2018年国务院机构改革方案已将原工商总局商标职能并入国家市场监督管理总局管理的国家知识产权局，实际履职机关须结合机构改革方案另核。"
     externalFacts := ["案件所属事项类别（注册管理或争议评审）及实际履职机构承接情况。"] },
   [.nationalRegistrationAndManagement, .trademarkDisputes]⟩

@[legal_model] def competenceMattersMapping :
    LegalModel.EnumerationMapping competenceMatters :=
  { entries := [
      ("主管全国商标注册和管理的工作", [.nationalRegistrationAndManagement]),
      ("负责处理商标争议事宜", [.trademarkDisputes])] }

/-- 第 2 条法定分工判定结果：分别指示由商标局主管、由商标评审委员会负责。 -/
@[legal_model] structure CompetenceAssignment where
  trademarkOfficeCompetent : FactStatus
  reviewBoardCompetent : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条第 1、2 款：按事项归属判定商标局与商标评审委员会的法定管辖分工。 -/
@[legal_model] def assignCompetence :
    LegalModel (StatutoryCompetenceMatter → CompetenceAssignment) :=
  ⟨{ source := family.source .v2019 2 "1"
       "国务院工商行政管理部门商标局主管全国商标注册和管理的工作。"
     supporting := [
       ⟨family.source .v2019 2 "2"
         "国务院工商行政管理部门设立商标评审委员会，负责处理商标争议事宜。",
        .relatedProvision, "第2条第2款界定商标评审委员会的争议处理职能。"⟩]
     methods := [.literal, .systematic]
     conclusion := "全国商标注册和管理工作归商标局主管，商标争议事宜归商标评审委员会负责，二者法定分工相互分离。"
     scopeNote := "仅刻画2019年商标法原文的二元分工；地方行政执法权另见第51至53条、第60至62条，机构改革后的部门更名见外部机构改革文件。"
     externalFacts := ["具体程序是初审注册管理程序还是复审、无效宣告等商标争议程序。"] },
   fun
     | .nationalRegistrationAndManagement => ⟨.established, .negated⟩
     | .trademarkDisputes => ⟨.negated, .established⟩⟩

theorem art2_competence_disjoint (m : StatutoryCompetenceMatter) :
    (assignCompetence.expected m).trademarkOfficeCompetent = .established →
      (assignCompetence.expected m).reviewBoardCompetent = .negated := by
  cases m <;> decide

theorem art2_dispute_goes_to_review_board :
    assignCompetence.expected .trademarkDisputes = ⟨.negated, .established⟩ := rfl

/-! ## 第 72 条：办理商标事宜的缴费义务 -/

/-- 第 72 条：申请商标注册或办理其他商标事宜的缴费义务判定。 -/
@[legal_model] def feeObligation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 72 "1"
       "申请商标注册和办理其他商标事宜的，应当缴纳费用，具体收费标准另定。"
     methods := [.literal]
     conclusion := "凡申请商标注册或者办理其他商标事宜的，均负有法定缴费义务；具体收费标准由另行制定的收费规范确定。"
     scopeNote := "仅判定缴费义务是否触发，不计算具体收费金额或减免标准。"
     externalFacts := ["当事人是否正在申请商标注册，或者正在办理其他商标事宜。"] },
   fun applyingRegistration handlingOtherMatter =>
     applyingRegistration.or handlingOtherMatter⟩

theorem art72_fee_iff (a b : FactStatus) :
    (feeObligation.expected a b = .established ↔ a = .established ∨ b = .established) ∧
    (feeObligation.expected a b = .negated ↔ a = .negated ∧ b = .negated) :=
  ⟨FactStatus.or_eq_established_iff a b, FactStatus.or_eq_negated_iff a b⟩

theorem art72_neither_no_fee :
    feeObligation.expected .negated .negated = .negated := rfl

/-! ## 第 73 条：1983 年原法施行、旧条例废止与 2019 年修正本施行起点区分 -/

/-- 1983 年《商标法》原法施行日（`1983-03-01`）。 -/
@[legal_auxiliary "1983年商标法原法法定施行日整数日期，用于与2019年修正本施行起点对照"]
def originalEnactmentDay : Edition.Day := 19830301

/-- 2019 年第四次修正决定规定的修正本施行日（`2019-11-01`）。 -/
@[legal_auxiliary "2019年第四次修正本施行起点，与v2019Edition.firstDay保持一致"]
def amendment2019EffectiveDay : Edition.Day := v2019Edition.firstDay

/-- 第 73 条第 1、2 款及 2019 年修正决定衔接状态：
- `originalActInForce`: 原法（1983-03-01 起）已施行且 1963 年《商标管理条例》已废止；
- `amendment2019InForce`: 2019 年第四次修正版文本（含第 4 条恶意申请驳回、第 68 条第 4 款等）已施行；
- `pre1983MarkContinues`: 1983 年 3 月 1 日前已注册商标依据第 73 条第 2 款继续有效。 -/
@[legal_model] structure CommencementStatus where
  originalActInForce : FactStatus
  regulation1963Repealed : FactStatus
  amendment2019InForce : FactStatus
  pre1983MarkContinues : FactStatus
  deriving DecidableEq, Repr

/-- 第 73 条：区分原法 1983 年 3 月 1 日施行日与 2019 年 11 月 1 日修正版施行起点，
避免将 2019 年修正新增规则错误溯及至 1983 年，同时刻画原法施行前已注册商标的延续效力。 -/
@[legal_model] def commencementAndTransition :
    LegalModel (Edition.Day → FactStatus → CommencementStatus) :=
  ⟨{ source := family.source .v2019 73 "1"
       "本法自1983年3月1日起施行。1963年4月10日国务院公布的《商标管理条例》同时废止；其他有关商标管理的规定，凡与本法抵触的，同时失效。"
     supporting := [
       ⟨family.source .v2019 73 "2"
         "本法施行前已经注册的商标继续有效。",
        .relatedProvision, "第73条第2款规定1983年原法施行前已注册商标继续有效。"⟩]
     methods := [.literal, .historical, .systematic]
     conclusion := "1983年3月1日起原《商标法》施行并废止1963年《商标管理条例》，施行前已注册商标继续有效；但2019年第四次修正文本须自2019年11月1日起施行，第73条保留的历史施行日不使2019年新增条款溯及1983年。"
     scopeNote := "仅判定时间效力窗口与原法延续条款，不替代历次修正（1993/2001/2013/2019）及2026年修订本的个案溯及力或过渡裁判。"
     assumptions := ["日期采用 YYYYMMDD 整数表示，与 Edition.Version.firstDay 一致。"]
     externalFacts := ["待查询行为或案件发生日期、涉案商标是否系1983年3月1日前已核准注册的商标。"] },
   fun queryDay registeredBefore1983 =>
     let orig := FactStatus.ofBool (decide (originalEnactmentDay ≤ queryDay))
     let amend := FactStatus.ofBool (decide (v2019Edition.stateAt queryDay == .inForce))
     ⟨orig, orig, amend, orig.and registeredBefore1983⟩⟩

/-- 关键反例/纠偏定理：2018 年 12 月 31 日时原法已施行且 1963 年条例已废止，
但 2019 年第四次修正版（如第 4 条恶意申请条款）尚未生效，故第 73 条不会令新条款溯及 1983 年。 -/
theorem art73_amendment2019_not_retroactive_to_2018 :
    let st := commencementAndTransition.expected 20181231 .established
    st.originalActInForce = .established ∧
    st.regulation1963Repealed = .established ∧
    st.amendment2019InForce = .negated := by
  decide

theorem art73_amendment2019_active_on_effective_day (day : Edition.Day)
    (h : 20191101 ≤ day) :
    (commencementAndTransition.expected day .negated).amendment2019InForce = .established := by
  have hv : v2019Edition.stateAt day = .inForce := by
    unfold Edition.Version.stateAt v2019Edition
    have hlt : ¬ day < 20191101 := Nat.not_lt.mpr h
    simp [hlt]
  simp [commencementAndTransition, hv, FactStatus.ofBool]

theorem art73_pre1983_mark_preserved (day : Edition.Day) (h : 19830301 ≤ day) :
    (commencementAndTransition.expected day .established).pre1983MarkContinues = .established := by
  simp [commencementAndTransition, originalEnactmentDay, h, FactStatus.ofBool, FactStatus.and]

example : (commencementAndTransition.expected 19830228 .established).originalActInForce = .negated := rfl

@[legal_auxiliary "三值合取右吸收纯逻辑引理，仅作证明辅助"]
theorem fact_and_negated (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl

@[legal_auxiliary "三值合取左吸收纯逻辑引理，仅作证明辅助"]
theorem fact_negated_and (a : FactStatus) : FactStatus.and .negated a = .negated := rfl

@[legal_auxiliary "三值析取右吸收纯逻辑引理，仅作证明辅助"]
theorem fact_or_established (a : FactStatus) : a.or .established = .established := by cases a <;> rfl

@[legal_auxiliary "三值析取左吸收纯逻辑引理，仅作证明辅助"]
theorem fact_established_or (a : FactStatus) : FactStatus.or .established a = .established := rfl

@[legal_auxiliary "三值析取右单位元纯逻辑引理，仅作证明辅助"]
theorem fact_or_negated (a : FactStatus) : a.or .negated = a := by cases a <;> rfl

@[legal_auxiliary "三值析取左单位元纯逻辑引理，仅作证明辅助"]
theorem fact_negated_or (a : FactStatus) : FactStatus.or .negated a = a := by cases a <;> rfl

end CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
