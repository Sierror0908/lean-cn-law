import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国畜牧法：种畜禽生产经营许可、农户豁免与违法分档罚则

法源版本：2022年10月30日第十三届全国人民代表大会常务委员会第三十七次会议修订
（中华人民共和国主席令第一二四号公布），2023年3月1日起施行。
中国人大网官方原文：http://www.npc.gov.cn/npc/c2/c30834/202210/t20221030_320096.html
配套部门规章核对：《种畜禽生产经营许可管理办法》（农业农村部令2025年第1号，2025-07-01 施行）。

## 建模范围与阅读导航
1. **第24条第1款与第28条**：种畜禽及商品代仔畜、雏禽生产经营许可义务与农户两项豁免边界；
2. **第26条第1、2款**：遗传材料与“其他种畜禽”的分级发证机关及 60 个工作日法定审查期限；
3. **第27条第2款与第82条**：许可证六类禁止行为、收缴/没收/吊销许可证分流与 3 万元违法所得双档罚款（含 1 分钱临界跳升证明）；
4. **第31条与第85条**：销售种畜禽六项禁令向第85条的分流边界（仅限第一项至第四项）及 5 万元违法所得双档罚款（含 1 分钱临界跳升证明）。

## 通用计算口径与模型边界
- 每次查询针对单一生产经营者、单一许可申请或单一违法行为；未核定事实以 `FactStatus.undetermined` 保留待定，不自动推定成立或否定。
- 金额统一采用非负整数“分”（`Nat`），区间两端均包含（“以上”“以下”含本数，“不足”不含本数）。
- “少量剩余”“情节严重”等裁量或开放概念不硬编码阈值，作为外部事实输入；具体部门职责分工、违法所得核算口径、从轻减轻免罚、竞合择重及刑事责任留待配套规范与实务认定。
-/

namespace CnLaw.Semantics.AnimalHusbandry.BreedingLicense
open CnLaw CnLaw.Organization

/-! ## 一、第24条第1款与第28条：许可义务与农户两项豁免 -/

@[legal_source] def art24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_037", "2022-10-30", 24, "1"⟩
  quotation := "从事种畜禽生产经营或者生产经营商品代仔畜、雏禽的单位、个人，应当取得种畜禽生产经营许可证。"

@[legal_source] def art28 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_037", "2022-10-30", 28, "1"⟩
  quotation := "农户饲养的种畜禽用于自繁自养和有少量剩余仔畜、雏禽出售的，农户饲养种公畜进行互助配种的，不需要办理种畜禽生产经营许可证。"

/-- 第24条第1款明列的两类须取得种畜禽生产经营许可证的经营活动范围。 -/
@[legal_model, legal_non_action] inductive LicensedActivity where
  /-- 从事种畜禽生产经营（本法第93条第2款所称种畜禽）。 -/
  | breedingStock
  /-- 生产经营商品代仔畜、雏禽。 -/
  | commercialOffspring
  deriving DecidableEq, Repr

@[legal_model] def licensedActivities : LegalModel (List LicensedActivity) :=
  ⟨{ source := art24p1
     methods := [.literal]
     conclusion := "第24条第1款将种畜禽生产经营与商品代仔畜、雏禽生产经营并列纳入许可范围。"
     scopeNote := "仅列明原则性许可活动类别，农户豁免由第28条另行判断。" },
   [.breedingStock, .commercialOffspring]⟩

@[legal_model] def licensedActivityMapping :
    LegalModel.EnumerationMapping licensedActivities :=
  { entries :=
      [("从事种畜禽生产经营", [.breedingStock]),
       ("生产经营商品代仔畜、雏禽", [.commercialOffspring])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第28条明列的两项农户免予办理种畜禽生产经营许可证的情形。 -/
@[legal_model, legal_non_action] inductive FarmerExemption where
  /-- 农户饲养的种畜禽用于自繁自养和有少量剩余仔畜、雏禽出售。 -/
  | selfBreedingMinorSurplus
  /-- 农户饲养种公畜进行互助配种。 -/
  | mutualStudMating
  deriving DecidableEq, Repr

@[legal_model] def farmerExemptions : LegalModel (List FarmerExemption) :=
  ⟨{ source := art28
     methods := [.literal]
     conclusion := "第28条列明两项并列的农户免证情形，主体均限定为农户。"
     scopeNote := "不设定“少量剩余”或“互助配种”的量化标准，须结合事实另行核定。" },
   [.selfBreedingMinorSurplus, .mutualStudMating]⟩

@[legal_model] def farmerExemptionMapping :
    LegalModel.EnumerationMapping farmerExemptions :=
  { entries :=
      [("农户饲养的种畜禽用于自繁自养和有少量剩余仔畜、雏禽出售的", [.selfBreedingMinorSurplus]),
       ("农户饲养种公畜进行互助配种的", [.mutualStudMating])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第28条农户豁免判断：须先核定主体为农户，且两项豁免情形之一成立。
任一条件未核定时依强 Kleene 逻辑保留未定，不将缺证当作否定。 -/
@[legal_model] def farmerExempt
    (isRuralHousehold selfBreedingMinorSurplus mutualStudMating : FactStatus) : FactStatus :=
  isRuralHousehold.and (selfBreedingMinorSurplus.or mutualStudMating)

@[legal_model] def farmerExemptRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art28
     methods := [.literal]
     conclusion := "农户身份与两项豁免情形之一（自繁自养加少量剩余出售，或种公畜互助配种）合取成立时，不需要办理许可证。"
     scopeNote := "仅判断是否免予办理种畜禽生产经营许可证，不免除动物防疫、标识等其他法定义务。"
     externalFacts := ["经营主体是否为农户。",
                       "是否符合自繁自养且仅有少量剩余仔畜、雏禽出售，或种公畜互助配种。"] },
   farmerExempt⟩

/-- 第24条第1款与第28条联动的办证义务判断：活动落入许可范围且不具备农户豁免时，应当取得许可证。 -/
@[legal_model] def licenseRequired
    (inScopeActivity isRuralHousehold selfBreedingMinorSurplus mutualStudMating : FactStatus) :
    FactStatus :=
  inScopeActivity.and (farmerExempt isRuralHousehold selfBreedingMinorSurplus mutualStudMating).not

@[legal_model] def licenseRequiredRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art24p1
     methods := [.literal, .systematic]
     conclusion := "从事第24条第1款所列活动者原则上应办证，但符合第28条农户豁免的除外。"
     scopeNote := "不判断第24条第2款、第25条的具体发证条件，也不判断实际持证状态。"
     supporting := [⟨art28, .relatedProvision, "同版第28条规定农户两项不需要办证的例外。"⟩]
     externalFacts := ["是否从事第24条第1款规定的生产经营活动。",
                       "主体是否为农户以及是否满足第28条任一豁免事实。"] },
   licenseRequired⟩

/-- 农户豁免成立当且仅当主体为农户且两项法定情形至少有一项成立。 -/
theorem farmerExempt_iff (h s m : FactStatus) :
    farmerExemptRule.expected h s m = .established ↔
      h = .established ∧ (s = .established ∨ m = .established) := by
  cases h <;> cases s <;> cases m <;> decide

/-- 应当取得许可证当且仅当活动在范围内，且非农户或两项豁免均被否定。 -/
theorem licenseRequired_iff (a h s m : FactStatus) :
    licenseRequiredRule.expected a h s m = .established ↔
      a = .established ∧ (h = .negated ∨ (s = .negated ∧ m = .negated)) := by
  cases a <;> cases h <;> cases s <;> cases m <;> decide

/-- 非农户主体（如企业或其他单位）从事范围内活动时，无论自繁自养或互助配种事实如何，均不能适用第28条豁免。 -/
theorem nonHousehold_never_exempt (s m : FactStatus) :
    licenseRequiredRule.expected .established .negated s m = .established := by
  cases s <;> cases m <;> decide

/-- 农户满足任一豁免情形时，即使另一豁免情形未核定或被否定，仍无需办理许可证。 -/
theorem farmer_exemption_defeats_requirement (s m : FactStatus)
    (he : s = .established ∨ m = .established) :
    licenseRequiredRule.expected .established .established s m = .negated := by
  rcases he with rfl | rfl <;> first | (cases m <;> decide) | (cases s <;> decide)

/-- 农户身份已确认，但两项豁免均未成立且至少一项尚待核定时，不能推定应当办证，也不能推定豁免。 -/
theorem unresolved_exemption_stays_undetermined (s m : FactStatus)
    (h1 : s ≠ .established) (h2 : m ≠ .established)
    (hu : s = .undetermined ∨ m = .undetermined) :
    licenseRequiredRule.expected .established .established s m = .undetermined := by
  cases s <;> cases m <;> simp_all [licenseRequiredRule, licenseRequired, farmerExempt, FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 二、第26条第1、2款：分级发证机关与 60 个工作日法定审查期限 -/

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_037", "2022-10-30", 26, "1"⟩
  quotation := "申请取得生产家畜卵子、精液、胚胎等遗传材料的生产经营许可证，应当向省、自治区、直辖市人民政府农业农村主管部门提出申请。受理申请的农业农村主管部门应当自收到申请之日起六十个工作日内依法决定是否发放生产经营许可证。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_037", "2022-10-30", 26, "2"⟩
  quotation := "其他种畜禽的生产经营许可证由县级以上地方人民政府农业农村主管部门审核发放。"

/-- 第26条第1、2款字面区分的两类许可对象。
注意：第24条第1款并列的“商品代仔畜、雏禽”在第26条第1、2款未单独点名，
其分级权限由第26条第3款授权国务院农业农村主管部门在《种畜禽生产经营许可管理办法》中细化。 -/
@[legal_model, legal_non_action] inductive LicenseCategory where
  /-- 生产家畜卵子、精液、胚胎等遗传材料。 -/
  | livestockGeneticMaterial
  /-- 其他种畜禽。 -/
  | otherBreedingStock
  deriving DecidableEq, Repr

@[legal_model] def licenseCategories : LegalModel (List LicenseCategory) :=
  ⟨{ source := art26p1
     methods := [.literal, .systematic]
     conclusion := "第26条第1、2款在法律文本中区分家畜遗传材料与其他种畜禽两类发证层级。"
     scopeNote := "不替代第26条第3款授权制定的《种畜禽生产经营许可管理办法》对祖代、父母代及商品代的分级细化。"
     supporting := [⟨art26p2, .relatedProvision, "同版第26条第2款规定其他种畜禽的审核发放机关。"⟩] },
   [.livestockGeneticMaterial, .otherBreedingStock]⟩

@[legal_model] def licenseCategoryMapping :
    LegalModel.EnumerationMapping licenseCategories :=
  { entries :=
      [("生产家畜卵子、精液、胚胎等遗传材料", [.livestockGeneticMaterial]),
       ("其他种畜禽", [.otherBreedingStock])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第26条第1、2款明列的发证机关层级。 -/
@[legal_model, legal_non_action] inductive IssuingAuthorityLevel where
  /-- 省、自治区、直辖市人民政府农业农村主管部门。 -/
  | provincialAgriDept
  /-- 县级以上地方人民政府农业农村主管部门。 -/
  | countyOrAboveLocalAgriDept
  deriving DecidableEq, Repr

@[legal_model] def authorityLevels : LegalModel (List IssuingAuthorityLevel) :=
  ⟨{ source := art26p1
     methods := [.literal, .systematic]
     conclusion := "家畜遗传材料对应省级农业农村主管部门，其他种畜禽对应县级以上地方农业农村主管部门。"
     scopeNote := "仅表达本法明定的最低层级权限，不排除省级依据第26条第3款对祖代以上种畜禽作更高级别收归。"
     supporting := [⟨art26p2, .relatedProvision, "同版第26条第2款规定县级以上地方人民政府农业农村主管部门。"⟩] },
   [.provincialAgriDept, .countyOrAboveLocalAgriDept]⟩

@[legal_model] def authorityLevelMapping :
    LegalModel.EnumerationMapping authorityLevels :=
  { entries :=
      [("省、自治区、直辖市人民政府农业农村主管部门", [.provincialAgriDept]),
       ("县级以上地方人民政府农业农村主管部门", [.countyOrAboveLocalAgriDept])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第26条第1、2款的发证机关层级路由。 -/
@[legal_model] def issuingAuthority : LicenseCategory → IssuingAuthorityLevel
  | .livestockGeneticMaterial => .provincialAgriDept
  | .otherBreedingStock => .countyOrAboveLocalAgriDept

@[legal_model] def issuingAuthorityRule :
    LegalModel (LicenseCategory → IssuingAuthorityLevel) :=
  ⟨{ source := art26p1
     methods := [.literal, .systematic]
     conclusion := "生产家畜卵子、精液、胚胎等遗传材料向省级申请；其他种畜禽由县级以上地方部门审核发放。"
     scopeNote := "具体地域管辖及第26条第3款配套办法的进一步分级须另查配套规范。"
     supporting := [⟨art26p2, .relatedProvision, "同版第26条第2款。"⟩] },
   issuingAuthority⟩

/-- 本法第26条明定的决定期限（单位：工作日）。
仅第1款对家畜遗传材料明确规定自收到申请之日起 60 个工作日；第2款未另设本法特别期限，返回 `none`。 -/
@[legal_model] def decisionWorkdayLimit : LicenseCategory → Option Nat
  | .livestockGeneticMaterial => some 60
  | .otherBreedingStock => none

/-- 核对已过工作日数是否位于第26条本法明定的决定期限内（“六十个工作日内”含第 60 个工作日）。
无本法特别期限的类别返回 `none`，不擅自套用 60 个工作日或推算《行政许可法》一般期限。 -/
@[legal_model] def withinDecisionDeadline (cat : LicenseCategory) (elapsedWorkdays : Nat) : Option Bool :=
  (decisionWorkdayLimit cat).map (fun limit => decide (elapsedWorkdays ≤ limit))

@[legal_model] def decisionDeadlineRule : LegalModel (LicenseCategory → Nat → Option Bool) :=
  ⟨{ source := art26p1
     methods := [.literal]
     conclusion := "家畜遗传材料许可自收到申请之日起 60 个工作日内（含第 60 个工作日）作出决定；其他种畜禽本法未单设工作日数。"
     scopeNote := "不计算法定节假日顺延、补正材料或专家评审是否扣减时限，也不替代《行政许可法》一般审批时限。"
     supporting := [⟨art26p2, .relatedProvision, "同版第26条第2款未为其他种畜禽设置 60 个工作日特别期限。"⟩]
     assumptions := ["elapsedWorkdays 为已按法定工作日口径核算的自收到申请之日起经过的工作日数。"]
     externalFacts := ["申请收到日期、实际工作日计数及是否存在法定中止/不计入期间事由。"] },
   withinDecisionDeadline⟩

/-- 省级农业农村主管部门作为本法唯一明定受理层级，当且仅当申请类别为家畜遗传材料。 -/
theorem issuingAuthority_provincial_iff (c : LicenseCategory) :
    issuingAuthorityRule.expected c = .provincialAgriDept ↔ c = .livestockGeneticMaterial := by
  cases c <;> decide

/-- 家畜遗传材料许可在 60 个工作日内作出决定当且仅当已过工作日数 ≤ 60。 -/
theorem decisionDeadline_geneticMaterial_iff (d : Nat) :
    decisionDeadlineRule.expected .livestockGeneticMaterial d = some true ↔ d ≤ 60 := by
  simp [decisionDeadlineRule, withinDecisionDeadline, decisionWorkdayLimit]

/-- 其他种畜禽在本法第26条第2款下无本法单设的工作日上限，始终返回 `none`。 -/
theorem decisionDeadline_otherBreedingStock_unspecified (d : Nat) :
    decisionDeadlineRule.expected .otherBreedingStock d = none := by
  rfl

/-! ## 三、第27条第2款与第82条：许可证违法分流与 3 万元双档罚款 -/

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_037", "2022-10-30", 27, "2"⟩
  quotation := "禁止无种畜禽生产经营许可证或者违反种畜禽生产经营许可证的规定生产经营种畜禽或者商品代仔畜、雏禽。禁止伪造、变造、转让、租借种畜禽生产经营许可证。"

@[legal_source] def art82 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_037", "2022-10-30", 82, "1"⟩
  quotation := "违反本法规定，无种畜禽生产经营许可证或者违反种畜禽生产经营许可证规定生产经营，或者伪造、变造、转让、租借种畜禽生产经营许可证的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，收缴伪造、变造的种畜禽生产经营许可证，没收种畜禽、商品代仔畜、雏禽和违法所得；违法所得在三万元以上的，并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三万元的，并处三千元以上三万元以下罚款。违反种畜禽生产经营许可证的规定生产经营或者转让、租借种畜禽生产经营许可证，情节严重的，并处吊销种畜禽生产经营许可证。"

/-- 第27条第2款与第82条明列的六类种畜禽生产经营许可证违法行为。 -/
@[legal_model, legal_non_action] inductive LicenseViolation where
  /-- 无种畜禽生产经营许可证生产经营。 -/
  | unlicensedOperation
  /-- 违反种畜禽生产经营许可证规定生产经营。 -/
  | breachLicenseTerms
  /-- 伪造种畜禽生产经营许可证。 -/
  | forgeLicense
  /-- 变造种畜禽生产经营许可证。 -/
  | alterLicense
  /-- 转让种畜禽生产经营许可证。 -/
  | transferLicense
  /-- 租借种畜禽生产经营许可证。 -/
  | leaseOrLendLicense
  deriving DecidableEq, Repr

@[legal_model] def licenseViolations : LegalModel (List LicenseViolation) :=
  ⟨{ source := art82
     methods := [.literal, .systematic]
     conclusion := "第82条与第27条第2款共同界定无证经营、违证经营、伪造、变造、转让、租借六类许可证违法行为。"
     scopeNote := "不含未附具证明等其他章节违法行为；无证经营仍须排除第28条农户豁免。"
     supporting := [⟨art27p2, .relatedProvision, "同版第27条第2款对应禁止规范。"⟩] },
   [.unlicensedOperation, .breachLicenseTerms, .forgeLicense, .alterLicense,
    .transferLicense, .leaseOrLendLicense]⟩

@[legal_model] def licenseViolationMapping :
    LegalModel.EnumerationMapping licenseViolations :=
  { entries :=
      [("无种畜禽生产经营许可证", [.unlicensedOperation]),
       ("违反种畜禽生产经营许可证规定生产经营", [.breachLicenseTerms]),
       ("伪造", [.forgeLicense]),
       ("变造", [.alterLicense]),
       ("转让", [.transferLicense]),
       ("租借", [.leaseOrLendLicense])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第82条明列的五项行政处罚与处分措施（行为类别）。 -/
@[legal_model, legal_action] inductive LicenseSanction where
  /-- 责令停止违法行为。 -/
  | orderStopViolation
  /-- 收缴伪造、变造的种畜禽生产经营许可证。 -/
  | seizeForgedAlteredLicense
  /-- 没收种畜禽、商品代仔畜、雏禽和违法所得。 -/
  | confiscateStockAndProceeds
  /-- 并处罚款。 -/
  | imposeFine
  /-- 情节严重时并处吊销种畜禽生产经营许可证。 -/
  | revokeLicense
  deriving DecidableEq, Repr

@[legal_model] def licenseSanctions : LegalModel (List LicenseSanction) :=
  ⟨{ source := art82
     methods := [.literal]
     conclusion := "第82条列明责令停违、收缴伪造变造证、没收畜禽及违法所得、并处罚款与情节严重吊销许可证五项措施。"
     scopeNote := "仅表达法定处罚种类，各项措施的触发前提由 `art82Measures` 分别约束。" },
   [.orderStopViolation, .seizeForgedAlteredLicense, .confiscateStockAndProceeds,
    .imposeFine, .revokeLicense]⟩

@[legal_model] def licenseSanctionMapping :
    LegalModel.EnumerationMapping licenseSanctions :=
  { entries :=
      [("责令停止违法行为", [.orderStopViolation]),
       ("收缴伪造、变造的种畜禽生产经营许可证", [.seizeForgedAlteredLicense]),
       ("没收种畜禽、商品代仔畜、雏禽和违法所得", [.confiscateStockAndProceeds]),
       ("罚款", [.imposeFine]),
       ("吊销种畜禽生产经营许可证", [.revokeLicense])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 共享动作词汇适配：仅提供第82条语境下的抽象动作成分，不脱离本条条件赋予权限。 -/
@[legal_model] def licenseSanctionConcepts :
    LegalModel (LicenseSanction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := art82
     methods := [.literal]
     conclusion := "责令停止违法行为、收缴、没收、罚款归入行政处罚/执法措施；吊销许可证对应撤销/吊销动作。"
     scopeNote := "仅用于跨专题抽象动作映射，不改变第82条各措施的执法机关、行为前提与情节严重条件。" },
   fun
     | .orderStopViolation => [.takeMeasure]
     | .seizeForgedAlteredLicense => [.takeMeasure]
     | .confiscateStockAndProceeds => [.takeMeasure]
     | .imposeFine => [.takeMeasure]
     | .revokeLicense => [.revoke]⟩

/-- 第82条各项行政处罚措施的触发状态。 -/
@[legal_model] structure Art82Measures where
  orderStop : FactStatus
  seizeForgedAltered : FactStatus
  confiscateStockAndProceeds : FactStatus
  fineDue : FactStatus
  revokeLicense : FactStatus
  deriving DecidableEq, Repr

/-- 第82条行政处罚分流规则：
- `unlicensedOperation` 须同时排除第28条农户豁免（`farmerExemptStatus.not`）；
- `seizeForgedAltered` 仅对伪造、变造许可证触发；
- `revokeLicense` 仅对违反许可证规定生产经营、转让或租借许可证且情节严重触发。 -/
@[legal_model] def art82Measures (violation : LicenseViolation)
    (conductEstablished farmerExemptStatus seriousCircumstance : FactStatus) : Art82Measures :=
  let actionable := match violation with
    | .unlicensedOperation => conductEstablished.and farmerExemptStatus.not
    | _ => conductEstablished
  { orderStop := actionable
    seizeForgedAltered := match violation with
      | .forgeLicense | .alterLicense => actionable
      | _ => .negated
    confiscateStockAndProceeds := actionable
    fineDue := actionable
    revokeLicense := match violation with
      | .breachLicenseTerms | .transferLicense | .leaseOrLendLicense =>
          actionable.and seriousCircumstance
      | _ => .negated }

@[legal_model] def art82MeasuresRule :
    LegalModel (LicenseViolation → FactStatus → FactStatus → FactStatus → Art82Measures) :=
  ⟨{ source := art82
     methods := [.literal, .systematic]
     conclusion := "无证经营受第28条农户豁免约束；收缴仅及于伪造、变造许可证；情节严重吊销许可证仅限违证经营及转让、租借两类情形。"
     scopeNote := "不判断数行为竞合、从轻减轻免罚、治安管理处罚或刑事责任。"
     supporting :=
       [⟨art27p2, .relatedProvision, "同版第27条第2款界定六类禁止行为。"⟩,
        ⟨art28, .relatedProvision, "同版第28条排除符合条件的农户无证经营违法性。"⟩]
     externalFacts := ["对应违法行为是否查实。",
                       "无证经营情形下是否具备第28条农户豁免事实。",
                       "是否构成“情节严重”。"] },
   art82Measures⟩

/-- 第82条罚款法定上下限（单位：整数分）。
违法所得 ≥ 3,000,000 分（3 万元）时，为 1 倍至 3 倍；
没有违法所得或违法所得 < 3,000,000 分时，为 300,000 分至 3,000,000 分（3 千元至 3 万元）。 -/
@[legal_model] def art82FineBounds (proceedsFen : Nat) : Nat × Nat :=
  if 3000000 ≤ proceedsFen then (proceedsFen, 3 * proceedsFen) else (300000, 3000000)

/-- 检验拟处罚款金额（分）是否落入第82条法定区间（含两端）。 -/
@[legal_model] def art82FineWithin (proceedsFen fineFen : Nat) : Bool :=
  let b := art82FineBounds proceedsFen
  decide (b.1 ≤ fineFen ∧ fineFen ≤ b.2)

@[legal_model] def art82FineRule : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art82
     methods := [.literal]
     conclusion := "以违法所得 3 万元（3,000,000 分）为界：3 万元以上（含本数）处 1 至 3 倍，不足 3 万元或无违法所得处 3 千元至 3 万元，区间两端均含本数。"
     scopeNote := "仅验算触发第82条后的普通法定罚款区间，不处理《行政处罚法》减轻处罚或违法所得认定争议。"
     assumptions := ["proceedsFen 与 fineFen 均以非负整数分计量，0 表示没有违法所得。"]
     externalFacts := ["违法所得数额及拟罚款金额已经合法核定。"] },
   art82FineWithin⟩

/-- 符合第28条农户豁免时，无证经营不触发第82条停违、没收及罚款措施。 -/
theorem art82_farmer_exempt_blocks_unlicensed (s : FactStatus) :
    let m := art82MeasuresRule.expected .unlicensedOperation .established .established s
    m.orderStop = .negated ∧ m.confiscateStockAndProceeds = .negated ∧
    m.fineDue = .negated ∧ m.revokeLicense = .negated := by
  cases s <;> decide

/-- 无证经营触发第82条基础罚则（停违、没收、罚款）当且仅当行为查实且已排除第28条农户豁免；豁免状态未核定时保留未定。 -/
theorem art82_unlicensed_fineDue_iff (c e s : FactStatus) :
    (art82MeasuresRule.expected .unlicensedOperation c e s).fineDue = .established ↔
      c = .established ∧ e = .negated := by
  cases c <;> cases e <;> cases s <;> decide

/-- 收缴伪造、变造许可证触发当且仅当行为属于伪造或变造且行为查实。 -/
theorem art82_seize_iff (v : LicenseViolation) (c e s : FactStatus) :
    (art82MeasuresRule.expected v c e s).seizeForgedAltered = .established ↔
      (v = .forgeLicense ∨ v = .alterLicense) ∧ c = .established := by
  cases v <;> cases c <;> cases e <;> cases s <;> decide

/-- 吊销种畜禽生产经营许可证触发当且仅当行为属于违证经营、转让或租借，且行为与情节严重均查实。 -/
theorem art82_revoke_iff (v : LicenseViolation) (c e s : FactStatus) :
    (art82MeasuresRule.expected v c e s).revokeLicense = .established ↔
      (v = .breachLicenseTerms ∨ v = .transferLicense ∨ v = .leaseOrLendLicense) ∧
        c = .established ∧ s = .established := by
  cases v <;> cases c <;> cases e <;> cases s <;> decide

/-- 违法所得在 3 万元以上（含 3 万元）时，第82条罚款区间为违法所得 1 倍至 3 倍。 -/
theorem art82FineWithin_high_iff (p f : Nat) (hp : 3000000 ≤ p) :
    art82FineRule.expected p f = true ↔ p ≤ f ∧ f ≤ 3 * p := by
  simp [art82FineRule, art82FineWithin, art82FineBounds, hp]

/-- 没有违法所得或违法所得不足 3 万元时，第82条罚款区间为 3 千元至 3 万元。 -/
theorem art82FineWithin_low_iff (p f : Nat) (hp : p < 3000000) :
    art82FineRule.expected p f = true ↔ 300000 ≤ f ∧ f ≤ 3000000 := by
  have hnot : ¬ 3000000 ≤ p := by omega
  simp [art82FineRule, art82FineWithin, art82FineBounds, hnot]

/-- 第82条 3 万元临界点两档无缝相接：违法所得 29,999.99 元与 30,000.00 元的公共合法罚款额唯一，为 30,000.00 元。 -/
theorem art82Fine_threshold_unique_overlap (f : Nat) :
    (art82FineRule.expected 2999999 f = true ∧ art82FineRule.expected 3000000 f = true) ↔
      f = 3000000 := by
  simp [art82FineRule, art82FineWithin, art82FineBounds]
  omega

/-- 第82条临界阶梯量化：违法所得从 29,999.99 元增至 30,000.00 元（+1 分），
法定罚款下限跳升 27,000.00 元（2,700,000 分），上限跳升 60,000.00 元（6,000,000 分）。
此为分段政策性阶梯的忠实刻画，不预设为立法瑕疵。 -/
theorem art82Fine_threshold_jump :
    (art82FineBounds 3000000).1 - (art82FineBounds 2999999).1 = 2700000 ∧
    (art82FineBounds 3000000).2 - (art82FineBounds 2999999).2 = 6000000 := by
  decide

/-! ## 四、第31条与第85条：销售种畜禽六项禁令分流与 5 万元双档罚则 -/

@[legal_source] def art31 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_037", "2022-10-30", 31, "1"⟩
  quotation := "销售种畜禽，不得有下列行为：\n（一）以其他畜禽品种、配套系冒充所销售的种畜禽品种、配套系；\n（二）以低代别种畜禽冒充高代别种畜禽；\n（三）以不符合种用标准的畜禽冒充种畜禽；\n（四）销售未经批准进口的种畜禽；\n（五）销售未附具本法第三十条规定的种畜禽合格证明、检疫证明的种畜禽或者未附具家畜系谱的种畜；\n（六）销售未经审定或者鉴定的种畜禽品种、配套系。"

@[legal_source] def art85 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_037", "2022-10-30", 85, "1"⟩
  quotation := "销售种畜禽有本法第三十一条第一项至第四项违法行为之一的，由县级以上地方人民政府农业农村主管部门和市场监督管理部门按照职责分工责令停止销售，没收违法销售的（种）畜禽和违法所得；违法所得在五万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五万元的，并处五千元以上五万元以下罚款；情节严重的，并处吊销种畜禽生产经营许可证或者营业执照。"

/-- 第31条明列的六项销售种畜禽禁止行为。 -/
@[legal_model, legal_non_action] inductive ProhibitedSaleItem where
  /-- 第一项：以其他畜禽品种、配套系冒充所销售的种畜禽品种、配套系。 -/
  | counterfeitBreedOrLine
  /-- 第二项：以低代别种畜禽冒充高代别种畜禽。 -/
  | lowerGenerationAsHigher
  /-- 第三项：以不符合种用标准的畜禽冒充种畜禽。 -/
  | substandardAsBreedingStock
  /-- 第四项：销售未经批准进口的种畜禽。 -/
  | unapprovedImportedStock
  /-- 第五项：未附具第30条规定的合格证明、检疫证明或家畜系谱（分流至第88条，其中缺检疫证明的由第88条第2款转致《动物防疫法》，均不适用第85条）。 -/
  | missingRequiredDocuments
  /-- 第六项：销售未经审定或者鉴定的种畜禽品种、配套系（分流至第81条，不适用第85条）。 -/
  | unapprovedUnappraisedBreed
  deriving DecidableEq, Repr

@[legal_model] def prohibitedSaleItems : LegalModel (List ProhibitedSaleItem) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "第31条穷举六项销售种畜禽禁止行为，各项在法律责任章中分别归入第85条、第88条与第81条。"
     scopeNote := "第六项与第24条第2款第（一）项经批准引进境外品种之间的衔接疑点由全国审计 #46 另行记录。" },
   [.counterfeitBreedOrLine, .lowerGenerationAsHigher, .substandardAsBreedingStock,
    .unapprovedImportedStock, .missingRequiredDocuments, .unapprovedUnappraisedBreed]⟩

@[legal_model] def prohibitedSaleItemMapping :
    LegalModel.EnumerationMapping prohibitedSaleItems :=
  { entries :=
      [("以其他畜禽品种、配套系冒充所销售的种畜禽品种、配套系", [.counterfeitBreedOrLine]),
       ("以低代别种畜禽冒充高代别种畜禽", [.lowerGenerationAsHigher]),
       ("以不符合种用标准的畜禽冒充种畜禽", [.substandardAsBreedingStock]),
       ("销售未经批准进口的种畜禽", [.unapprovedImportedStock]),
       ("销售未附具本法第三十条规定的种畜禽合格证明、检疫证明的种畜禽或者未附具家畜系谱的种畜", [.missingRequiredDocuments]),
       ("销售未经审定或者鉴定的种畜禽品种、配套系", [.unapprovedUnappraisedBreed])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第85条明确限定仅适用于第31条第一项至第四项，排除第五项（归第88条，其中缺检疫证明的由第88条第2款转致《动物防疫法》）与第六项（归第81条）。 -/
@[legal_model] def triggersArt85 : ProhibitedSaleItem → Bool
  | .counterfeitBreedOrLine
  | .lowerGenerationAsHigher
  | .substandardAsBreedingStock
  | .unapprovedImportedStock => true
  | .missingRequiredDocuments
  | .unapprovedUnappraisedBreed => false

/-- 第85条各项行政处罚措施的触发状态。 -/
@[legal_model] structure Art85Measures where
  orderStopSale : FactStatus
  confiscateStockAndProceeds : FactStatus
  fineDue : FactStatus
  revokeLicenseOrBusinessLicense : FactStatus
  deriving DecidableEq, Repr

/-- 第85条行政处罚触发与分流：仅第31条第一项至第四项可触发本条措施，
其中吊销种畜禽生产经营许可证或者营业执照须叠加“情节严重”。 -/
@[legal_model] def art85Measures (item : ProhibitedSaleItem)
    (saleConduct seriousCircumstance : FactStatus) : Art85Measures :=
  let triggered := (FactStatus.ofBool (triggersArt85 item)).and saleConduct
  { orderStopSale := triggered
    confiscateStockAndProceeds := triggered
    fineDue := triggered
    revokeLicenseOrBusinessLicense := triggered.and seriousCircumstance }

@[legal_model] def art85MeasuresRule :
    LegalModel (ProhibitedSaleItem → FactStatus → FactStatus → Art85Measures) :=
  ⟨{ source := art85
     methods := [.literal, .systematic]
     conclusion := "第85条仅覆盖第31条第一项至第四项；第五项（缺证）与第六项（未审定鉴定）不在本条射程内；情节严重时并处吊销种畜禽生产经营许可证或者营业执照。"
     scopeNote := "不替代农业农村部门与市场监管部门的职责分工，也不处理第88条（含第2款转致《动物防疫法》）或第81条的具体罚则。"
     supporting := [⟨art31, .relatedProvision, "同版第31条六项销售种畜禽禁止行为。"⟩]
     externalFacts := ["销售行为落入第31条的具体项别及事实是否查实。",
                       "是否构成“情节严重”。"] },
   art85Measures⟩

/-- 第85条罚款法定上下限（单位：整数分）。
违法所得 ≥ 5,000,000 分（5 万元）时，为 1 倍至 5 倍；
没有违法所得或违法所得 < 5,000,000 分时，为 500,000 分至 5,000,000 分（5 千元至 5 万元）。 -/
@[legal_model] def art85FineBounds (proceedsFen : Nat) : Nat × Nat :=
  if 5000000 ≤ proceedsFen then (proceedsFen, 5 * proceedsFen) else (500000, 5000000)

/-- 检验拟处罚款金额（分）是否落入第85条法定区间（含两端）。 -/
@[legal_model] def art85FineWithin (proceedsFen fineFen : Nat) : Bool :=
  let b := art85FineBounds proceedsFen
  decide (b.1 ≤ fineFen ∧ fineFen ≤ b.2)

@[legal_model] def art85FineRule : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art85
     methods := [.literal]
     conclusion := "以违法所得 5 万元（5,000,000 分）为界：5 万元以上（含本数）处 1 至 5 倍，不足 5 万元或无违法所得处 5 千元至 5 万元，两端均含本数。"
     scopeNote := "仅验算第85条普通法定罚款区间，不决定农业农村与市场监管部门的具体分工或减轻处罚。"
     assumptions := ["proceedsFen 与 fineFen 均以非负整数分计量，0 表示没有违法所得。"]
     externalFacts := ["违法所得数额及拟罚款金额已经合法核定。"] },
   art85FineWithin⟩

/-- 第85条基础处罚触发当且仅当行为属于第31条第一项至第四项之一且查实。 -/
theorem art85_triggers_items1_to_4_iff (i : ProhibitedSaleItem) (c s : FactStatus) :
    (art85MeasuresRule.expected i c s).fineDue = .established ↔
      (i = .counterfeitBreedOrLine ∨ i = .lowerGenerationAsHigher ∨
       i = .substandardAsBreedingStock ∨ i = .unapprovedImportedStock) ∧
        c = .established := by
  cases i <;> cases c <;> cases s <;> decide

/-- 第31条第五项（缺证）与第六项（未审定鉴定）不触发第85条罚则，即使行为和情节严重均查实。 -/
theorem art85_excludes_items5_and_6 (c s : FactStatus) :
    (art85MeasuresRule.expected .missingRequiredDocuments c s).fineDue = .negated ∧
    (art85MeasuresRule.expected .unapprovedUnappraisedBreed c s).fineDue = .negated := by
  cases c <;> cases s <;> decide

/-- 第85条吊销证照触发当且仅当行为落入第一至四项、违法行为查实且情节严重查实。 -/
theorem art85_revoke_iff (i : ProhibitedSaleItem) (c s : FactStatus) :
    (art85MeasuresRule.expected i c s).revokeLicenseOrBusinessLicense = .established ↔
      triggersArt85 i = true ∧ c = .established ∧ s = .established := by
  cases i <;> cases c <;> cases s <;> decide

/-- 违法所得在 5 万元以上（含 5 万元）时，第85条罚款区间为违法所得 1 倍至 5 倍。 -/
theorem art85FineWithin_high_iff (p f : Nat) (hp : 5000000 ≤ p) :
    art85FineRule.expected p f = true ↔ p ≤ f ∧ f ≤ 5 * p := by
  simp [art85FineRule, art85FineWithin, art85FineBounds, hp]

/-- 没有违法所得或违法所得不足 5 万元时，第85条罚款区间为 5 千元至 5 万元。 -/
theorem art85FineWithin_low_iff (p f : Nat) (hp : p < 5000000) :
    art85FineRule.expected p f = true ↔ 500000 ≤ f ∧ f ≤ 5000000 := by
  have hnot : ¬ 5000000 ≤ p := by omega
  simp [art85FineRule, art85FineWithin, art85FineBounds, hnot]

/-- 第85条 5 万元临界点两档无缝相接：违法所得 49,999.99 元与 50,000.00 元的公共合法罚款额唯一，为 50,000.00 元。 -/
theorem art85Fine_threshold_unique_overlap (f : Nat) :
    (art85FineRule.expected 4999999 f = true ∧ art85FineRule.expected 5000000 f = true) ↔
      f = 5000000 := by
  simp [art85FineRule, art85FineWithin, art85FineBounds]
  omega

/-- 第85条临界阶梯量化：违法所得从 49,999.99 元增至 50,000.00 元（+1 分），
法定罚款下限跳升 45,000.00 元（4,500,000 分），上限跳升 200,000.00 元（20,000,000 分）。
此为分段政策性阶梯的精确刻画（对应全国审计候选 8c1eb5d6fb69 的 constructiveLeave 定性），不夸大为立法瑕疵。 -/
theorem art85Fine_threshold_jump :
    (art85FineBounds 5000000).1 - (art85FineBounds 4999999).1 = 4500000 ∧
    (art85FineBounds 5000000).2 - (art85FineBounds 4999999).2 = 20000000 := by
  decide

/-! ## 五、临界值与边界回归（匿名 example） -/

-- 第24条第1款 × 第28条：农户豁免、非农户不得豁免、缺证保留未定。
example :
    licenseRequired .established .established .established .negated = .negated ∧
    licenseRequired .established .established .negated .established = .negated ∧
    licenseRequired .established .established .negated .negated = .established ∧
    licenseRequired .established .established .negated .undetermined = .undetermined ∧
    licenseRequired .established .negated .established .established = .established ∧
    licenseRequired .negated .negated .negated .negated = .negated := by decide

-- 第26条第1、2款：60 个工作日边界（0、59、60 为内，61 为外；其他种畜禽无本法特别期限）。
example :
    withinDecisionDeadline .livestockGeneticMaterial 0 = some true ∧
    withinDecisionDeadline .livestockGeneticMaterial 59 = some true ∧
    withinDecisionDeadline .livestockGeneticMaterial 60 = some true ∧
    withinDecisionDeadline .livestockGeneticMaterial 61 = some false ∧
    withinDecisionDeadline .otherBreedingStock 60 = none := by decide

-- 第82条：0 元、29,999.99 元、30,000.00 元罚款临界点及端点 ±1 分校验。
example :
    art82FineWithin 0 299999 = false ∧
    art82FineWithin 0 300000 = true ∧
    art82FineWithin 0 3000000 = true ∧
    art82FineWithin 0 3000001 = false ∧
    art82FineWithin 2999999 300000 = true ∧
    art82FineWithin 2999999 3000000 = true ∧
    art82FineWithin 2999999 3000001 = false ∧
    art82FineWithin 3000000 2999999 = false ∧
    art82FineWithin 3000000 3000000 = true ∧
    art82FineWithin 3000000 9000000 = true ∧
    art82FineWithin 3000000 9000001 = false := by decide

-- 第82条：无证经营与伪造许可证不触发吊销许可证；违证经营情节严重触发吊销。
example :
    (art82Measures .unlicensedOperation .established .negated .established).revokeLicense = .negated ∧
    (art82Measures .forgeLicense .established .negated .established).seizeForgedAltered = .established ∧
    (art82Measures .forgeLicense .established .negated .established).revokeLicense = .negated ∧
    (art82Measures .breachLicenseTerms .established .negated .established).revokeLicense = .established ∧
    (art82Measures .transferLicense .established .negated .undetermined).revokeLicense = .undetermined := by decide

-- 第85条：0 元、49,999.99 元、50,000.00 元罚款临界点及端点 ±1 分校验。
example :
    art85FineWithin 0 499999 = false ∧
    art85FineWithin 0 500000 = true ∧
    art85FineWithin 0 5000000 = true ∧
    art85FineWithin 0 5000001 = false ∧
    art85FineWithin 4999999 500000 = true ∧
    art85FineWithin 4999999 5000000 = true ∧
    art85FineWithin 4999999 5000001 = false ∧
    art85FineWithin 5000000 4999999 = false ∧
    art85FineWithin 5000000 5000000 = true ∧
    art85FineWithin 5000000 25000000 = true ∧
    art85FineWithin 5000000 25000001 = false := by decide

/-! ## 六、NormVerify 逐条核验投影（第 24、26、27、28、31、82、85 条） -/

/-- 第24条种畜禽生产经营许可义务及六项申请条件。 -/
@[legal_model, legal_non_action] inductive Art24LicenseRule where
  | obtainBreedingLicense
  | applicationSixConditions
  deriving DecidableEq, Repr

@[legal_model] def art24p1Scope : LegalModel (List Art24LicenseRule) :=
  licenseRequiredRule.withExpected [.obtainBreedingLicense]
@[legal_model] def art24p1Mapping : LegalModel.EnumerationMapping art24p1Scope :=
  art24p1Scope.mapSingleExplicit "从事种畜禽生产经营或者生产经营商品代仔畜、雏禽的单位、个人，应当取得种畜禽生产经营许可证" [.obtainBreedingLicense]
@[norm_projection] def art24p1Projection : LegalModel.EnumerationProjection art24p1Scope :=
  art24p1Mapping.statement .duty "从事种畜禽生产经营或者生产经营商品代仔畜、雏禽的单位、个人"
    (decode := art24p1Mapping.decodeWrapped "从事种畜禽生产经营或者生产经营商品代仔畜、雏禽的单位、个人，")
    (prerequisites := ["从事种畜禽生产经营或者生产经营商品代仔畜、雏禽"])

@[legal_model] def art24p2Scope : LegalModel (List Art24LicenseRule) :=
  (art24p1.atPosition 24 "2"
    "申请取得种畜禽生产经营许可证，应当具备下列条件：\n（一）生产经营的种畜禽是通过国家畜禽遗传资源委员会审定或者鉴定的品种、配套系，或者是经批准引进的境外品种、配套系；\n（二）有与生产经营规模相适应的畜牧兽医技术人员；\n（三）有与生产经营规模相适应的繁育设施设备；\n（四）具备法律、行政法规和国务院农业农村主管部门规定的种畜禽防疫条件；\n（五）有完善的质量管理和育种记录制度；\n（六）法律、行政法规规定的其他条件。").literalModel
    "申请种畜禽生产经营许可证应当具备六项法定条件。" "对应第24条第2款（上游 N 合并行引文）。" [.applicationSixConditions]
@[legal_model] def art24p2Mapping : LegalModel.EnumerationMapping art24p2Scope :=
  art24p2Scope.mapSingleExplicit "申请取得种畜禽生产经营许可证，应当具备下列条件：\n（一）生产经营的种畜禽是通过国家畜禽遗传资源委员会审定或者鉴定的品种、配套系，或者是经批准引进的境外品种、配套系；\n（二）有与生产经营规模相适应的畜牧兽医技术人员；\n（三）有与生产经营规模相适应的繁育设施设备；\n（四）具备法律、行政法规和国务院农业农村主管部门规定的种畜禽防疫条件；\n（五）有完善的质量管理和育种记录制度；\n（六）法律、行政法规规定的其他条件。"
  [.applicationSixConditions]
@[norm_projection] def art24p2Projection : LegalModel.EnumerationProjection art24p2Scope :=
  art24p2Mapping.statement .procedure "申请取得种畜禽生产经营许可证的单位、个人"
    (decode := art24p2Mapping.decodeExact
      "应当具备下列条件：（一）生产经营的种畜禽是通过国家畜禽遗传资源委员会审定或者鉴定的品种、配套系，或者是经批准引进的境外品种、配套系；（二）有与生产经营规模相适应的畜牧兽医技术人员；（三）有与生产经营规模相适应的繁育设施设备；（四）具备法律、行政法规和国务院农业农村主管部门规定的种畜禽防疫条件；（五）有完善的质量管理和育种记录制度；（六）法律、行政法规规定的其他条件。"
      "申请取得种畜禽生产经营许可证，应当具备下列条件：\n（一）生产经营的种畜禽是通过国家畜禽遗传资源委员会审定或者鉴定的品种、配套系，或者是经批准引进的境外品种、配套系；\n（二）有与生产经营规模相适应的畜牧兽医技术人员；\n（三）有与生产经营规模相适应的繁育设施设备；\n（四）具备法律、行政法规和国务院农业农村主管部门规定的种畜禽防疫条件；\n（五）有完善的质量管理和育种记录制度；\n（六）法律、行政法规规定的其他条件。")
    (prerequisites := ["申请取得种畜禽生产经营许可证"])
    (joinPrintedLines := true)

/-- 第26条三级管理（上游 N 遗漏第1款前句与第3款后两句引文，三项记录全覆盖）。 -/
@[legal_model, legal_non_action] inductive Art26IssuingRule where
  | geneticMaterialSixtyWorkdays
  | otherBreedingStockLocalIssue
  | unifiedPlatformManagement
  deriving DecidableEq, Repr

@[legal_model] def art26p1Scope : LegalModel (List Art26IssuingRule) :=
  (art26p1.atPosition 26 "1"
    "受理申请的农业农村主管部门应当自收到申请之日起六十个工作日内依法决定是否发放生产经营许可证。").literalModel
    "受理部门应当自收到申请之日起六十个工作日内依法决定是否发放许可证。" "对应第26条第1款后句。" [.geneticMaterialSixtyWorkdays]
@[legal_model] def art26p1Mapping : LegalModel.EnumerationMapping art26p1Scope :=
  art26p1Scope.mapSingleExplicit "受理申请的农业农村主管部门应当自收到申请之日起六十个工作日内依法决定是否发放生产经营许可证" [.geneticMaterialSixtyWorkdays]
@[norm_projection] def art26p1Projection : LegalModel.EnumerationProjection art26p1Scope :=
  art26p1Mapping.statement .procedure "申请人和省、自治区、直辖市人民政府农业农村主管部门"
    (decode := art26p1Mapping.decodeExact
      "申请应向省级农业农村主管部门提出；受理部门应自收到申请之日起六十个工作日内依法决定是否发放许可证"
      "受理申请的农业农村主管部门应当自收到申请之日起六十个工作日内依法决定是否发放生产经营许可证")
    (prerequisites := ["申请取得生产家畜卵子、精液、胚胎等遗传材料的生产经营许可证"])
    (proceduralTiming := some "自收到申请之日起六十个工作日内")
    (quantityConstraint := some "六十个工作日")

@[legal_model] def art26p2Scope : LegalModel (List Art26IssuingRule) :=
  (art26p2.atPosition 26 "2" art26p2.quotation).literalModel
    "其他种畜禽生产经营许可证由县级以上地方农业农村主管部门审核发放。" "对应第26条第2款。" [.otherBreedingStockLocalIssue]
@[legal_model] def art26p2Mapping : LegalModel.EnumerationMapping art26p2Scope :=
  art26p2Scope.mapSingleExplicit "其他种畜禽的生产经营许可证由县级以上地方人民政府农业农村主管部门审核发放" [.otherBreedingStockLocalIssue]
@[norm_projection] def art26p2Projection : LegalModel.EnumerationProjection art26p2Scope :=
  art26p2Mapping.statement .authority "县级以上地方人民政府农业农村主管部门"
    (decode := art26p2Mapping.decodeExact
      "审核发放其他种畜禽的生产经营许可证"
      "其他种畜禽的生产经营许可证由县级以上地方人民政府农业农村主管部门审核发放")
    (prerequisites := ["其他种畜禽的生产经营许可证申请"])

@[legal_model] def art26p3Scope : LegalModel (List Art26IssuingRule) :=
  (art26p1.atPosition 26 "3"
    "国家对种畜禽生产经营许可证实行统一管理、分级负责，在统一的信息平台办理。").literalModel
    "国家对种畜禽生产经营许可证实行统一管理、分级负责，在统一信息平台办理。" "对应第26条第3款首句。" [.unifiedPlatformManagement]
@[legal_model] def art26p3Mapping : LegalModel.EnumerationMapping art26p3Scope :=
  art26p3Scope.mapSingleExplicit "国家对种畜禽生产经营许可证实行统一管理、分级负责，在统一的信息平台办理" [.unifiedPlatformManagement]
@[norm_projection] def art26p3Projection : LegalModel.EnumerationProjection art26p3Scope :=
  art26p3Mapping.statement .procedure "国家对种畜禽生产经营许可证的管理"
    (decode := art26p3Mapping.decodeExact
      "实行统一管理、分级负责，在统一的信息平台办理；审批和发放信息依法向社会公开；具体办法和许可证样式由国务院农业农村主管部门制定"
      "国家对种畜禽生产经营许可证实行统一管理、分级负责，在统一的信息平台办理")

/-- 第26条第1款前句申请受理与第3款公开及制定办法完整法源词项映射。 -/
@[legal_model, legal_non_action] inductive Art26FullClause where
  | geneticMaterialApplyToProvince
  | publicDisclosureOfLicenseInfo
  | ministryMeasuresAndTemplate
  deriving DecidableEq, Repr

@[legal_model] def art26p1FullScope : LegalModel (List Art26FullClause) :=
  art26p1.literalModel
    "申请生产家畜遗传材料许可证应当向省级农业农村主管部门提出申请。"
    "对应第26条第1款第1句。"
    [.geneticMaterialApplyToProvince]

@[legal_model] def art26p1FullMapping : LegalModel.EnumerationMapping art26p1FullScope :=
  art26p1FullScope.mapSingleExplicit "申请取得生产家畜卵子、精液、胚胎等遗传材料的生产经营许可证，应当向省、自治区、直辖市人民政府农业农村主管部门提出申请"
  [.geneticMaterialApplyToProvince]

@[legal_model] def art26p3FullScope : LegalModel (List Art26FullClause) :=
  (art26p1.atPosition 26 "3"
    "国家对种畜禽生产经营许可证实行统一管理、分级负责，在统一的信息平台办理。种畜禽生产经营许可证的审批和发放信息应当依法向社会公开。具体办法和许可证样式由国务院农业农村主管部门制定。").literalModel
    "审批发放信息依法向社会公开，具体办法和许可证样式由国务院农业农村主管部门制定。"
    "对应第26条第3款第2、3句。"
    [.publicDisclosureOfLicenseInfo, .ministryMeasuresAndTemplate]

@[legal_model] def art26p3FullMapping : LegalModel.EnumerationMapping art26p3FullScope :=
  art26p3FullScope.mapAtoms
    [("种畜禽生产经营许可证的审批和发放信息应当依法向社会公开", .publicDisclosureOfLicenseInfo),
     ("具体办法和许可证样式由国务院农业农村主管部门制定", .ministryMeasuresAndTemplate)]

/-- 第27条许可证载明事项与六类违法禁止行为。 -/
@[legal_model, legal_non_action] inductive Art27LicenseDetailsRule where
  | licenseRequiredEntries
  | prohibitedLicenseConduct
  deriving DecidableEq, Repr

@[legal_model] def art27p1Scope : LegalModel (List Art27LicenseDetailsRule) :=
  (art27p2.atPosition 27 "1"
    "种畜禽生产经营许可证应当注明生产经营者名称、场（厂）址、生产经营范围及许可证有效期的起止日期等。").literalModel
    "许可证应当注明生产经营者名称、场（厂）址、生产经营范围及有效期起止日期等。" "对应第27条第1款。" [.licenseRequiredEntries]
@[legal_model] def art27p1Mapping : LegalModel.EnumerationMapping art27p1Scope :=
  art27p1Scope.mapSingleExplicit "种畜禽生产经营许可证应当注明生产经营者名称、场（厂）址、生产经营范围及许可证有效期的起止日期等" [.licenseRequiredEntries]
@[norm_projection] def art27p1Projection : LegalModel.EnumerationProjection art27p1Scope :=
  art27p1Mapping.statement .duty "种畜禽生产经营许可证持证人"
    (decode := art27p1Mapping.decodeWrapped "种畜禽生产经营")
    (prerequisites := ["持有种畜禽生产经营许可证"])

@[legal_model] def art27p2Scope : LegalModel (List Art27LicenseDetailsRule) :=
  (art27p2.atPosition 27 "2" art27p2.quotation).literalModel
    "禁止无证或违证生产经营以及伪造、变造、转让、租借许可证。" "对应第27条第2款。" [.prohibitedLicenseConduct]
@[legal_model] def art27p2Mapping : LegalModel.EnumerationMapping art27p2Scope :=
  art27p2Scope.mapSingleExplicit "禁止无种畜禽生产经营许可证或者违反种畜禽生产经营许可证的规定生产经营种畜禽或者商品代仔畜、雏禽。禁止伪造、变造、转让、租借种畜禽生产经营许可证"
  [.prohibitedLicenseConduct]
@[norm_projection] def art27p2Projection : LegalModel.EnumerationProjection art27p2Scope :=
  art27p2Mapping.statement .prohibition "任何单位和个人"
    (decode := art27p2Mapping.decodeExact
      "禁止无证或违反许可证规定生产经营种畜禽或商品代仔畜、雏禽；禁止伪造、变造、转让、租借许可证"
      "禁止无种畜禽生产经营许可证或者违反种畜禽生产经营许可证的规定生产经营种畜禽或者商品代仔畜、雏禽。禁止伪造、变造、转让、租借种畜禽生产经营许可证")

/-- 第28条农户两项免证情形。 -/
@[legal_model, legal_non_action] inductive Art28FarmerExemptionRule where
  | exemptRuralHousehold
  deriving DecidableEq, Repr

@[legal_model] def art28Scope : LegalModel (List Art28FarmerExemptionRule) :=
  farmerExemptRule.withExpected [.exemptRuralHousehold]
@[legal_model] def art28Mapping : LegalModel.EnumerationMapping art28Scope :=
  art28Scope.mapSingle "农户饲养的种畜禽用于自繁自养和有少量剩余仔畜、雏禽出售的，农户饲养种公畜进行互助配种的，不需要办理种畜禽生产经营许可证"
@[norm_projection] def art28Projection : LegalModel.EnumerationProjection art28Scope :=
  art28Mapping.statement .exemption "农户"
    (decode := art28Mapping.decodeWrapped "农户饲养的种畜禽用于自繁自养和有少量剩余仔畜、雏禽出售的，农户饲养种公畜进行互助配种的，")
    (prerequisites := ["饲养的种畜禽用于自繁自养和有少量剩余仔畜、雏禽出售", "饲养种公畜进行互助配种"])

/-- 第31条销售种畜禽六项禁止行为（上游 N 合并行引文）。 -/
@[legal_model, legal_non_action] inductive Art31ProhibitedSaleRule where
  | sixProhibitedSaleActs
  deriving DecidableEq, Repr

@[legal_model] def art31Scope : LegalModel (List Art31ProhibitedSaleRule) :=
  (art31.atPosition 31 "1" art31.quotation).literalModel
    "销售种畜禽不得实施六项明列禁止行为。" "对应第31条全文。" [.sixProhibitedSaleActs]
@[legal_model] def art31Mapping : LegalModel.EnumerationMapping art31Scope :=
  art31Scope.mapSingle "销售种畜禽，不得有下列行为：\n（一）以其他畜禽品种、配套系冒充所销售的种畜禽品种、配套系；\n（二）以低代别种畜禽冒充高代别种畜禽；\n（三）以不符合种用标准的畜禽冒充种畜禽；\n（四）销售未经批准进口的种畜禽；\n（五）销售未附具本法第三十条规定的种畜禽合格证明、检疫证明的种畜禽或者未附具家畜系谱的种畜；\n（六）销售未经审定或者鉴定的种畜禽品种、配套系。"
@[norm_projection] def art31Projection : LegalModel.EnumerationProjection art31Scope :=
  art31Mapping.statement .prohibition "销售种畜禽的单位和个人"
    (decode := art31Mapping.decodeExact
      "不得以其他品种冒充、以低代别冒充高代别、以不符合种用标准冒充、销售未经批准进口的、销售未附具合格证明和检疫证明或未附具家畜系谱的、销售未经审定或鉴定的种畜禽品种、配套系"
      "销售种畜禽，不得有下列行为：\n（一）以其他畜禽品种、配套系冒充所销售的种畜禽品种、配套系；\n（二）以低代别种畜禽冒充高代别种畜禽；\n（三）以不符合种用标准的畜禽冒充种畜禽；\n（四）销售未经批准进口的种畜禽；\n（五）销售未附具本法第三十条规定的种畜禽合格证明、检疫证明的种畜禽或者未附具家畜系谱的种畜；\n（六）销售未经审定或者鉴定的种畜禽品种、配套系。")
    (prerequisites := ["销售种畜禽"])
    (joinPrintedLines := true)

/-- 第82条基础行政处罚（首句：六类许可证违法行为的停违、收缴、没收与三万元双档罚款，不含尾句吊证）。
上游锁定抽取快照 `CnLawNational.N.Economic.S037.i_130` 既在 220 字处截断引文，又将尾句“情节严重的，并处吊销种畜禽生产经营许可证”
直接并入含伪造、变造、无证在内的六类行为宽条件记录下，缺失尾句对“违反许可证规定生产经营、转让、租借”三类行为的专门限定。
因此此处不声明将宽条件记录记为通过的 `@[norm_projection]`，而是将首句基础处罚与尾句限缩吊证拆分保留完整原文映射，
并将吊证行为范围要件明确标为“条件待核”，防止把六类共用处罚标签算作吊证要件对齐。 -/
@[legal_model, legal_non_action] inductive Art82BaseSanctionRule where
  | sixActBaseSanctions
  deriving DecidableEq, Repr

@[legal_model] def art82BasePenaltyScope : LegalModel (List Art82BaseSanctionRule) :=
  (art82.atPosition 82 "1"
    "违反本法规定，无种畜禽生产经营许可证或者违反种畜禽生产经营许可证规定生产经营，或者伪造、变造、转让、租借种畜禽生产经营许可证的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，收缴伪造、变造的种畜禽生产经营许可证，没收种畜禽、商品代仔畜、雏禽和违法所得；违法所得在三万元以上的，并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三万元的，并处三千元以上三万元以下罚款。").literalModel
    "许可证六类违法行为触发责令停止违法行为、收缴伪造或变造许可证、没收种畜禽与商品代仔畜雏禽及违法所得、以及以三万元为界的两档罚款；本句不含吊销许可证。"
    "对应第82条首句完整原文映射。因上游锁定抽取记录 i_130 将尾句吊证合并于六类宽前提且引文截断于220字，本条不以宽条件记录作 `@[norm_projection]` 通过证据，诚实保持 partial。"
    [.sixActBaseSanctions]

@[legal_model] def art82BasePenaltyMapping : LegalModel.EnumerationMapping art82BasePenaltyScope :=
  art82BasePenaltyScope.mapSingle "违反本法规定，无种畜禽生产经营许可证或者违反种畜禽生产经营许可证规定生产经营，或者伪造、变造、转让、租借种畜禽生产经营许可证的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，收缴伪造、变造的种畜禽生产经营许可证，没收种畜禽、商品代仔畜、雏禽和违法所得；违法所得在三万元以上的，并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三万元的，并处三千元以上三万元以下罚款"

/-- 第82条尾句情节严重吊销许可证完整法源词项映射（仅限违证生产经营、转让、租借三类行为，不适用于无证、伪造或变造；
因上游抽取 `i_130` 将吊证置于六类宽前提下未拆出三类行为限定，本分量在结构化抽取核验层明确列为“条件待核”）。 -/
@[legal_model] def art82RevokeFullScope : LegalModel (List LicenseSanction) :=
  art82.literalModel
    "仅限违反种畜禽生产经营许可证规定生产经营或者转让、租借许可证且情节严重的，方并处吊销种畜禽生产经营许可证；伪造、变造、无证经营不凭本句触发吊证。"
    "对应第82条完整尾句原文映射。上游快照 i_130 缺失三类行为限定且将吊证归入六类宽前提，故本分量在结构化抽取层明确列为条件待核（无 `@[norm_projection]`）；业务分流由 `art82MeasuresRule` 与 `art82_revoke_iff` 独立证成。"
    [.revokeLicense]

@[legal_model] def art82RevokeFullMapping : LegalModel.EnumerationMapping art82RevokeFullScope :=
  art82RevokeFullScope.mapSingleExplicit "违反种畜禽生产经营许可证的规定生产经营或者转让、租借种畜禽生产经营许可证，情节严重的，并处吊销种畜禽生产经营许可证" [.revokeLicense]

/-- 第82条尾句吊证法定限定前提原文（仅限违证生产经营、转让或租借三类行为）。 -/
@[legal_auxiliary "第82条尾句吊证法定三类限定前提原文常量，供抽取范围校核引用"]
def art82RevokeExpectedCond : String :=
  "违反种畜禽生产经营许可证的规定生产经营或者转让、租借种畜禽生产经营许可证"

/-- 第82条尾句吊证法定后果原文（须叠加情节严重）。 -/
@[legal_auxiliary "第82条尾句情节严重吊证后果原文常量，供抽取范围校核引用"]
def art82RevokeExpectedAction : String :=
  "情节严重的，并处吊销种畜禽生产经营许可证"

/-- 第82条尾句吊证要件的抽取范围校核（fail-closed）：只有当抽取记录的前提精确限定于违证生产经营、
转让或租借三类行为（绝不接受包含无证、伪造、变造在内的六类宽条件），且行为后果明确包含“情节严重”与吊销许可证时，
方解码为 `[.revokeLicense]`；其余（含上游宽条件记录 `i_130`）均返回 `none`（条件待核）。 -/
@[legal_auxiliary "仅用于核验第82条吊证尾句抽取前提是否保留三类行为限定，拒绝把六类宽条件记录当作吊证通过证据"]
def art82RevokeExtractionDecode (prerequisites : List String) (actionText : String) :
    Option (List LicenseSanction) :=
  if prerequisites = [art82RevokeExpectedCond] ∧ actionText = art82RevokeExpectedAction then
    some art82RevokeFullScope.expected
  else none

/-- 验证第82条尾句吊证的三组业务对照输入：
1. 转让许可证 + 行为成立 + 情节严重 → 并处吊证；
2. 伪造许可证 + 行为成立 + 情节严重 → 触发收缴、停违、没收与罚款，但不凭尾句触发吊证；
3. 转让许可证 + 行为成立 + 情节不严重 → 触发停违、没收与罚款，但不触发吊证。 -/
theorem art82_revocation_three_cases (e : FactStatus) :
    (art82MeasuresRule.expected .transferLicense .established e .established).revokeLicense = .established ∧
    (art82MeasuresRule.expected .forgeLicense .established e .established).seizeForgedAltered = .established ∧
    (art82MeasuresRule.expected .forgeLicense .established e .established).orderStop = .established ∧
    (art82MeasuresRule.expected .forgeLicense .established e .established).confiscateStockAndProceeds = .established ∧
    (art82MeasuresRule.expected .forgeLicense .established e .established).fineDue = .established ∧
    (art82MeasuresRule.expected .forgeLicense .established e .established).revokeLicense = .negated ∧
    (art82MeasuresRule.expected .transferLicense .established e .negated).orderStop = .established ∧
    (art82MeasuresRule.expected .transferLicense .established e .negated).confiscateStockAndProceeds = .established ∧
    (art82MeasuresRule.expected .transferLicense .established e .negated).fineDue = .established ∧
    (art82MeasuresRule.expected .transferLicense .established e .negated).revokeLicense = .negated := by
  cases e <;> decide

/-- 验证宽条件抽取记录（含伪造等六类前提）不得作为第82条吊证尾句的通过证据，
仅明确限定三类行为且含情节严重要件的记录方可通过吊证解码。 -/
theorem art82_broad_condition_rejected_for_revocation :
    art82RevokeExtractionDecode
      ["违反本法规定，无种畜禽生产经营许可证或者违反种畜禽生产经营许可证规定生产经营，或者伪造、变造、转让、租借种畜禽生产经营许可证"]
      "责令停止违法行为，收缴伪造、变造的种畜禽生产经营许可证，没收种畜禽、商品代仔畜、雏禽和违法所得；违法所得在三万元以上的，并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三万元的，并处三千元以上三万元以下罚款；情节严重的，并处吊销种畜禽生产经营许可证" = none ∧
    art82RevokeExtractionDecode
      [art82RevokeExpectedCond]
      art82RevokeExpectedAction = some [.revokeLicense] ∧
    art82RevokeExtractionDecode
      [art82RevokeExpectedCond]
      "并处吊销种畜禽生产经营许可证" = none := by
  refine ⟨?_, ?_, ?_⟩
  · have hne :
        "违反本法规定，无种畜禽生产经营许可证或者违反种畜禽生产经营许可证规定生产经营，或者伪造、变造、转让、租借种畜禽生产经营许可证" ≠
          art82RevokeExpectedCond := by
      simp [art82RevokeExpectedCond]
    simp [art82RevokeExtractionDecode, hne]
  · simp [art82RevokeExtractionDecode, art82RevokeFullScope, LawSource.SourceText.literalModel,
      LegalModel.literal]
  · have hne : "并处吊销种畜禽生产经营许可证" ≠ art82RevokeExpectedAction := by
      simp [art82RevokeExpectedAction]
    simp [art82RevokeExtractionDecode, hne]

/-- 第85条销售种畜禽第一至四项违法双档处罚。 -/
@[legal_model, legal_non_action] inductive Art85SalePenaltyRule where
  | saleViolationSanction
  deriving DecidableEq, Repr

@[legal_model] def art85Scope : LegalModel (List Art85SalePenaltyRule) :=
  art85MeasuresRule.withExpected [.saleViolationSanction]
@[legal_model] def art85Mapping : LegalModel.EnumerationMapping art85Scope :=
  art85Scope.mapSingle "销售种畜禽有本法第三十一条第一项至第四项违法行为之一的，由县级以上地方人民政府农业农村主管部门和市场监督管理部门按照职责分工责令停止销售，没收违法销售的（种）畜禽和违法所得；违法所得在五万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五万元的，并处五千元以上五万元以下罚款；情节严重的，并处吊销种畜禽生产经营许可证或者营业执照"
@[norm_projection] def art85Projection : LegalModel.EnumerationProjection art85Scope :=
  art85Mapping.statement .penalty "县级以上地方人民政府农业农村主管部门和市场监督管理部门"
    (decode := art85Mapping.decodeExact
      "按照职责分工责令停止销售，没收违法销售的（种）畜禽和违法所得，并处罚款；情节严重的，并处吊销种畜禽生产经营许可证或者营业执照"
      "销售种畜禽有本法第三十一条第一项至第四项违法行为之一的，由县级以上地方人民政府农业农村主管部门和市场监督管理部门按照职责分工责令停止销售，没收违法销售的（种）畜禽和违法所得；违法所得在五万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五万元的，并处五千元以上五万元以下罚款；情节严重的，并处吊销种畜禽生产经营许可证或者营业执照")
    (prerequisites := ["销售种畜禽有本法第三十一条第一项至第四项违法行为之一"])
    (quantityConstraint := some "违法所得五万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五万元的，并处五千元以上五万元以下罚款")

end CnLaw.Semantics.AnimalHusbandry.BreedingLicense
