import CnLaw.Semantics.Economic.PostalLaw.Editions
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国邮政法》第八章 法律责任（第 67–83 条）

版本：2015-04-24 第二次修正，同日施行（`cn_05_006`）。
涵盖条文：第 67、68、69、70、71、72、73、74、75、76、77、78、79、80、81、82、83 条（共 17 条，全章覆盖）。

## 统一计量与建模口径
- 全部罚款数额采用**精确整数分**（`Nat`，1 万元 = `1000000` 分，5 千元 = `500000` 分），杜绝浮点误差；
- 按我国立法惯例，“以上”“以下”均含本数（如第 67 条普通档 `0..1000000` 分与情节严重档 `1000000..5000000` 分在 `1000000` 分处闭区间衔接）；
- 如实刻画第 75 条第 1 款**本法内零罚款**及第 75–78 条**邮政企业（无停业/吊证，仅处分责任人）与快递企业（可停业整顿乃至吊销许可证）的罚则不对称**，绝不自行添补原文不存在的罚款；
- 第 81 条第 1 款吊销许可证后“三年内”不得重新申请，采用 `CnLaw.Kernel.TimePeriod` 精确公历三年算历，严禁硬编码固定日数近似。
-/

namespace CnLaw.Semantics.Economic.PostalLaw.LegalLiability
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Semantics.Economic.PostalLaw

@[legal_auxiliary "公历日历期间计算使用的无节假日顺延常量日程"]
private def liabilityCalendarSchedule : DaySchedule := fun _ => .workday

/-- 统一行政处罚与处分结构化输出（全部金额以精确整数“分”计）。
用于多条文横向对比（如第 75 条与第 73 条罚款上限倒挂证明）。 -/
@[legal_model] structure SanctionProfile where
  /-- 是否责令改正。 -/
  orderRectification : Bool
  /-- 是否没收违法所得（或伪造专用品）。 -/
  confiscateIllegalGains : Bool
  /-- 罚款是否强制必处（`false` 表示“可以处”或不处以罚款）。 -/
  fineMandatory : Bool
  /-- 法定最低罚款额（分；无罚款或无下限时为 0）。 -/
  minFineFen : Nat
  /-- 法定最高罚款额（分；本法该款无罚款时为 0）。 -/
  maxFineFen : Nat
  /-- 对直接负责的主管人员和其他直接责任人员或从业人员给予处分。 -/
  disciplinarySanction : Bool
  /-- 可否责令停业整顿（仅限特定快递企业情形）。 -/
  maySuspendBusiness : Bool
  /-- 可否吊销快递业务经营许可证。 -/
  mayRevokeLicense : Bool
  /-- 是否强制必予吊销快递业务经营许可证（第 78 条）。 -/
  mandatoryRevokeLicense : Bool
  /-- 尚不构成犯罪时是否转致治安管理处罚。 -/
  publicSecurityPenalty : Bool
  deriving DecidableEq, Repr

/-- 第 67 条：邮政企业提供邮政普遍服务不符合邮政普遍服务标准的分级处罚。
`serious = false`（一般情形）：责令改正，可以处 1 万元以下罚款；
`serious = true`（情节严重）：责令改正，处 1 万–5 万元罚款，并对责任人员给予处分。 -/
@[legal_model] def art67UniversalServicePenalty : LegalModel (Bool → SanctionProfile) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 67) "1"
        "邮政企业提供邮政普遍服务不符合邮政普遍服务标准的，由邮政管理部门责令改正，可以处一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款；对直接负责的主管人员和其他直接责任人员给予处分。"
     methods := [.literal]
     conclusion := "一般情形可处 0–1000000 分罚款（裁量）；情节严重强制处 1000000–5000000 分罚款并给予责任人员处分。"
     scopeNote := "仅适用于邮政企业提供普遍服务不达标情形；罚款金额以分表示。"
     assumptions := ["布尔参数为真表示情节严重，为假表示一般情形。"] },
   fun serious =>
     if serious then
       ⟨true, false, true, 1000000, 5000000, true, false, false, false, false⟩
     else
       ⟨true, false, false, 0, 1000000, false, false, false, false, false⟩⟩

theorem art67_penalty_tiers :
    (art67UniversalServicePenalty.expected false).maxFineFen = 1000000 ∧
    (art67UniversalServicePenalty.expected false).fineMandatory = false ∧
    (art67UniversalServicePenalty.expected true).minFineFen = 1000000 ∧
    (art67UniversalServicePenalty.expected true).maxFineFen = 5000000 ∧
    (art67UniversalServicePenalty.expected true).disciplinarySanction = true := by
  decide

/-- 第 68 条：邮政企业未经批准停限办普遍服务/特殊服务或撤销普遍服务营业场所的分级处罚。 -/
@[legal_model] def art68UnauthorizedSuspensionOrClosurePenalty : LegalModel (Bool → SanctionProfile) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 68) "1"
        "邮政企业未经邮政管理部门批准，停止办理或者限制办理邮政普遍服务业务和特殊服务业务，或者撤销提供邮政普遍服务的邮政营业场所的，由邮政管理部门责令改正，可以处二万元以下的罚款；情节严重的，处二万元以上十万元以下的罚款；对直接负责的主管人员和其他直接责任人员给予处分。"
     methods := [.literal]
     conclusion := "一般情形可处 0–2000000 分罚款；情节严重强制处 2000000–10000000 分罚款并对责任人员给予处分。"
     scopeNote := "仅覆盖“未经批准”停限办普遍/特殊服务及撤销普遍服务网点，未覆盖第9条第3款非普遍服务网点未事先告知或第15条第3款临时补救缺漏。"
     assumptions := ["布尔参数为真表示情节严重，为假表示一般情形。"] },
   fun serious =>
     if serious then
       ⟨true, false, true, 2000000, 10000000, true, false, false, false, false⟩
     else
       ⟨true, false, false, 0, 2000000, false, false, false, false, false⟩⟩

theorem art68_strictly_heavier_than_art67 (serious : Bool) :
    (art67UniversalServicePenalty.expected serious).maxFineFen <
      (art68UnauthorizedSuspensionOrClosurePenalty.expected serious).maxFineFen := by
  cases serious <;> decide

/-- 第 69 条：违规使用带有邮政专用标志车船的处罚（企业经营性挪用/出租 vs. 从业人员一切非运递活动）。
`isEnterprise = true` 走第 1 款（没收违法所得 + 2 万/2 万–10 万罚款）；
`isEnterprise = false` 走第 2 款（从业人员由邮政企业责令改正并处分，无行政罚款）。 -/
@[legal_model] def art69MarkedVehiclePenalty : LegalModel (Bool → Bool → SanctionProfile) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 69) "1"
        "邮政企业利用带有邮政专用标志的车船从事邮件运递以外的经营性活动，或者以出租等方式允许其他单位或者个人使用带有邮政专用标志的车船的，由邮政管理部门责令改正，没收违法所得，可以并处二万元以下的罚款；情节严重的，并处二万元以上十万元以下的罚款；对直接负责的主管人员和其他直接责任人员给予处分。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 69) "2"
         "邮政企业从业人员利用带有邮政专用标志的车船从事邮件运递以外的活动的，由邮政企业责令改正，给予处分。", .relatedProvision, "第2款针对从业人员任何非运递活动（不限经营性），由企业内部责令改正并处分。"⟩]
     conclusion := "企业违背第28条第3款面临没收违法所得与最高 10000000 分罚款；从业人员从事任何非运递活动（含非经营性）仅由邮政企业内部责令改正并处分，不设行政罚款。"
     scopeNote := "第1款要求“经营性活动”或“出租等方式允许他人使用”；第2款面向从业人员且不以“经营性”为限。"
     assumptions := ["首参为真指第1款企业主体，为假指第2款从业人员；次参为真指情节严重。"] },
   fun isEnterprise serious =>
     if isEnterprise then
       if serious then
         ⟨true, true, true, 2000000, 10000000, true, false, false, false, false⟩
       else
         ⟨true, true, false, 0, 2000000, false, false, false, false, false⟩
     else
       ⟨true, false, false, 0, 0, true, false, false, false, false⟩⟩

theorem art69_employee_has_no_admin_fine (s : Bool) :
    (art69MarkedVehiclePenalty.expected false s).maxFineFen = 0 ∧
    (art69MarkedVehiclePenalty.expected false s).disciplinarySanction = true ∧
    (art69MarkedVehiclePenalty.expected true s).confiscateIllegalGains = true := by
  cases s <;> decide

/-- 第 70 条：邮政企业从业人员故意延误投递邮件的内部处分责任。 -/
@[legal_model] def art70IntentionalDelayPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 70) "1"
        "邮政企业从业人员故意延误投递邮件的，由邮政企业给予处分。"
     methods := [.literal]
     conclusion := "仅邮政企业从业人员主观故意延误投递邮件时，由邮政企业给予内部处分；过失延误或非邮政企业从业人员不落入本条。"
     scopeNote := "本条仅规定企业内部处分，不直接赋予邮政管理部门罚款权，亦未经第59条准用于快递企业从业人员。"
     externalFacts := ["邮政企业从业人员身份、是否故意延误投递邮件。"] },
   fun isPostalEmployee intentionalDelay => isPostalEmployee.and intentionalDelay⟩

theorem art70_requires_intent (e : FactStatus) :
    art70IntentionalDelayPenalty.expected e .negated = .negated := by
  cases e <;> decide

/-- 第 71 条：冒领、私自开拆、隐匿、毁弃或者非法检查他人邮件、快件（尚不构成犯罪 -> 治安管理处罚）。 -/
@[legal_model] def art71MailTamperingLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 71) "1"
        "冒领、私自开拆、隐匿、毁弃或者非法检查他人邮件、快件，尚不构成犯罪的，依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "实施五类侵害他人邮件或快件行为之一且尚不构成犯罪的，依法给予治安管理处罚；构成犯罪则转第82条追究刑事责任。"
     scopeNote := "本条保护对象同时覆盖邮件与快件，不限于邮政企业内部人员。"
     externalFacts := ["冒领、私自开拆、隐匿、毁弃、非法检查五类行为事实及是否构成犯罪。"] },
   fun fraudClaim openPrivately conceal destroy illegalInspect constitutesCrime =>
     let act := fraudClaim.or (openPrivately.or (conceal.or (destroy.or illegalInspect)))
     act.and constitutesCrime.not⟩

theorem art71_criminal_routes_out_of_public_security (a b c d e : FactStatus) :
    art71MailTamperingLiability.expected a b c d e .established = .negated := by
  simp [art71MailTamperingLiability, fs_and_negated, fs_not_negated]

/-- 第 72 条：无证经营快递、侵入专营信件、寄递国家机关公文及外商投资经营国内信件快递的处罚。
含两机关执法衔接说明（“邮政管理部门或者工商行政管理部门”——2018年机构改革后工商职能由市场监管部门承接，
实务须遵守《行政处罚法》第 29 条一事不再罚原则）。 -/
@[legal_model] def art72UnlicensedOrMonopolyPenalty :
    LegalModel (Bool → Bool → SanctionProfile) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 72) "1"
        "未取得快递业务经营许可经营快递业务，或者邮政企业以外的单位或者个人经营由邮政企业专营的信件寄递业务或者寄递国家机关公文的，由邮政管理部门或者工商行政管理部门责令改正，没收违法所得，并处五万元以上十万元以下的罚款；情节严重的，并处十万元以上二十万元以下的罚款；对快递企业，还可以责令停业整顿直至吊销其快递业务经营许可证。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 72) "2"
         "违反本法第五十一条第二款的规定，经营信件的国内快递业务的，依照前款规定处罚。", .relatedProvision, "外商投资经营国内信件快递业务适用同等罚则。"⟩]
     conclusion := "一般情形必处没收违法所得及 5000000–10000000 分罚款；情节严重必处 10000000–20000000 分罚款；若违法主体为快递企业，还可叠加责令停业整顿直至吊销许可证。"
     scopeNote := "执法机关条文沿用“工商行政管理部门”（2018年改革并入市场监督管理部门）；邮政管理部门与市场监管部门并列享有执法权时，对同一违法行为不得重复罚款（实践复核第687号待证职权衔接点）。"
     assumptions := ["首参为真指违法主体为持证快递企业（触发停业/吊证选项），次参为真指情节严重。"] },
   fun isExpressEnterprise serious =>
     if serious then
       ⟨true, true, true, 10000000, 20000000, false, isExpressEnterprise, isExpressEnterprise, false, false⟩
     else
       ⟨true, true, true, 5000000, 10000000, false, isExpressEnterprise, isExpressEnterprise, false, false⟩⟩

theorem art72_highest_fine_bounds (e : Bool) :
    (art72UnlicensedOrMonopolyPenalty.expected e false).minFineFen = 5000000 ∧
    (art72UnlicensedOrMonopolyPenalty.expected e false).maxFineFen = 10000000 ∧
    (art72UnlicensedOrMonopolyPenalty.expected e true).minFineFen = 10000000 ∧
    (art72UnlicensedOrMonopolyPenalty.expected e true).maxFineFen = 20000000 := by
  cases e <;> decide

/-- 第 73 条明列的四类快递企业合规违法行为。 -/
@[legal_model, legal_non_action] inductive ExpressViolationKind where
  | unfiledBranchMergerDivision
  | unmarkedLetterEnvelope
  | lettersPackedAsParcel
  | improperBusinessCessation
  deriving DecidableEq, Repr

@[legal_model] def expressViolationKinds : LegalModel (List ExpressViolationKind) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 73) "1"
        "快递企业有下列行为之一的，由邮政管理部门责令改正，可以处一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款，并可以责令停业整顿："
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 73) "1.1" "（一）设立分支机构、合并、分立，未向邮政管理部门备案的；", .relatedProvision, "对应第54条。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 73) "1.2" "（二）未在信件封套的显著位置标注信件字样的；", .relatedProvision, "对应第56条第1款。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 73) "1.3" "（三）将信件打包后作为包裹寄递的；", .relatedProvision, "对应第56条第2款。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 73) "1.4" "（四）停止经营快递业务，未书面告知邮政管理部门并交回快递业务经营许可证，或者未按照国务院邮政管理部门的规定妥善处理尚未投递的快件的。", .relatedProvision, "对应第58条。"⟩]
     conclusion := "第73条四项分别对应第54、56、58条快递企业管理义务，不含吊销许可证罚种。"
     scopeNote := "第4项任一退出义务缺失（未书面告知并交回许可证，或未妥善处理未投递快件）均触发本条。" },
   [.unfiledBranchMergerDivision, .unmarkedLetterEnvelope,
    .lettersPackedAsParcel, .improperBusinessCessation]⟩

@[legal_model] def expressViolationKindTerms :
    LegalModel.EnumerationMapping expressViolationKinds :=
  { entries := [
      ("未向邮政管理部门备案", [.unfiledBranchMergerDivision]),
      ("标注信件字样", [.unmarkedLetterEnvelope]),
      ("将信件打包后作为包裹寄递", [.lettersPackedAsParcel]),
      ("停止经营快递业务", [.improperBusinessCessation])] }

@[legal_model] def art73ExpressCompliancePenalty :
    LegalModel (ExpressViolationKind → Bool → SanctionProfile) :=
  ⟨{ source := expressViolationKinds.reading.source
     methods := [.literal]
     supporting := expressViolationKinds.reading.supporting
     conclusion := "四类行为适用统一阶梯：一般情形责令改正并可处 0–1000000 分罚款；情节严重必处 1000000–5000000 分罚款并可责令停业整顿（无吊销许可证授权）。"
     scopeNote := "仅适用于快递企业；本条即使情节严重亦不授权吊销快递业务经营许可证。" },
   fun _ serious =>
     if serious then
       ⟨true, false, true, 1000000, 5000000, false, true, false, false, false⟩
     else
       ⟨true, false, false, 0, 1000000, false, false, false, false, false⟩⟩

theorem art73_never_revokes_license (k : ExpressViolationKind) (s : Bool) :
    (art73ExpressCompliancePenalty.expected k s).mayRevokeLicense = false ∧
    (art73ExpressCompliancePenalty.expected k true).maxFineFen = 5000000 := by
  cases k <;> cases s <;> decide

/-- 第 74 条：未按规定明示资费标准或其他价格违法行为，转由政府价格主管部门依《价格法》处罚。 -/
@[legal_model] def art74PriceViolationRouting :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 74) "1"
        "邮政企业、快递企业未按照规定向用户明示其业务资费标准，或者有其他价格违法行为的，由政府价格主管部门依照《中华人民共和国价格法》的规定处罚。"
     methods := [.literal]
     conclusion := "邮政企业或快递企业未按规定明示资费标准，或者实施其他价格违法行为的，移交政府价格主管部门依《价格法》处罚（不由邮政管理部门直接设罚）。"
     scopeNote := "2018年机构改革后价格监督检查职能并入市场监督管理部门；具体罚款幅度须依《价格法》另核。"
     externalFacts := ["邮政或快递企业身份、未明示资费标准事实、其他价格违法事实。"] },
   fun isPostalOrExpress failedTariffDisplay otherPriceViolation =>
     isPostalOrExpress.and (failedTariffDisplay.or otherPriceViolation)⟩

theorem art74_routes_to_price_law_iff (e d o : FactStatus) :
    art74PriceViolationRouting.expected e d o = .established ↔
      e = .established ∧ (d = .established ∨ o = .established) := by
  simp [art74PriceViolationRouting, fs_and_established, fs_or_established]

/-- 第 75 条第 1 款：不建立/不执行收件验视制度或违规收寄禁限寄物品的罚则（邮政企业 vs. 快递企业）。
**反隐藏冲突忠实建模**：本条第 1 款对邮政企业和快递企业均**未规定任何罚款数额**（`maxFineFen = 0`），
且邮政企业仅对责任人员给予处分，而快递企业可被责令停业整顿直至吊销许可证。
外部配套提示：2015年《反恐怖主义法》第85条另就涉恐安检验视补充了 10万–50万元罚款，但《邮政法》文本本身仍为零罚款。 -/
@[legal_model] def art75InspectionContrabandEnterprisePenalty :
    LegalModel (Bool → SanctionProfile) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 75) "1"
        "邮政企业、快递企业不建立或者不执行收件验视制度，或者违反法律、行政法规以及国务院和国务院有关部门关于禁止寄递或者限制寄递物品的规定收寄邮件、快件的，对邮政企业直接负责的主管人员和其他直接责任人员给予处分；对快递企业，邮政管理部门可以责令停业整顿直至吊销其快递业务经营许可证。"
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 75) "2"
         "用户在邮件、快件中夹带禁止寄递或者限制寄递的物品，尚不构成犯罪的，依法给予治安管理处罚。", .relatedProvision, "用户夹带违禁品非犯罪情形给治安处罚。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 75) "3"
         "有前两款规定的违法行为，造成人身伤害或者财产损失的，依法承担赔偿责任。", .relatedProvision, "致损民事赔偿责任。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 75) "4"
         "邮政企业、快递企业经营国际寄递业务，以及用户交寄国际邮递物品，违反《中华人民共和国海关法》及其他有关法律、行政法规的规定的，依照有关法律、行政法规的规定处罚。", .relatedProvision, "国际寄递涉海关违法转依相关法律法规处罚。"⟩]
     conclusion := "就《邮政法》第75条第1款本身而言：不建立/不执行验视或收寄禁限寄物品均不附带行政罚款（maxFineFen = 0）；对邮政企业仅处分责任人员（无停业或吊证），对快递企业可责令停业整顿直至吊销许可证。"
     scopeNote := "绝不擅自把《反恐怖主义法》第85条罚款并入本条；跨法补充关系在映射文档与 CrossArticleAnalysis 中如实交代。第2–4款另见 `art75UserAndCivilLiability`。"
     assumptions := ["参数 `isExpress = false` 指邮政企业，`true` 指快递企业。"] },
   fun isExpress =>
     if isExpress then
       ⟨false, false, false, 0, 0, false, true, true, false, false⟩
     else
       ⟨false, false, false, 0, 0, true, false, false, false, false⟩⟩

@[legal_model] def art75UserAndCivilLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 75) "2"
        "用户在邮件、快件中夹带禁止寄递或者限制寄递的物品，尚不构成犯罪的，依法给予治安管理处罚。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 75) "3"
         "有前两款规定的违法行为，造成人身伤害或者财产损失的，依法承担赔偿责任。", .relatedProvision, "前两款违法致人身伤害或财产损失触发民事赔偿。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 75) "4"
         "邮政企业、快递企业经营国际寄递业务，以及用户交寄国际邮递物品，违反《中华人民共和国海关法》及其他有关法律、行政法规的规定的，依照有关法律、行政法规的规定处罚。", .relatedProvision, "国际寄递违反海关法等转致处罚。"⟩]
     conclusion := "第一分量核验用户夹带禁限寄物品（尚不构成犯罪）之治安处罚触发；第二分量核验前两款违法造成人身伤害或财产损失之民事赔偿触发；第三分量核验国际寄递违反海关法等之转致触发。"
     scopeNote := "具体民事赔偿额与海关处罚幅度分别依民法典与海关法核定。"
     externalFacts := ["用户夹带事实、是否构成犯罪、存在前两款违法行为、造成人身伤害或财产损失、国际寄递违反海关法事实。"] },
   fun userSmuggled isCrime hasP1OrP2Breach causedHarm intlCustomsBreach =>
     (userSmuggled.and isCrime.not,
      hasP1OrP2Breach.and causedHarm,
      intlCustomsBreach)⟩

theorem art75_zero_fine_and_subject_asymmetry :
    (art75InspectionContrabandEnterprisePenalty.expected false).maxFineFen = 0 ∧
    (art75InspectionContrabandEnterprisePenalty.expected true).maxFineFen = 0 ∧
    (art75InspectionContrabandEnterprisePenalty.expected false).mayRevokeLicense = false ∧
    (art75InspectionContrabandEnterprisePenalty.expected true).mayRevokeLicense = true := by
  decide

/-- 第 76 条：违法提供用户使用邮政/快递服务信息（尚不构成犯罪）的企业与从业人员分层处罚。
- `subjectKind = 0`：邮政企业（1 万–5 万罚款 + 没收违法所得 + 责任人处分）；
- `subjectKind = 1`：快递企业（1 万–5 万罚款 + 没收违法所得 + 可停业整顿直至吊证）；
- 其他值（如 `2`）：邮政/快递从业人员（5 千–1 万罚款 + 没收违法所得）。 -/
@[legal_model] def art76UserInfoLeakPenalty : LegalModel (Nat → SanctionProfile) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 76) "1"
        "邮政企业、快递企业违法提供用户使用邮政服务或者快递服务的信息，尚不构成犯罪的，由邮政管理部门责令改正，没收违法所得，并处一万元以上五万元以下的罚款；对邮政企业直接负责的主管人员和其他直接责任人员给予处分；对快递企业，邮政管理部门还可以责令停业整顿直至吊销其快递业务经营许可证。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 76) "2"
         "邮政企业、快递企业从业人员有前款规定的违法行为，尚不构成犯罪的，由邮政管理部门责令改正，没收违法所得，并处五千元以上一万元以下的罚款。", .relatedProvision, "从业人员个人违法提供用户信息处 5000–10000 元罚款。"⟩]
     conclusion := "企业违法提供用户信息必处 1000000–5000000 分罚款并没收违法所得（邮政企业叠加责任人处分，快递企业可停业/吊证）；从业人员必处 500000–1000000 分罚款并没收违法所得。"
     scopeNote := "均以尚不构成犯罪为前提；构成侵犯公民个人信息罪等转第82条。"
     assumptions := ["`0` 为邮政企业，`1` 为快递企业，`≥ 2` 为从业人员。"] },
   fun subjectKind =>
     match subjectKind with
     | 0 => ⟨true, true, true, 1000000, 5000000, true, false, false, false, false⟩
     | 1 => ⟨true, true, true, 1000000, 5000000, false, true, true, false, false⟩
     | _ => ⟨true, true, true, 500000, 1000000, false, false, false, false, false⟩⟩

theorem art76_enterprise_vs_employee_bounds :
    (art76UserInfoLeakPenalty.expected 2).maxFineFen = (art76UserInfoLeakPenalty.expected 0).minFineFen ∧
    (art76UserInfoLeakPenalty.expected 0).mayRevokeLicense = false ∧
    (art76UserInfoLeakPenalty.expected 1).mayRevokeLicense = true := by
  decide

/-- 第 77 条：邮政企业、快递企业拒绝、阻碍依法实施监督检查（尚不构成犯罪）。 -/
@[legal_model] def art77ObstructionPenalty : LegalModel (Bool → SanctionProfile) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 77) "1"
        "邮政企业、快递企业拒绝、阻碍依法实施的监督检查，尚不构成犯罪的，依法给予治安管理处罚；对快递企业，邮政管理部门还可以责令停业整顿直至吊销其快递业务经营许可证。"
     methods := [.literal]
     conclusion := "邮政企业或快递企业拒绝、阻碍依法监督检查且尚不构成犯罪的，依法给予治安管理处罚；对快递企业还可责令停业整顿直至吊销许可证。"
     scopeNote := "前提须为第63条所称“依法实施的监督检查”；参数 `true` 指快递企业，`false` 指邮政企业。" },
   fun isExpress =>
     ⟨false, false, false, 0, 0, false, isExpress, isExpress, false, true⟩⟩

theorem art77_asymmetry :
    (art77ObstructionPenalty.expected false).publicSecurityPenalty = true ∧
    (art77ObstructionPenalty.expected false).mayRevokeLicense = false ∧
    (art77ObstructionPenalty.expected true).mayRevokeLicense = true := by
  decide

/-- 第 78 条：经营活动中有危害国家安全行为（对快递企业**强制**吊销许可证，区别于第 72/75/76/77 条之“可以”）。 -/
@[legal_model] def art78NationalSecurityPenalty : LegalModel (Bool → SanctionProfile) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 78) "1"
        "邮政企业及其从业人员、快递企业及其从业人员在经营活动中有危害国家安全行为的，依法追究法律责任；对快递企业，并由邮政管理部门吊销其快递业务经营许可证。"
     methods := [.literal]
     conclusion := "经营活动中有危害国家安全行为的依法追究法律责任；对快递企业为强制吊销许可证（“并由…吊销”，无裁量余地）。"
     scopeNote := "参数 `true` 指快递企业，`false` 指邮政企业；一般刑事或行政法律责任另依国家安全法、刑法等核定。" },
   fun isExpress =>
     ⟨false, false, false, 0, 0, false, false, isExpress, isExpress, false⟩⟩

theorem art78_mandatory_revocation_for_express :
    (art78NationalSecurityPenalty.expected true).mandatoryRevokeLicense = true ∧
    (art78NationalSecurityPenalty.expected false).mandatoryRevokeLicense = false := by
  decide

/-- 第 79 条：冒用邮政企业名义/邮政专用标志，或伪造/倒卖伪造邮政专用品（呼应第 38 条第 4–5 项）。 -/
@[legal_model] def art79ImpersonationOrForgeryPenalty : LegalModel SanctionProfile :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 79) "1"
        "冒用邮政企业名义或者邮政专用标志，或者伪造邮政专用品或者倒卖伪造的邮政专用品的，由邮政管理部门责令改正，没收伪造的邮政专用品以及违法所得，并处一万元以上五万元以下的罚款。"
     methods := [.literal]
     conclusion := "责令改正，没收伪造邮政专用品及违法所得，并强制处 1000000–5000000 分罚款。"
     scopeNote := "严格对应第38条第4、5项；不覆盖第38条第2项（阻碍投递）及第41条第3款后段（擅自仿印邮票图案）。" },
   ⟨true, true, true, 1000000, 5000000, false, false, false, false, false⟩⟩

theorem art79_fine_range :
    art79ImpersonationOrForgeryPenalty.expected.minFineFen = 1000000 ∧
    art79ImpersonationOrForgeryPenalty.expected.maxFineFen = 5000000 ∧
    art79ImpersonationOrForgeryPenalty.expected.confiscateIllegalGains = true := by
  decide

/-- 第 80 条明列的四类治安管理处罚违法行为（尚不构成犯罪）。 -/
@[legal_model, legal_non_action] inductive PublicSecurityOffense where
  | damageOrStealFacility
  | forgeOrResellPostageVoucher
  | disruptPostalOrExpressOutlet
  | interceptOrBoardMailOrExpressVehicle
  deriving DecidableEq, Repr

@[legal_model] def art80PublicSecurityOffenses : LegalModel (List PublicSecurityOffense) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 80) "1"
        "有下列行为之一，尚不构成犯罪的，依法给予治安管理处罚："
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 80) "1.1" "（一）盗窃、损毁邮政设施或者影响邮政设施正常使用的；", .relatedProvision, "对应第13条第2款。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 80) "1.2" "（二）伪造邮资凭证或者倒卖伪造的邮资凭证的；", .relatedProvision, "仅对应第41条第3款前段，不含“擅自仿印邮票和邮资图案”。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 80) "1.3" "（三）扰乱邮政营业场所、快递企业营业场所正常秩序的；", .relatedProvision, "对应第38条第1项并扩及快递企业营业场所。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 80) "1.4" "（四）非法拦截、强登、扒乘运送邮件、快件的车辆的。", .relatedProvision, "对应第38条第3项并扩及运送快件车辆。"⟩]
     conclusion := "第80条封闭列举四类转致治安管理处罚的行为；未收录第38条第2项（阻碍邮政从业人员投递邮件）及第41条第3款后段（擅自仿印邮票和邮资图案）。"
     scopeNote := "跨条禁令—罚则对应缺口在 `CrossArticleAnalysis` 中独立证成。" },
   [.damageOrStealFacility, .forgeOrResellPostageVoucher,
    .disruptPostalOrExpressOutlet, .interceptOrBoardMailOrExpressVehicle]⟩

@[legal_model] def art80PublicSecurityOffenseTerms :
    LegalModel.EnumerationMapping art80PublicSecurityOffenses :=
  { entries := [
      ("盗窃、损毁邮政设施或者影响邮政设施正常使用的", [.damageOrStealFacility]),
      ("伪造邮资凭证或者倒卖伪造的邮资凭证的", [.forgeOrResellPostageVoucher]),
      ("扰乱邮政营业场所、快递企业营业场所正常秩序的", [.disruptPostalOrExpressOutlet]),
      ("非法拦截、强登、扒乘运送邮件、快件的车辆的", [.interceptOrBoardMailOrExpressVehicle])] }

theorem art80_offenses_complete (o : PublicSecurityOffense) :
    o ∈ art80PublicSecurityOffenses.expected := by
  cases o <;> decide

/-! ### 第 81 条：吊销许可证后精确公历三年禁申期（`TimePeriod`）及变更/注销登记 -/

/-- 第 81 条第 1–2 款核验输入。 -/
@[legal_model] structure RevocationBarInput where
  /-- 是否因违反本法规定被吊销快递业务经营许可证。 -/
  revokedForPostalLawViolation : FactStatus
  /-- 许可证被吊销之日（公历日期）。 -/
  revocationDate : Ymd
  /-- 重新申请经营快递业务之日（公历日期）。 -/
  reapplyDate : Ymd
  /-- 被吊销许可证后是否已依法办理变更登记或注销登记。 -/
  changeOrDeregistrationFiled : FactStatus

/-- 输出 `(重新申请是否落入三年禁申期内, 变更/注销登记义务是否履行)`。 -/
@[legal_model] def art81RevocationBarAndDeregistration :
    LegalModel (RevocationBarInput → TimeOutcome (FactStatus × FactStatus)) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 81) "1"
        "违反本法规定被吊销快递业务经营许可证的，自快递业务经营许可证被吊销之日起三年内，不得申请经营快递业务。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 81) "2"
         "快递企业被吊销快递业务经营许可证的，应当依法向工商行政管理部门办理变更登记或者注销登记。", .relatedProvision, "第2款变更或注销登记义务（“工商行政管理部门”2018年后由市场监督管理部门依《市场主体登记管理条例》承接）。"⟩]
     conclusion := "因违反本法被吊销许可证的，自吊销之日起公历三年内（含满三年当日）不得申请经营快递业务，满三年次日起解除本条禁申；同时须依法办理市场主体变更或注销登记。"
     scopeNote := "公历三年采用 `CnLaw.TimePeriod.computePeriodEnd` 精确算历（跨闰年为 1096 天，2 月 29 日截断至平年 2 月 28 日），严禁以 1095 天近似。"
     externalFacts := ["是否因违反本法被吊销、吊销日期、重新申请日期、是否已向市场监督管理部门办理变更或注销登记。"] },
   fun x =>
     if !x.revocationDate.valid || !x.reapplyDate.valid then .unknown .invalidDate
     else if x.reapplyDate.lt x.revocationDate then .unknown .chronologyViolation
     else
       match computePeriodEnd x.revocationDate (.years 3) .excludeStartDay .noRollover liabilityCalendarSchedule with
       | .unknown r => .unknown r
       | .determined barEnd =>
         let withinThreeYears := FactStatus.ofBool (x.reapplyDate.le barEnd)
         .determined (x.revokedForPostalLawViolation.and withinThreeYears,
                      x.revokedForPostalLawViolation.not.or x.changeOrDeregistrationFiled)⟩

/-- 第 81 条闰年三年精确边界定理：
2023-03-01 被吊销，跨 2024 闰年的公历三年届满日为 2026-03-01（共 1096 日）：
2026-02-28（第 1095 日）与 2026-03-01 均在禁申期内，2026-03-02 起解除禁申；
2024-02-29 被吊销，平年对应日截断为 2027-02-28，2027-03-01 起解除禁申。 -/
theorem art81_three_year_leap_and_clamping_edges :
    (art81RevocationBarAndDeregistration.expected ⟨.established, ⟨2023, 3, 1⟩, ⟨2026, 2, 28⟩, .established⟩).map Prod.fst =
      .determined .established ∧
    (art81RevocationBarAndDeregistration.expected ⟨.established, ⟨2023, 3, 1⟩, ⟨2026, 3, 1⟩, .established⟩).map Prod.fst =
      .determined .established ∧
    (art81RevocationBarAndDeregistration.expected ⟨.established, ⟨2023, 3, 1⟩, ⟨2026, 3, 2⟩, .established⟩).map Prod.fst =
      .determined .negated ∧
    (art81RevocationBarAndDeregistration.expected ⟨.established, ⟨2024, 2, 29⟩, ⟨2027, 2, 28⟩, .established⟩).map Prod.fst =
      .determined .established ∧
    (art81RevocationBarAndDeregistration.expected ⟨.established, ⟨2024, 2, 29⟩, ⟨2027, 3, 1⟩, .established⟩).map Prod.fst =
      .determined .negated := by
  decide

/-- 第 82 条：违反本法规定，构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art82CriminalReservation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 82) "1"
        "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定且达到刑法犯罪构成要件的，依法追究刑事责任。"
     scopeNote := "具体罪名与量刑标准由《中华人民共和国刑法》另行核定。"
     externalFacts := ["违反本法规定事实、是否符合刑法犯罪构成。"] },
   fun violatedPostalLaw constitutesCrime => violatedPostalLaw.and constitutesCrime⟩

theorem art82_criminal_iff (v c : FactStatus) :
    art82CriminalReservation.expected v c = .established ↔
      v = .established ∧ c = .established := by
  simp [art82CriminalReservation, fs_and_established]

/-- 第 83 条：邮政管理部门工作人员滥用职权、玩忽职守、徇私舞弊的刑责/处分二元分流。 -/
@[legal_model] def art83RegulatorMisconductLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 83) "1"
        "邮政管理部门工作人员在监督管理工作中滥用职权、玩忽职守、徇私舞弊，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"
     methods := [.literal]
     conclusion := "邮政管理部门工作人员在监管中实施三类渎职行为之一：构成犯罪走第一分量追究刑责，尚不构成犯罪走第二分量给予行政处分。"
     scopeNote := "两分支以是否构成犯罪严格互斥。"
     externalFacts := ["邮政管理部门工作人员监管履职身份、滥用职权/玩忽职守/徇私舞弊事实及是否构成犯罪。"] },
   fun isStaffInSupervision abusePower dereliction favoritism constitutesCrime =>
     let misconduct := isStaffInSupervision.and (abusePower.or (dereliction.or favoritism))
     (misconduct.and constitutesCrime, misconduct.and constitutesCrime.not)⟩

theorem art83_branches_exclusive (s a d f c : FactStatus)
    (h : (art83RegulatorMisconductLiability.expected s a d f c).1 = .established) :
    (art83RegulatorMisconductLiability.expected s a d f c).2 = .negated := by
  simp only [art83RegulatorMisconductLiability, fs_and_established] at h
  simp [art83RegulatorMisconductLiability, h.2, fs_and_negated, fs_not_negated]

/-! ## 三态否定与完整刻画补充定理 -/

theorem art70_intentional_delay_tristate_iff (e d : FactStatus) :
    (art70IntentionalDelayPenalty.expected e d = .established ↔
      e = .established ∧ d = .established) ∧
    (art70IntentionalDelayPenalty.expected e d = .negated ↔
      e = .negated ∨ d = .negated) := by
  simp [art70IntentionalDelayPenalty, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art71_mail_tampering_tristate_iff (a b c d e cr : FactStatus) :
    (art71MailTamperingLiability.expected a b c d e cr = .established ↔
      (a = .established ∨ b = .established ∨ c = .established ∨
       d = .established ∨ e = .established) ∧ cr = .negated) ∧
    (art71MailTamperingLiability.expected a b c d e cr = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated ∧
       d = .negated ∧ e = .negated) ∨ cr = .established) := by
  simp [art71MailTamperingLiability, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem art74_routes_to_price_law_negated_iff (e d o : FactStatus) :
    art74PriceViolationRouting.expected e d o = .negated ↔
      e = .negated ∨ (d = .negated ∧ o = .negated) := by
  simp [art74PriceViolationRouting, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art75_user_and_civil_liability_tristate_iff (u cr b h intl : FactStatus) :
    ((art75UserAndCivilLiability.expected u cr b h intl).1 = .established ↔
      u = .established ∧ cr = .negated) ∧
    ((art75UserAndCivilLiability.expected u cr b h intl).1 = .negated ↔
      u = .negated ∨ cr = .established) ∧
    ((art75UserAndCivilLiability.expected u cr b h intl).2.1 = .established ↔
      b = .established ∧ h = .established) ∧
    ((art75UserAndCivilLiability.expected u cr b h intl).2.1 = .negated ↔
      b = .negated ∨ h = .negated) ∧
    (art75UserAndCivilLiability.expected u cr b h intl).2.2 = intl := by
  simp [art75UserAndCivilLiability, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem art82_criminal_negated_iff (v c : FactStatus) :
    art82CriminalReservation.expected v c = .negated ↔
      v = .negated ∨ c = .negated := by
  simp [art82CriminalReservation, FactStatus.and_eq_negated_iff]

theorem art83_regulator_misconduct_tristate_iff (s a d f c : FactStatus) :
    ((art83RegulatorMisconductLiability.expected s a d f c).1 = .established ↔
      s = .established ∧ (a = .established ∨ d = .established ∨ f = .established) ∧
      c = .established) ∧
    ((art83RegulatorMisconductLiability.expected s a d f c).1 = .negated ↔
      s = .negated ∨ (a = .negated ∧ d = .negated ∧ f = .negated) ∨ c = .negated) ∧
    ((art83RegulatorMisconductLiability.expected s a d f c).2 = .established ↔
      s = .established ∧ (a = .established ∨ d = .established ∨ f = .established) ∧
      c = .negated) ∧
    ((art83RegulatorMisconductLiability.expected s a d f c).2 = .negated ↔
      s = .negated ∨ (a = .negated ∧ d = .negated ∧ f = .negated) ∨ c = .established) := by
  simp [art83RegulatorMisconductLiability, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

end CnLaw.Semantics.Economic.PostalLaw.LegalLiability
