import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国契税法》第1条、第2条、第3条第2、3款、第6条第2款、
第7条、第8条 · 纳税人、征税范围、税率确定程序、免减征授权与补缴

2020-08-11 通过，2021-09-01 施行（第16条）。全国目录按施行日定位
cn_05_058。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S058）。

本专题只核纳税人三要件、转移土地房屋权属的征税范围与土地承包经营权
和土地经营权转移的排除、具体适用税率的提出决定备案程序与差别税率
授权、国务院其他免减情形的授权与备案、省级决定免减征的两类情形及
其具体办法程序，以及改变用途等不再属于免减征情形时补缴已免减税款。
第3条第1款税率幅度、第4条计税依据、第5条应纳税额、第6条第1款
六类免征已有既有模块登记（DeedTaxRateBand），第9至12条纳税义务
发生时间、登记查验与登记前退税已有既有专题登记
（DeedTaxRegistration），本专题不重证。程序各环节是否已履行、
情形是否符合均作为外部核定事实三态输入，未定不推定为已履行或
未履行。
-/

namespace CnLaw.Semantics.Economic.Taxation.DeedTaxScopeAndRelief
open CnLaw CnLaw.Organization

/-- 纳税人（第1条）：在境内转移土地、房屋权属，承受的单位和个人为
纳税人。三要件以强克莱尼逻辑组合：任一要件被否定即不成立，
无被否定而有未定则未定，不把未定当作不成立。 -/
@[legal_model] def taxpayerStatus :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2021-09-01", 1, "1"⟩,
        "在中华人民共和国境内转移土地、房屋权属，承受的单位和个人为契税的纳税人，应当依照本法规定缴纳契税。"⟩
     methods := [.literal]
     conclusion := "纳税人须同时满足在境内转移土地房屋权属、属于本法规定的转移行为且为承受方。"
     scopeNote := "转移行为是否属于第2条征税范围另按征税范围模型核定；境内与承受方的事实认定由外部核定。"
     externalFacts := ["转移是否在中华人民共和国境内",
       "是否属于转移土地、房屋权属的行为", "是否为承受土地、房屋权属的单位或个人"] },
   fun inChina transfer recipient =>
     (inChina.and transfer).and recipient⟩

theorem taxpayer_iff (a b c : FactStatus) :
    taxpayerStatus.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem taxpayer_undetermined_propagates :
    taxpayerStatus.expected .established .established .undetermined =
        .undetermined ∧
      taxpayerStatus.expected .undetermined .established .established =
        .undetermined ∧
      taxpayerStatus.expected .established .undetermined .established =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem taxpayer_negated_of_recipient_negated (a b : FactStatus) :
    taxpayerStatus.expected a b .negated = .negated := by
  cases a <;> cases b <;> rfl

/-- 征税范围（第2条）：第1款列举的土地使用权出让、土地使用权转让
（包括出售、赠与、互换）、房屋买卖、赠与、互换，以及第3款作价
投资（入股）、偿还债务、划转、奖励等方式转移，应当征收契税；
土地使用权转让不包括土地承包经营权和土地经营权的转移，该类转移
被排除且恒定覆盖。未定只在可能影响结果时传播：无已成立的列举
或等方式行为、排除情形未成立而归类未定时征税范围未定，不把未定
当作不征税；排除情形已成立时恒不征税。 -/
@[legal_model] def taxableTransfer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2021-09-01", 2, "1"⟩,
        "本法所称转移土地、房屋权属，是指下列行为："⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_058", "2021-09-01", 2, "2"⟩,
          "前款第二项土地使用权转让，不包括土地承包经营权和土地经营权的转移。"⟩,
         .relatedProvision, "土地承包经营权和土地经营权的转移不属于土地使用权转让。"⟩,
        ⟨⟨⟨.registered "cn_05_058", "2021-09-01", 2, "3"⟩,
          "以作价投资（入股）、偿还债务、划转、奖励等方式转移土地、房屋权属的，应当依照本法规定征收契税。"⟩,
         .relatedProvision, "作价投资入股、偿还债务、划转、奖励等方式转移权属应当征收契税。"⟩]
     methods := [.literal]
     conclusion := "列举行为或者作价投资等方式转移属于征税范围；土地承包经营权和土地经营权转移被排除。"
     scopeNote := "第1款三项列举的具体行为归类与第3款「等方式」的范围由外部核定；未定只在可能影响结果时传播，排除情形已成立时恒不征税。第2条第2款除外条款原文只限于「前款第二项土地使用权转让」，本模型把该排除同样适用到第2条第3款作价投资等方式转移，属解释取舍，待法学复核。"
     externalFacts := ["是否属于第1款列举的转移行为",
       "是否属于作价投资等方式转移",
       "是否为土地承包经营权或者土地经营权的转移"] },
   fun listed otherMode excludedRights =>
     (listed.or otherMode).and excludedRights.not⟩

theorem taxableTransfer_iff (listed otherMode excluded : FactStatus) :
    taxableTransfer.expected listed otherMode excluded = .established ↔
      (listed = .established ∨ otherMode = .established) ∧
        excluded = .negated := by
  cases listed <;> cases otherMode <;> cases excluded <;> decide

theorem taxableTransfer_excluded_negated (listed otherMode : FactStatus) :
    taxableTransfer.expected listed otherMode .established = .negated := by
  cases listed <;> cases otherMode <;> rfl

theorem taxableTransfer_undetermined_propagates :
    taxableTransfer.expected .established .negated .undetermined =
        .undetermined ∧
      taxableTransfer.expected .undetermined .negated .negated =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 税率确定程序的结果（第3条第2款）：具体适用税率是否已经提出并
决定，以及决定后是否欠缺向全国人大常委会或国务院的备案。 -/
@[legal_model] structure RateProcedureResult where
  rateDecided : FactStatus
  filingGap : FactStatus

/-- 具体适用税率确定程序（第3条第2款）：由省级人民政府在税率幅度内
提出，报同级人大常委会决定，并报全国人大常委会和国务院备案。
提出与决定均成立才算税率已确定；已决定而任一备案被否定时存在
备案缺口，备案未定时缺口未定。备案缺口不推定税率决定无效，
其效力后果不在本条内。 -/
@[legal_model] def rateProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      RateProcedureResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2021-09-01", 3, "2"⟩,
        "契税的具体适用税率，由省、自治区、直辖市人民政府在前款规定的税率幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"⟩
     methods := [.literal]
     conclusion := "具体适用税率经省级人民政府提出、同级人大常委会决定后确定，并须报全国人大常委会和国务院备案。"
     scopeNote := "所提税率是否落在百分之三至百分之五幅度内按第3条第1款既有模块另核；欠缺备案的效力后果不在本条内，不推定决定无效。"
     externalFacts := ["省级人民政府是否已在幅度内提出具体适用税率",
       "同级人大常委会是否已决定", "是否已报全国人大常委会备案",
       "是否已报国务院备案"] },
   fun proposed decided filedN filedS =>
     ⟨proposed.and decided,
       decided.and (filedN.and filedS).not⟩⟩

theorem rateProcedure_decided_iff
    (proposed decided filedN filedS : FactStatus) :
    (rateProcedure.expected proposed decided filedN filedS).rateDecided =
        .established ↔
      proposed = .established ∧ decided = .established := by
  cases proposed <;> cases decided <;> cases filedN <;> cases filedS <;>
    decide

theorem rateProcedure_filingGap_iff
    (proposed decided filedN filedS : FactStatus) :
    (rateProcedure.expected proposed decided filedN filedS).filingGap =
        .established ↔
      decided = .established ∧
        (filedN = .negated ∨ filedS = .negated) := by
  cases proposed <;> cases decided <;> cases filedN <;> cases filedS <;>
    decide

theorem rateProcedure_undetermined_propagates :
    (rateProcedure.expected .established .undetermined
        .established .established).rateDecided = .undetermined ∧
      (rateProcedure.expected .established .established
        .undetermined .established).filingGap = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 差别税率授权（第3条第3款）：省、自治区、直辖市可以依照第2款
程序对不同主体、不同地区、不同类型的住房权属转移确定差别税率。
差别税率地位须同时有程序履行与差别维度依据；未依照程序的
差别安排不取得本款地位；未定只在可能影响结果时传播，另一要件
已成立而一要件未定时地位未定，任一要件被否定时恒不成立。 -/
@[legal_model] def differentialRate :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2021-09-01", 3, "3"⟩,
        "省、自治区、直辖市可以依照前款规定的程序对不同主体、不同地区、不同类型的住房的权属转移确定差别税率。"⟩
     methods := [.literal]
     conclusion := "差别税率须依照第3条第2款程序，并针对不同主体、不同地区或者不同类型的住房权属转移确定。"
     scopeNote := "差别维度之外的分类标准是否属于本款授权范围由外部核定；各差别税率是否落在幅度内按第3条第1款既有模块另核。"
     externalFacts := ["是否已依照第3条第2款程序",
       "差别是否针对不同主体、不同地区或者不同类型的住房"] },
   fun procedureFollowed dimension =>
     procedureFollowed.and dimension⟩

theorem differentialRate_iff (procedureFollowed dimension : FactStatus) :
    differentialRate.expected procedureFollowed dimension =
        .established ↔
      procedureFollowed = .established ∧ dimension = .established := by
  cases procedureFollowed <;> cases dimension <;> decide

theorem differentialRate_no_procedure_negated (dimension : FactStatus) :
    differentialRate.expected .negated dimension = .negated := by
  cases dimension <;> rfl

theorem differentialRate_undetermined_propagates :
    differentialRate.expected .undetermined .established =
        .undetermined ∧
      differentialRate.expected .established .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 国务院其他免减情形的授权与备案结果（第6条第2款）。 -/
@[legal_model] structure CouncilReliefResult where
  mayPrescribe : FactStatus
  reportingGap : FactStatus

/-- 国务院其他免减情形（第6条第2款）：根据国民经济和社会发展的
需要，国务院对居民住房需求保障、企业改制重组、灾后重建等情形
可以规定免征或者减征，报全国人大常委会备案。授权与报备分别核对，
不推定已有优惠或个案可享受优惠。 -/
@[legal_model] def councilRelief :
    LegalModel (FactStatus → FactStatus → FactStatus →
      CouncilReliefResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2021-09-01", 6, "2"⟩,
        "根据国民经济和社会发展的需要，国务院对居民住房需求保障、企业改制重组、灾后重建等情形可以规定免征或者减征契税，报全国人民代表大会常务委员会备案。"⟩
     methods := [.literal]
     conclusion := "国务院根据国民经济和社会发展的需要可以规定其他免征或者减征情形；已作出的此类规定须报全国人大常委会备案。"
     scopeNote := "授权与报备分别核对，不推定已有优惠、个案可享受优惠或欠缺报备的效力后果；第6条第1款六类免征已有既有模块登记。"
     externalFacts := ["国民经济和社会发展的需要",
       "国务院实际上是否已依本款作出免减规定",
       "是否已报全国人大常委会备案"] },
   fun need issued reported =>
     ⟨need, issued.and reported.not⟩⟩

theorem councilRelief_mayPrescribe_iff (need issued reported : FactStatus) :
    (councilRelief.expected need issued reported).mayPrescribe =
        .established ↔ need = .established := by
  cases need <;> rfl

theorem councilRelief_reportingGap_iff
    (need issued reported : FactStatus) :
    (councilRelief.expected need issued reported).reportingGap =
        .established ↔
      issued = .established ∧ reported = .negated := by
  cases need <;> cases issued <;> cases reported <;> decide

theorem councilRelief_uncertain_report :
    (councilRelief.expected .established .established
      .undetermined).reportingGap = .undetermined := rfl

/-- 省级决定免减征（第7条第1款）：因征收征用重新承受、因不可抗力
灭失住房重新承受住房两类情形，省、自治区、直辖市可以决定免征
或者减征。情形符合不自动产生免减征，须有省级决定。
两类情形为强克莱尼析取：未定只在可能影响结果时传播——任一情形
已成立且省级决定已成立时，即使另一情形未定，免减征地位仍成立；
无已成立情形而有情形未定且决定已成立，或情形已成立而决定未定
时，地位才未定。 -/
@[legal_model] def provincialRelief :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2021-09-01", 7, "1"⟩,
        "省、自治区、直辖市可以决定对下列情形免征或者减征契税：（一）因土地、房屋被县级以上人民政府征收、征用，重新承受土地、房屋权属；（二）因不可抗力灭失住房，重新承受住房权属。"⟩
     methods := [.literal]
     conclusion := "两类情形之一符合且省级已决定免征或者减征的，才取得本款免减征地位。"
     scopeNote := "免征与减征的具体选择按省级具体办法另核；情形符合本身不推出已免减征；未定只在可能影响结果时传播，一情形与决定均已成立时另一情形未定不影响成立。"
     externalFacts := ["是否因征收征用重新承受土地房屋权属",
       "是否因不可抗力灭失住房重新承受住房权属",
       "省级是否已决定对该情形免征或者减征"] },
   fun expropriation disaster decision =>
     (expropriation.or disaster).and decision⟩

theorem provincialRelief_iff (a b decision : FactStatus) :
    provincialRelief.expected a b decision = .established ↔
      (a = .established ∨ b = .established) ∧
        decision = .established := by
  cases a <;> cases b <;> cases decision <;> decide

theorem provincialRelief_no_decision_negated (a b : FactStatus) :
    provincialRelief.expected a b .negated = .negated := by
  cases a <;> cases b <;> rfl

theorem provincialRelief_undetermined_propagates :
    provincialRelief.expected .established .negated .undetermined =
        .undetermined ∧
      provincialRelief.expected .undetermined .negated .established =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 强克莱尼析取锁定：一类情形与省级决定均已成立时，另一情形
未定不影响免减征地位成立（未定只在可能影响结果时传播）。 -/
theorem provincialRelief_established_despite_undetermined_other :
    provincialRelief.expected .established .undetermined .established =
        .established ∧
      provincialRelief.expected .undetermined .established .established =
        .established := by
  exact ⟨rfl, rfl⟩

/-- 省级免减征具体办法程序的结果（第7条第2款）。 -/
@[legal_model] structure ProvincialProcedureResult where
  methodDecided : FactStatus
  filingGap : FactStatus

/-- 省级免减征具体办法程序（第7条第2款）：由省级人民政府提出，
报同级人大常委会决定，并报全国人大常委会和国务院备案。
提出与决定均成立才算具体办法已确定；已决定而任一备案被否定时
存在备案缺口。备案缺口不推定具体办法无效。 -/
@[legal_model] def provincialProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      ProvincialProcedureResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2021-09-01", 7, "2"⟩,
        "前款规定的免征或者减征契税的具体办法，由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"⟩
     methods := [.literal]
     conclusion := "省级免减征具体办法经省级人民政府提出、同级人大常委会决定后确定，并须报全国人大常委会和国务院备案。"
     scopeNote := "具体办法的内容是否超出第7条第1款两类情形由外部核定；欠缺备案的效力后果不在本条内。"
     externalFacts := ["省级人民政府是否已提出具体办法",
       "同级人大常委会是否已决定", "是否已报全国人大常委会备案",
       "是否已报国务院备案"] },
   fun proposed decided filedN filedS =>
     ⟨proposed.and decided,
       decided.and (filedN.and filedS).not⟩⟩

theorem provincialProcedure_decided_iff
    (proposed decided filedN filedS : FactStatus) :
    (provincialProcedure.expected proposed decided filedN
        filedS).methodDecided = .established ↔
      proposed = .established ∧ decided = .established := by
  cases proposed <;> cases decided <;> cases filedN <;> cases filedS <;>
    decide

theorem provincialProcedure_filingGap_iff
    (proposed decided filedN filedS : FactStatus) :
    (provincialProcedure.expected proposed decided filedN
        filedS).filingGap = .established ↔
      decided = .established ∧
        (filedN = .negated ∨ filedS = .negated) := by
  cases proposed <;> cases decided <;> cases filedN <;> cases filedS <;>
    decide

/-- 改变用途等补缴（第8条）：纳税人改变有关土地、房屋的用途，或者有其他
不再属于本法第六条规定的免征、减征契税情形的，应当缴纳已经
免征、减征的税款。第二触发输入显式限定为第六条来源：不再属于
第七条等其他减免情形本身不作为本条第二触发。补缴地位三态与
补缴金额分开返回：地位成立时补缴金额恒等于依第六条已免减金额
（分），否则不给出补缴金额。 -/
@[legal_model] def clawback :
    LegalModel (FactStatus → FactStatus → Nat → FactStatus × Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2021-09-01", 8, "1"⟩,
        "纳税人改变有关土地、房屋的用途，或者有其他不再属于本法第六条规定的免征、减征契税情形的，应当缴纳已经免征、减征的税款。"⟩
     methods := [.literal]
     conclusion := "纳税人改变有关土地、房屋的用途，或者有其他不再属于本法第六条规定的免征、减征契税情形的，应当缴纳已经免征、减征的税款。"
     scopeNote := "第二触发限于不再属于本法第六条规定的免征、减征契税情形，第七条等其他来源减免的终止本身不触发本条；用途改变与情形变化的认定由外部核定，补缴的期限与滞纳口径不在本条内。"
     externalFacts := ["是否改变有关土地房屋的用途",
       "是否有其他不再属于本法第六条规定的免征、减征契税情形的情形",
       "依本法第六条已经免征、减征的税款（分）"] },
   fun changedUse noLongerArticle6Exempt relieved =>
     let status := changedUse.or noLongerArticle6Exempt
     (status, if status = .established then some relieved else none)⟩

theorem clawback_established_amount (relieved : Nat) :
    clawback.expected .established .negated relieved =
        (.established, some relieved) ∧
      clawback.expected .negated .established relieved =
        (.established, some relieved) := by
  exact ⟨rfl, rfl⟩

theorem clawback_neither_negated (relieved : Nat) :
    clawback.expected .negated .negated relieved = (.negated, none) := rfl

theorem clawback_undetermined_propagates (relieved : Nat) :
    clawback.expected .undetermined .negated relieved =
        (.undetermined, none) ∧
      clawback.expected .negated .undetermined relieved =
        (.undetermined, none) := by
  exact ⟨rfl, rfl⟩


/-! ## 否定与未定全称刻画（复审补充）

每个分量除肯定充要外，再给出否定与未定的全称充要；第8条补缴
按两事实九格完整约束结果对（五格成立、三格未定、一格否定），
预期不引用被测函数。 -/

theorem taxpayer_negated_iff (a b c : FactStatus) :
    taxpayerStatus.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem taxpayer_undetermined_iff (a b c : FactStatus) :
    taxpayerStatus.expected a b c = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨
          c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem taxableTransfer_negated_iff
    (listed otherMode excluded : FactStatus) :
    taxableTransfer.expected listed otherMode excluded = .negated ↔
      (listed = .negated ∧ otherMode = .negated) ∨
        excluded = .established := by
  cases listed <;> cases otherMode <;> cases excluded <;> decide

theorem taxableTransfer_undetermined_iff
    (listed otherMode excluded : FactStatus) :
    taxableTransfer.expected listed otherMode excluded =
        .undetermined ↔
      (listed ≠ .negated ∨ otherMode ≠ .negated) ∧
        excluded ≠ .established ∧
        ¬((listed = .established ∨ otherMode = .established) ∧
          excluded = .negated) := by
  cases listed <;> cases otherMode <;> cases excluded <;> decide

theorem rateProcedure_decided_negated_iff
    (proposed decided filedN filedS : FactStatus) :
    (rateProcedure.expected proposed decided filedN
        filedS).rateDecided = .negated ↔
      proposed = .negated ∨ decided = .negated := by
  cases proposed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

theorem rateProcedure_decided_undetermined_iff
    (proposed decided filedN filedS : FactStatus) :
    (rateProcedure.expected proposed decided filedN
        filedS).rateDecided = .undetermined ↔
      proposed ≠ .negated ∧ decided ≠ .negated ∧
        (proposed = .undetermined ∨ decided = .undetermined) := by
  cases proposed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

theorem rateProcedure_filingGap_negated_iff
    (proposed decided filedN filedS : FactStatus) :
    (rateProcedure.expected proposed decided filedN
        filedS).filingGap = .negated ↔
      decided = .negated ∨
        (filedN = .established ∧ filedS = .established) := by
  cases proposed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

theorem rateProcedure_filingGap_undetermined_iff
    (proposed decided filedN filedS : FactStatus) :
    (rateProcedure.expected proposed decided filedN
        filedS).filingGap = .undetermined ↔
      decided ≠ .negated ∧
        ¬(filedN = .established ∧ filedS = .established) ∧
        ¬(decided = .established ∧
          (filedN = .negated ∨ filedS = .negated)) := by
  cases proposed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

theorem differentialRate_negated_iff
    (procedureFollowed dimension : FactStatus) :
    differentialRate.expected procedureFollowed dimension =
        .negated ↔
      procedureFollowed = .negated ∨ dimension = .negated := by
  cases procedureFollowed <;> cases dimension <;> decide

theorem differentialRate_undetermined_iff
    (procedureFollowed dimension : FactStatus) :
    differentialRate.expected procedureFollowed dimension =
        .undetermined ↔
      procedureFollowed ≠ .negated ∧ dimension ≠ .negated ∧
        (procedureFollowed = .undetermined ∨
          dimension = .undetermined) := by
  cases procedureFollowed <;> cases dimension <;> decide

theorem councilRelief_mayPrescribe_negated_iff
    (need issued reported : FactStatus) :
    (councilRelief.expected need issued reported).mayPrescribe =
        .negated ↔ need = .negated := by
  cases need <;> cases issued <;> cases reported <;> decide

theorem councilRelief_mayPrescribe_undetermined_iff
    (need issued reported : FactStatus) :
    (councilRelief.expected need issued reported).mayPrescribe =
        .undetermined ↔ need = .undetermined := by
  cases need <;> cases issued <;> cases reported <;> decide

theorem councilRelief_reportingGap_negated_iff
    (need issued reported : FactStatus) :
    (councilRelief.expected need issued reported).reportingGap =
        .negated ↔
      issued = .negated ∨ reported = .established := by
  cases need <;> cases issued <;> cases reported <;> decide

theorem councilRelief_reportingGap_undetermined_iff
    (need issued reported : FactStatus) :
    (councilRelief.expected need issued reported).reportingGap =
        .undetermined ↔
      issued ≠ .negated ∧ reported ≠ .established ∧
        ¬(issued = .established ∧ reported = .negated) := by
  cases need <;> cases issued <;> cases reported <;> decide

theorem provincialRelief_negated_iff (a b decision : FactStatus) :
    provincialRelief.expected a b decision = .negated ↔
      (a = .negated ∧ b = .negated) ∨ decision = .negated := by
  cases a <;> cases b <;> cases decision <;> decide

theorem provincialRelief_undetermined_iff
    (a b decision : FactStatus) :
    provincialRelief.expected a b decision = .undetermined ↔
      (a ≠ .negated ∨ b ≠ .negated) ∧ decision ≠ .negated ∧
        ¬((a = .established ∨ b = .established) ∧
          decision = .established) := by
  cases a <;> cases b <;> cases decision <;> decide

theorem provincialProcedure_decided_negated_iff
    (proposed decided filedN filedS : FactStatus) :
    (provincialProcedure.expected proposed decided filedN
        filedS).methodDecided = .negated ↔
      proposed = .negated ∨ decided = .negated := by
  cases proposed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

theorem provincialProcedure_decided_undetermined_iff
    (proposed decided filedN filedS : FactStatus) :
    (provincialProcedure.expected proposed decided filedN
        filedS).methodDecided = .undetermined ↔
      proposed ≠ .negated ∧ decided ≠ .negated ∧
        (proposed = .undetermined ∨ decided = .undetermined) := by
  cases proposed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

theorem provincialProcedure_filingGap_negated_iff
    (proposed decided filedN filedS : FactStatus) :
    (provincialProcedure.expected proposed decided filedN
        filedS).filingGap = .negated ↔
      decided = .negated ∨
        (filedN = .established ∧ filedS = .established) := by
  cases proposed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

theorem provincialProcedure_filingGap_undetermined_iff
    (proposed decided filedN filedS : FactStatus) :
    (provincialProcedure.expected proposed decided filedN
        filedS).filingGap = .undetermined ↔
      decided ≠ .negated ∧
        ¬(filedN = .established ∧ filedS = .established) ∧
        ¬(decided = .established ∧
          (filedN = .negated ∨ filedS = .negated)) := by
  cases proposed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

/-- 第8条九格完整结果对：任一事由成立（含另一事由未定）即补缴
已免减金额；两事由均被否定才不补缴；无成立而有未定（三种组合）
地位未定且不给出金额。 -/
theorem clawback_established_pair_iff
    (changedUse noLongerArticle6Exempt : FactStatus)
    (relieved : Nat) :
    clawback.expected changedUse noLongerArticle6Exempt relieved =
        (.established, some relieved) ↔
      changedUse = .established ∨
        noLongerArticle6Exempt = .established := by
  cases changedUse <;> cases noLongerArticle6Exempt <;> constructor <;>
    intro h <;> first | rfl | (cases h <;> simp_all) | simp_all

theorem clawback_negated_pair_iff
    (changedUse noLongerArticle6Exempt : FactStatus)
    (relieved : Nat) :
    clawback.expected changedUse noLongerArticle6Exempt relieved =
        (.negated, none) ↔
      changedUse = .negated ∧
        noLongerArticle6Exempt = .negated := by
  cases changedUse <;> cases noLongerArticle6Exempt <;> constructor <;>
    intro h <;> first | rfl | (cases h <;> simp_all) | simp_all

theorem clawback_undetermined_pair_iff
    (changedUse noLongerArticle6Exempt : FactStatus)
    (relieved : Nat) :
    clawback.expected changedUse noLongerArticle6Exempt relieved =
        (.undetermined, none) ↔
      changedUse ≠ .established ∧
        noLongerArticle6Exempt ≠ .established ∧
        (changedUse = .undetermined ∨
          noLongerArticle6Exempt = .undetermined) := by
  cases changedUse <;> cases noLongerArticle6Exempt <;> constructor <;>
    intro h <;> first | rfl | (cases h <;> simp_all) | simp_all

/-! ## 回归断言 -/

example : taxpayerStatus.expected .established .established .established =
    .established := rfl
example : taxableTransfer.expected .established .negated .established =
    .negated := rfl
example : (rateProcedure.expected .established .established .established
    .negated).filingGap = .established := rfl
example : provincialRelief.expected .established .negated .established =
    .established := rfl
example : clawback.expected .established .undetermined 12345 =
    (.established, some 12345) := rfl
example : clawback.expected .undetermined .established 800 =
    (.established, some 800) := rfl
example : clawback.expected .undetermined .undetermined 800 =
    (.undetermined, none) := rfl

end CnLaw.Semantics.Economic.Taxation.DeedTaxScopeAndRelief
