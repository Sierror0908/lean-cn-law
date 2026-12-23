import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 著作权许可、转让与付酬
《中华人民共和国著作权法》2020年第三次修正，2021年6月1日起施行。
第10、25、26、27、29、30条。国家版权局公布文本
https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html

按同一作品、同一具体使用或拟转让的权利逐项判断。成立、否定、待核针对各个命题，
不把排除合同义务当作排除报酬义务，也不从形式要求推断合同效力。
-/
namespace CnLaw.Semantics.CopyrightContracts
open CnLaw CnLaw.Organization

/-- 第26条第1款的一般许可合同义务。例外指本法实际允许本次使用不经许可。 -/
@[legal_model] def licenceDue (usesAnother withoutPermissionAllowed : FactStatus) : FactStatus :=
  usesAnother.and withoutPermissionAllowed.not

@[legal_model] def licenceRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 26, "1"⟩
                quotation := "使用他人作品应当同著作权人订立许可使用合同，本法规定可以不经许可的除外。" }
    methods := [.literal]
    conclusion := "确认使用他人作品且排除本法免许可事由，才确认本款订立许可使用合同的义务。"
    scopeNote := "不判断是否已订约、合同形式、是否付酬或其他义务。"
    externalFacts := ["使用他人作品的事实及本次使用可否适用本法规定的免许可事由。"] }
  licenceDue

theorem licence_due_iff (u e : FactStatus) :
    licenceDue u e = .established ↔ u = .established ∧ e = .negated := by
  cases u <;> cases e <;> decide

theorem exception_pending (u : FactStatus) :
    licenceDue u .undetermined = .undetermined ↔ u ≠ .negated := by
  cases u <;> decide

/-- 第25条第1款，限在教科书中汇编他人作品。
前三项为法定编写出版目的、已发表、作品种类及取用范围符合，第四项为其他免许可事由。
第一项结果核对一般许可合同义务，第二项仅核对本款付酬路径。 -/
@[legal_model] def textbook (purpose published covered : FactStatus)
    (anotherException : FactStatus) : FactStatus × FactStatus :=
  let qualifies := purpose.and (published.and covered)
  (licenceDue .established (qualifies.or anotherException), qualifies)

@[legal_model] def textbookRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 25, "1"⟩
                quotation := "为实施义务教育和国家教育规划而编写出版教科书，可以不经著作权人许可，在教科书中汇编已经发表的作品片段或者短小的文字作品、音乐作品或者单幅的美术作品、摄影作品、图形作品，但应当按照规定向著作权人支付报酬，指明作者姓名或者名称、作品名称，并且不得侵犯著作权人依照本法享有的其他权利。" }
    methods := [.literal, .systematic]
    supporting := [⟨licenceRule.reading.source, .relatedProvision, "本款是第26条所指免许可事由之一。"⟩]
    conclusion := "教科书本款路径成立时免许可但仍须按规定付酬。其他免许可事由不能单独证明本款付酬义务。"
    scopeNote := "只核对第25条第1款文本，未将旧部门规章中的作者事先声明例外写入本款。另有免许可事由独立核实。不裁断既往未履行附随义务的法律后果。"
    assumptions := ["出版前的义务核对，未把已支付报酬作为适用前提。署名、指明作品名称和不得侵犯其他权利仍须另核。"]
    externalFacts := ["目的以法条整体核实，作品是否已发表，种类与取用范围及另有免许可事由。"] }
  textbook

theorem textbook_fee_iff (p a c e : FactStatus) :
    (textbook p a c e).2 = .established ↔
      p = .established ∧ a = .established ∧ c = .established := by
  simp only [textbook, FactStatus.and_eq_established_iff]

/-- 即使其他免许可事由尚未查明，第25条路径的付酬义务也可以独立确认。 -/
theorem textbook_no_licence_but_fee (e : FactStatus) :
    textbook .established .established .established e =
      (.negated, .established) := by cases e <;> decide

theorem textbook_other_exception (p a c : FactStatus) :
    (textbook p a c .established).1 = .negated ∧
    (textbook p a c .established).2 = (textbook p a c .negated).2 := by
  unfold textbook
  generalize p.and (a.and c) = f
  cases f <;> decide

example : textbook .established .undetermined .established .negated =
    (.undetermined, .undetermined) ∧
    textbook .established .negated .established .established =
      (.negated, .negated) := by decide

/-- 第10条第3款。核对单项权利是否落在可全部或部分转让的列明范围。
输入印刷项号。不明或误录为0、18及以上的项号不能参照有效项号判定。 -/
@[legal_model] def transferRange : Option Nat → FactStatus
  | none => .undetermined
  | some n =>
    if n = 0 ∨ 17 < n then .undetermined
    else .ofBool (decide (5 ≤ n))

@[legal_model] def rangeRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 10, "3"⟩
                quotation := "著作权人可以全部或者部分转让本条第一款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬。" }
    methods := [.literal]
    conclusion := "第十条第一款第五至第十七项在本款全部或部分转让的列明范围内。"
    scopeNote := "只核对权利范围，不判断处分权限、合同效力或价金。"
    externalFacts := ["权利对应的法定项号，含第十七项下的具体归类。"] }
  transferRange

theorem transfer_range_iff (i : Option Nat) :
    transferRange i = .established ↔ ∃ n, i = some n ∧ 5 ≤ n ∧ n ≤ 17 := by
  cases i with
  | none => simp [transferRange]
  | some n =>
    by_cases out : n = 0 ∨ 17 < n
    · have h : ¬ (5 ≤ n ∧ n ≤ 17) := by omega
      simp [transferRange, out, h]
    · have h : n ≤ 17 := by omega
      by_cases lower : 5 ≤ n <;> simp [transferRange, out, FactStatus.ofBool, lower, h]

theorem outside_index (n : Nat) :
    transferRange (some n) = .undetermined ↔ n = 0 ∨ 17 < n := by
  by_cases h : n = 0 ∨ 17 < n
  · simp [transferRange, h]
  · by_cases lower : 5 ≤ n <;> simp [transferRange, h, FactStatus.ofBool, lower]

/-- 全部、部分转让均按具体权利核对书面要求。 -/
@[legal_model] def transferWriting (transfer : FactStatus) (item : Option Nat) : FactStatus :=
  transfer.and (transferRange item)

@[legal_model] def transferRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 27, "1"⟩
                quotation := "转让本法第十条第一款第五项至第十七项规定的权利，应当订立书面合同。" }
    methods := [.literal, .systematic]
    supporting := [⟨rangeRule.reading.source, .relatedProvision, "全部或部分转让均按具体所涉权利核对。"⟩]
    conclusion := "转让第五至第十七项权利须订立书面合同，含两端。"
    scopeNote := "只判断第27条第1款书面要求。未命中不表示其他权利可转让，也不判断许可形式或合同效力。"
    externalFacts := ["拟议交易是否为全部或部分转让，以及权利项号。"] }
  transferWriting

theorem writing_iff (t : FactStatus) (i : Option Nat) :
    transferWriting t i = .established ↔
      t = .established ∧ ∃ n, i = some n ∧ 5 ≤ n ∧ n ≤ 17 := by
  simp only [transferWriting, FactStatus.and_eq_established_iff, transfer_range_iff]

theorem unknown_index (t : FactStatus) :
    transferWriting t none = .undetermined ↔ t ≠ .negated := by
  cases t <;> decide

theorem partial_transfer_edges (t : FactStatus) :
    transferWriting t (some 4) = .negated ∧
    transferWriting t (some 5) = t ∧ transferWriting t (some 17) = t := by
  cases t <;> decide

example : transferWriting .established (some 0) = .undetermined ∧
    transferWriting .established (some 18) = .undetermined ∧
    transferWriting .established (some 12) = .established := by decide

/-- 第29条，限许可或转让合同的另一方。两项证据分别是合同明确授予该权利、著作权人另行同意行使。 -/
@[legal_model] def exerciseBar (expressGrant separateConsent : FactStatus) : FactStatus :=
  (expressGrant.or separateConsent).not

@[legal_model] def exerciseRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 29, "1"⟩
                quotation := "许可使用合同和转让合同中著作权人未明确许可、转让的权利，未经著作权人同意，另一方当事人不得行使。" }
    methods := [.literal]
    conclusion := "未明示授予且未经同意时，本条禁止另一方行使该权利。"
    scopeNote := "逐项评价同一权利，不能以合同已书面订立代替明确授权。否定只排除本条禁令。"
    externalFacts := ["合同范围及针对该项权利的同意事实。"] }
  exerciseBar

theorem exercise_bar_iff (g c : FactStatus) :
    exerciseBar g c = .established ↔ g = .negated ∧ c = .negated := by
  cases g <;> cases c <;> decide

theorem consent_changes_result (c : FactStatus) :
    exerciseBar .negated c = c.not ∧ exerciseBar .established c = .negated := by
  cases c <;> decide

/-- 拟转让同一项权利，即使需要书面形式，合同最终没有明确授予时仍要核定同意。 -/
theorem writing_and_exercise (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 17) (c : FactStatus) :
    transferWriting .established (some n) = .established ∧
    exerciseBar .negated c = c.not :=
  ⟨(writing_iff _ _).mpr ⟨rfl, n, rfl, lo, hi⟩, (consent_changes_result c).1⟩

/-- 第30条第二句。先查使用作品是否负有付酬义务，再查付酬标准是否确属约定不明确。 -/
@[legal_model] def mandatoryStandard (feeDue unclearAgreement : FactStatus) : FactStatus :=
  feeDue.and unclearAgreement

@[legal_model] def paymentRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 30, "1"⟩
                quotation := "使用作品的付酬标准可以由当事人约定，也可以按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬。当事人约定不明确的，按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬。" }
    methods := [.literal]
    conclusion := "付酬义务成立且当事人约定不明确时，应适用主管部门会同有关部门制定的付酬标准。"
    scopeNote := "仅核对第二句强制路径，不排除第一句可选标准。无约定是否属于约定不明确另核，不处理转让价金。"
    externalFacts := ["使用作品的付酬义务、约定不明确的认定。未见协议材料时不得直接认定约定不明确。"] }
  mandatoryStandard

theorem mandatory_standard_iff (f u : FactStatus) :
    mandatoryStandard f u = .established ↔ f = .established ∧ u = .established :=
  FactStatus.and_eq_established_iff f u

theorem fee_unresolved (u : FactStatus) :
    mandatoryStandard .undetermined u ≠ .established ∧
    mandatoryStandard .established u = u := by
  cases u <;> decide

example : exerciseBar .negated .undetermined = .undetermined ∧
    mandatoryStandard .established .undetermined = .undetermined ∧
    mandatoryStandard .established .established = .established := by decide


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive CopyrightContractsNormClause where
  | art10_u0
  | art10_u1
  | art10_u2
  | art10_u3
  | art10_u4
  | art10_u5
  | art10_u6
  | art10_u7
  | art10_u8
  | art10_u9
  | art10_u10
  | art10_u11
  | art10_u12
  | art10_u13
  | art10_u14
  | art10_u15
  | art10_u16
  | art10_r0
  | art10_r1
  | art10_r2
  | art25_r0
  | art25_r1
  | art25_r2
  | art26_u0
  | art26_u1
  | art26_u2
  | art26_u3
  | art26_u4
  | art26_u5
  | art26_r0
  | art26_r1
  | art27_u0
  | art27_u1
  | art27_u2
  | art27_u3
  | art27_u4
  | art27_u5
  | art27_r0
  | art27_r1
  | art29_r0
  | art30_r0
  | art30_r1
  deriving DecidableEq

@[legal_model] def cconArt10U0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.1"
    "（一）发表权，即决定作品是否公之于众的权利；").literalModel
    "第10条第1.1款（项）原文规范内容：发表权，即决定作品是否公之于众的权利。"
    "补齐第10条第1.1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u0]

@[legal_model] def cconArt10U0Mapping : LegalModel.EnumerationMapping cconArt10U0Model :=
  cconArt10U0Model.mapSingleExplicit "发表权，即决定作品是否公之于众的权利" [.art10_u0]

@[legal_model] def cconArt10U1Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.2"
    "（二）署名权，即表明作者身份，在作品上署名的权利；").literalModel
    "第10条第1.2款（项）原文规范内容：署名权，即表明作者身份，在作品上署名的权利。"
    "补齐第10条第1.2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u1]

@[legal_model] def cconArt10U1Mapping : LegalModel.EnumerationMapping cconArt10U1Model :=
  cconArt10U1Model.mapSingleExplicit "署名权，即表明作者身份，在作品上署名的权利" [.art10_u1]

@[legal_model] def cconArt10U2Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.3"
    "（三）修改权，即修改或者授权他人修改作品的权利；").literalModel
    "第10条第1.3款（项）原文规范内容：修改权，即修改或者授权他人修改作品的权利。"
    "补齐第10条第1.3款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u2]

@[legal_model] def cconArt10U2Mapping : LegalModel.EnumerationMapping cconArt10U2Model :=
  cconArt10U2Model.mapSingleExplicit "修改权，即修改或者授权他人修改作品的权利" [.art10_u2]

@[legal_model] def cconArt10U3Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.4"
    "（四）保护作品完整权，即保护作品不受歪曲、篡改的权利；").literalModel
    "第10条第1.4款（项）原文规范内容：保护作品完整权，即保护作品不受歪曲、篡改的权利。"
    "补齐第10条第1.4款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u3]

@[legal_model] def cconArt10U3Mapping : LegalModel.EnumerationMapping cconArt10U3Model :=
  cconArt10U3Model.mapSingleExplicit "保护作品完整权，即保护作品不受歪曲、篡改的权利" [.art10_u3]

@[legal_model] def cconArt10U4Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.5"
    "（五）复制权，即以印刷、复印、拓印、录音、录像、翻录、翻拍、数字化等方式将作品制作一份或者多份的权利；").literalModel
    "第10条第1.5款（项）原文规范内容：复制权，即以印刷、复印、拓印、录音、录像、翻录、翻拍、数字化等方式将作品制作一份或者多份的权利。"
    "补齐第10条第1.5款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u4]

@[legal_model] def cconArt10U4Mapping : LegalModel.EnumerationMapping cconArt10U4Model :=
  cconArt10U4Model.mapSingleExplicit "复制权，即以印刷、复印、拓印、录音、录像、翻录、翻拍、数字化等方式将作品制作一份或者多份的权利" [.art10_u4]

@[legal_model] def cconArt10U5Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.6"
    "（六）发行权，即以出售或者赠与方式向公众提供作品的原件或者复制件的权利；").literalModel
    "第10条第1.6款（项）原文规范内容：发行权，即以出售或者赠与方式向公众提供作品的原件或者复制件的权利。"
    "补齐第10条第1.6款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u5]

@[legal_model] def cconArt10U5Mapping : LegalModel.EnumerationMapping cconArt10U5Model :=
  cconArt10U5Model.mapSingleExplicit "发行权，即以出售或者赠与方式向公众提供作品的原件或者复制件的权利" [.art10_u5]

@[legal_model] def cconArt10U6Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.7"
    "（七）出租权，即有偿许可他人临时使用视听作品、计算机软件的原件或者复制件的权利，计算机软件不是出租的主要标的的除外；").literalModel
    "第10条第1.7款（项）原文规范内容：出租权，即有偿许可他人临时使用视听作品、计算机软件的原件或者复制件的权利，计算机软件不是出租的主要标的的除外。"
    "补齐第10条第1.7款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u6]

@[legal_model] def cconArt10U6Mapping : LegalModel.EnumerationMapping cconArt10U6Model :=
  cconArt10U6Model.mapSingleExplicit "出租权，即有偿许可他人临时使用视听作品、计算机软件的原件或者复制件的权利，计算机软件不是出租的主要标的的除外" [.art10_u6]

@[legal_model] def cconArt10U7Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.8"
    "（八）展览权，即公开陈列美术作品、摄影作品的原件或者复制件的权利；").literalModel
    "第10条第1.8款（项）原文规范内容：展览权，即公开陈列美术作品、摄影作品的原件或者复制件的权利。"
    "补齐第10条第1.8款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u7]

@[legal_model] def cconArt10U7Mapping : LegalModel.EnumerationMapping cconArt10U7Model :=
  cconArt10U7Model.mapSingleExplicit "展览权，即公开陈列美术作品、摄影作品的原件或者复制件的权利" [.art10_u7]

@[legal_model] def cconArt10U8Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.9"
    "（九）表演权，即公开表演作品，以及用各种手段公开播送作品的表演的权利；").literalModel
    "第10条第1.9款（项）原文规范内容：表演权，即公开表演作品，以及用各种手段公开播送作品的表演的权利。"
    "补齐第10条第1.9款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u8]

@[legal_model] def cconArt10U8Mapping : LegalModel.EnumerationMapping cconArt10U8Model :=
  cconArt10U8Model.mapSingleExplicit "表演权，即公开表演作品，以及用各种手段公开播送作品的表演的权利" [.art10_u8]

@[legal_model] def cconArt10U9Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.10"
    "（十）放映权，即通过放映机、幻灯机等技术设备公开再现美术、摄影、视听作品等的权利；").literalModel
    "第10条第1.10款（项）原文规范内容：放映权，即通过放映机、幻灯机等技术设备公开再现美术、摄影、视听作品等的权利。"
    "补齐第10条第1.10款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u9]

@[legal_model] def cconArt10U9Mapping : LegalModel.EnumerationMapping cconArt10U9Model :=
  cconArt10U9Model.mapSingleExplicit "放映权，即通过放映机、幻灯机等技术设备公开再现美术、摄影、视听作品等的权利" [.art10_u9]

@[legal_model] def cconArt10U10Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.11"
    "（十一）广播权，即以有线或者无线方式公开传播或者转播作品，以及通过扩音器或者其他传送符号、声音、图像的类似工具向公众传播广播的作品的权利，但不包括本款第十二项规定的权利；").literalModel
    "第10条第1.11款（项）原文规范内容：广播权，即以有线或者无线方式公开传播或者转播作品，以及通过扩音器或者其他传送符号、声音、图像的类似工具向公众传播广播的作品的权利，但不包括本款第十二项规定的权利。"
    "补齐第10条第1.11款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u10]

@[legal_model] def cconArt10U10Mapping : LegalModel.EnumerationMapping cconArt10U10Model :=
  cconArt10U10Model.mapSingleExplicit "广播权，即以有线或者无线方式公开传播或者转播作品，以及通过扩音器或者其他传送符号、声音、图像的类似工具向公众传播广播的作品的权利，但不包括本款第十二项规定的权利"
  [.art10_u10]

@[legal_model] def cconArt10U11Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.12"
    "（十二）信息网络传播权，即以有线或者无线方式向公众提供，使公众可以在其选定的时间和地点获得作品的权利；").literalModel
    "第10条第1.12款（项）原文规范内容：信息网络传播权，即以有线或者无线方式向公众提供，使公众可以在其选定的时间和地点获得作品的权利。"
    "补齐第10条第1.12款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u11]

@[legal_model] def cconArt10U11Mapping : LegalModel.EnumerationMapping cconArt10U11Model :=
  cconArt10U11Model.mapSingleExplicit "信息网络传播权，即以有线或者无线方式向公众提供，使公众可以在其选定的时间和地点获得作品的权利" [.art10_u11]

@[legal_model] def cconArt10U12Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.13"
    "（十三）摄制权，即以摄制视听作品的方法将作品固定在载体上的权利；").literalModel
    "第10条第1.13款（项）原文规范内容：摄制权，即以摄制视听作品的方法将作品固定在载体上的权利。"
    "补齐第10条第1.13款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u12]

@[legal_model] def cconArt10U12Mapping : LegalModel.EnumerationMapping cconArt10U12Model :=
  cconArt10U12Model.mapSingleExplicit "摄制权，即以摄制视听作品的方法将作品固定在载体上的权利" [.art10_u12]

@[legal_model] def cconArt10U13Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.14"
    "（十四）改编权，即改变作品，创作出具有独创性的新作品的权利；").literalModel
    "第10条第1.14款（项）原文规范内容：改编权，即改变作品，创作出具有独创性的新作品的权利。"
    "补齐第10条第1.14款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u13]

@[legal_model] def cconArt10U13Mapping : LegalModel.EnumerationMapping cconArt10U13Model :=
  cconArt10U13Model.mapSingleExplicit "改编权，即改变作品，创作出具有独创性的新作品的权利" [.art10_u13]

@[legal_model] def cconArt10U14Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.15"
    "（十五）翻译权，即将作品从一种语言文字转换成另一种语言文字的权利；").literalModel
    "第10条第1.15款（项）原文规范内容：翻译权，即将作品从一种语言文字转换成另一种语言文字的权利。"
    "补齐第10条第1.15款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u14]

@[legal_model] def cconArt10U14Mapping : LegalModel.EnumerationMapping cconArt10U14Model :=
  cconArt10U14Model.mapSingleExplicit "翻译权，即将作品从一种语言文字转换成另一种语言文字的权利" [.art10_u14]

@[legal_model] def cconArt10U15Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.16"
    "（十六）汇编权，即将作品或者作品的片段通过选择或者编排，汇集成新作品的权利；").literalModel
    "第10条第1.16款（项）原文规范内容：汇编权，即将作品或者作品的片段通过选择或者编排，汇集成新作品的权利。"
    "补齐第10条第1.16款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u15]

@[legal_model] def cconArt10U15Mapping : LegalModel.EnumerationMapping cconArt10U15Model :=
  cconArt10U15Model.mapSingleExplicit "汇编权，即将作品或者作品的片段通过选择或者编排，汇集成新作品的权利" [.art10_u15]

@[legal_model] def cconArt10U16Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1.17"
    "（十七）应当由著作权人享有的其他权利。").literalModel
    "第10条第1.17款（项）原文规范内容：应当由著作权人享有的其他权利。"
    "补齐第10条第1.17款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art10_u16]

@[legal_model] def cconArt10U16Mapping : LegalModel.EnumerationMapping cconArt10U16Model :=
  cconArt10U16Model.mapSingleExplicit "应当由著作权人享有的其他权利" [.art10_u16]

@[legal_model] def cconArt10R0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "1"
    "著作权包括下列人身权和财产权：").literalModel
    "第10条第1款规定：著作权——包括发表权、署名权、修改权、保护作品完整权、复制权、发行权、出租权、展览权、表演权、放映权、广播权、信息网络传播权、摄制权、改编权、翻译权、汇编权等十七项人身权和财产权。"
    "仅核对第10条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art10_r0]

@[legal_model] def cconArt10R0Mapping : LegalModel.EnumerationMapping cconArt10R0Model :=
  cconArt10R0Model.mapSingleExplicit "著作权包括下列人身权和财产权" [.art10_r0]

@[norm_projection] def cconArt10R0Projection : LegalModel.EnumerationProjection cconArt10R0Model :=
  cconArt10R0Mapping.statement .composition "著作权"
    (decode := cconArt10R0Mapping.decodeExact "包括发表权、署名权、修改权、保护作品完整权、复制权、发行权、出租权、展览权、表演权、放映权、广播权、信息网络传播权、摄制权、改编权、翻译权、汇编权等十七项人身权和财产权"
      "著作权包括下列人身权和财产权")

@[legal_model] def cconArt10R1Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "2"
    "著作权人可以许可他人行使前款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬。").literalModel
    "第10条第2款规定：著作权人——许可他人行使前款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬。"
    "仅核对第10条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art10_r1]

@[legal_model] def cconArt10R1Mapping : LegalModel.EnumerationMapping cconArt10R1Model :=
  cconArt10R1Model.mapSingleExplicit "著作权人可以许可他人行使前款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬" [.art10_r1]

@[norm_projection] def cconArt10R1Projection : LegalModel.EnumerationProjection cconArt10R1Model :=
  cconArt10R1Mapping.statement .permission "著作权人"
    (decode := cconArt10R1Mapping.decodeExact "许可他人行使前款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬"
      "著作权人可以许可他人行使前款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬")

@[legal_model] def cconArt10R2Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 10 "3"
    "著作权人可以全部或者部分转让本条第一款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬。").literalModel
    "第10条第3款规定：著作权人——全部或者部分转让本条第一款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬。"
    "仅核对第10条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art10_r2]

@[legal_model] def cconArt10R2Mapping : LegalModel.EnumerationMapping cconArt10R2Model :=
  cconArt10R2Model.mapSingleExplicit "著作权人可以全部或者部分转让本条第一款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬" [.art10_r2]

@[norm_projection] def cconArt10R2Projection : LegalModel.EnumerationProjection cconArt10R2Model :=
  cconArt10R2Mapping.statement .permission "著作权人"
    (decode := cconArt10R2Mapping.decodeExact "全部或者部分转让本条第一款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬"
      "著作权人可以全部或者部分转让本条第一款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬")

@[legal_model] def cconArt25R0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 25 "1"
    "为实施义务教育和国家教育规划而编写出版教科书，可以不经著作权人许可，在教科书中汇编已经发表的作品片段或者短小的文字作品、音乐作品或者单幅的美术作品、摄影作品、图形作品").literalModel
    "第25条第1款规定：教科书编写出版者——不经著作权人许可，在教科书中汇编已经发表的作品片段或者短小的文字作品、音乐作品或者单幅的美术作品、摄影作品、图形作品。"
    "仅核对第25条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art25_r0]

@[legal_model] def cconArt25R0Mapping : LegalModel.EnumerationMapping cconArt25R0Model :=
  cconArt25R0Model.mapSingleExplicit "为实施义务教育和国家教育规划而编写出版教科书，可以不经著作权人许可，在教科书中汇编已经发表的作品片段或者短小的文字作品、音乐作品或者单幅的美术作品、摄影作品、图形作品"
  [.art25_r0]

@[norm_projection] def cconArt25R0Projection : LegalModel.EnumerationProjection cconArt25R0Model :=
  cconArt25R0Mapping.statement .permission "教科书编写出版者"
    (decode := cconArt25R0Mapping.decodeExact "不经著作权人许可，在教科书中汇编已经发表的作品片段或者短小的文字作品、音乐作品或者单幅的美术作品、摄影作品、图形作品"
      "为实施义务教育和国家教育规划而编写出版教科书，可以不经著作权人许可，在教科书中汇编已经发表的作品片段或者短小的文字作品、音乐作品或者单幅的美术作品、摄影作品、图形作品")
    (prerequisites := ["为实施义务教育和国家教育规划而编写出版教科书"])
    (territorialScope := some "教科书汇编")

@[legal_model] def cconArt25R1Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 25 "1"
    "但应当按照规定向著作权人支付报酬，指明作者姓名或者名称、作品名称，并且不得侵犯著作权人依照本法享有的其他权利。").literalModel
    "第25条第1款规定：教科书编写出版者——按照规定向著作权人支付报酬，指明作者姓名或者名称、作品名称，并且不得侵犯著作权人依照本法享有的其他权利。"
    "仅核对第25条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art25_r1]

@[legal_model] def cconArt25R1Mapping : LegalModel.EnumerationMapping cconArt25R1Model :=
  cconArt25R1Model.mapSingleExplicit "但应当按照规定向著作权人支付报酬，指明作者姓名或者名称、作品名称，并且不得侵犯著作权人依照本法享有的其他权利" [.art25_r1]

@[norm_projection] def cconArt25R1Projection : LegalModel.EnumerationProjection cconArt25R1Model :=
  cconArt25R1Mapping.statement .duty "教科书编写出版者"
    (decode := cconArt25R1Mapping.decodeExact "按照规定向著作权人支付报酬，指明作者姓名或者名称、作品名称，并且不得侵犯著作权人依照本法享有的其他权利"
      "但应当按照规定向著作权人支付报酬，指明作者姓名或者名称、作品名称，并且不得侵犯著作权人依照本法享有的其他权利")
    (prerequisites := ["依照前款不经许可汇编作品"])

@[legal_model] def cconArt25R2Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 25 "2"
    "前款规定适用于对与著作权有关的权利的限制。").literalModel
    "第25条第2款规定：与著作权有关的权利人——前款规定适用于对与著作权有关的权利的限制。"
    "仅核对第25条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art25_r2]

@[legal_model] def cconArt25R2Mapping : LegalModel.EnumerationMapping cconArt25R2Model :=
  cconArt25R2Model.mapSingleExplicit "前款规定适用于对与著作权有关的权利的限制" [.art25_r2]

@[norm_projection] def cconArt25R2Projection : LegalModel.EnumerationProjection cconArt25R2Model :=
  cconArt25R2Mapping.statement .other "与著作权有关的权利人"
    (decode := cconArt25R2Mapping.decodeExact "前款规定适用于对与著作权有关的权利的限制"
      "前款规定适用于对与著作权有关的权利的限制")
    (territorialScope := some "与著作权有关的权利")

@[legal_model] def cconArt26U0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 26 "2.1"
    "（一）许可使用的权利种类；").literalModel
    "第26条第2.1款（项）原文规范内容：许可使用的权利种类。"
    "补齐第26条第2.1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art26_u0]

@[legal_model] def cconArt26U0Mapping : LegalModel.EnumerationMapping cconArt26U0Model :=
  cconArt26U0Model.mapSingleExplicit "许可使用的权利种类" [.art26_u0]

@[legal_model] def cconArt26U1Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 26 "2.2"
    "（二）许可使用的权利是专有使用权或者非专有使用权；").literalModel
    "第26条第2.2款（项）原文规范内容：许可使用的权利是专有使用权或者非专有使用权。"
    "补齐第26条第2.2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art26_u1]

@[legal_model] def cconArt26U1Mapping : LegalModel.EnumerationMapping cconArt26U1Model :=
  cconArt26U1Model.mapSingleExplicit "许可使用的权利是专有使用权或者非专有使用权" [.art26_u1]

@[legal_model] def cconArt26U2Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 26 "2.3"
    "（三）许可使用的地域范围、期间；").literalModel
    "第26条第2.3款（项）原文规范内容：许可使用的地域范围、期间。"
    "补齐第26条第2.3款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art26_u2]

@[legal_model] def cconArt26U2Mapping : LegalModel.EnumerationMapping cconArt26U2Model :=
  cconArt26U2Model.mapSingleExplicit "许可使用的地域范围、期间" [.art26_u2]

@[legal_model] def cconArt26U3Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 26 "2.4"
    "（四）付酬标准和办法；").literalModel
    "第26条第2.4款（项）原文规范内容：付酬标准和办法。"
    "补齐第26条第2.4款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art26_u3]

@[legal_model] def cconArt26U3Mapping : LegalModel.EnumerationMapping cconArt26U3Model :=
  cconArt26U3Model.mapSingleExplicit "付酬标准和办法" [.art26_u3]

@[legal_model] def cconArt26U4Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 26 "2.5"
    "（五）违约责任；").literalModel
    "第26条第2.5款（项）原文规范内容：违约责任。"
    "补齐第26条第2.5款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art26_u4]

@[legal_model] def cconArt26U4Mapping : LegalModel.EnumerationMapping cconArt26U4Model :=
  cconArt26U4Model.mapSingleExplicit "违约责任" [.art26_u4]

@[legal_model] def cconArt26U5Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 26 "2.6"
    "（六）双方认为需要约定的其他内容。").literalModel
    "第26条第2.6款（项）原文规范内容：双方认为需要约定的其他内容。"
    "补齐第26条第2.6款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art26_u5]

@[legal_model] def cconArt26U5Mapping : LegalModel.EnumerationMapping cconArt26U5Model :=
  cconArt26U5Model.mapSingleExplicit "双方认为需要约定的其他内容" [.art26_u5]

@[legal_model] def cconArt26R0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 26 "1"
    "使用他人作品应当同著作权人订立许可使用合同，本法规定可以不经许可的除外。").literalModel
    "第26条第1款规定：使用他人作品的人——同著作权人订立许可使用合同。"
    "仅核对第26条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art26_r0]

@[legal_model] def cconArt26R0Mapping : LegalModel.EnumerationMapping cconArt26R0Model :=
  cconArt26R0Model.mapSingleExplicit "使用他人作品应当同著作权人订立许可使用合同，本法规定可以不经许可的除外" [.art26_r0]

@[norm_projection] def cconArt26R0Projection : LegalModel.EnumerationProjection cconArt26R0Model :=
  cconArt26R0Mapping.statement .duty "使用他人作品的人"
    (decode := cconArt26R0Mapping.decodeExact "同著作权人订立许可使用合同"
      "使用他人作品应当同著作权人订立许可使用合同，本法规定可以不经许可的除外")
    (prerequisites := ["使用他人作品"])
    (exceptions := ["本法规定可以不经许可的除外"])

@[legal_model] def cconArt26R1Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 26 "2"
    "许可使用合同包括下列主要内容：").literalModel
    "第26条第2款规定：许可使用合同当事人——许可使用合同包括下列主要内容：（一）许可使用的权利种类；（二）许可使用的权利是专有使用权或者非专有使用权；（三）许可使用的地域范围、期间；（四）付酬标准和办法；（五）违约责任；（六）双方认为需要约定的其他内容。"
    "仅核对第26条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art26_r1]

@[legal_model] def cconArt26R1Mapping : LegalModel.EnumerationMapping cconArt26R1Model :=
  cconArt26R1Model.mapSingleExplicit "许可使用合同包括下列主要内容" [.art26_r1]

@[norm_projection] def cconArt26R1Projection : LegalModel.EnumerationProjection cconArt26R1Model :=
  cconArt26R1Mapping.statement .composition "许可使用合同当事人"
    (decode := cconArt26R1Mapping.decodeExact "许可使用合同包括下列主要内容：（一）许可使用的权利种类；（二）许可使用的权利是专有使用权或者非专有使用权；（三）许可使用的地域范围、期间；（四）付酬标准和办法；（五）违约责任；（六）双方认为需要约定的其他内容"
      "许可使用合同包括下列主要内容")
    (territorialScope := some "许可使用合同内容")

@[legal_model] def cconArt27U0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 27 "2.1"
    "（一）作品的名称；").literalModel
    "第27条第2.1款（项）原文规范内容：作品的名称。"
    "补齐第27条第2.1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art27_u0]

@[legal_model] def cconArt27U0Mapping : LegalModel.EnumerationMapping cconArt27U0Model :=
  cconArt27U0Model.mapSingleExplicit "作品的名称" [.art27_u0]

@[legal_model] def cconArt27U1Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 27 "2.2"
    "（二）转让的权利种类、地域范围；").literalModel
    "第27条第2.2款（项）原文规范内容：转让的权利种类、地域范围。"
    "补齐第27条第2.2款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art27_u1]

@[legal_model] def cconArt27U1Mapping : LegalModel.EnumerationMapping cconArt27U1Model :=
  cconArt27U1Model.mapSingleExplicit "转让的权利种类、地域范围" [.art27_u1]

@[legal_model] def cconArt27U2Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 27 "2.3"
    "（三）转让价金；").literalModel
    "第27条第2.3款（项）原文规范内容：转让价金。"
    "补齐第27条第2.3款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art27_u2]

@[legal_model] def cconArt27U2Mapping : LegalModel.EnumerationMapping cconArt27U2Model :=
  cconArt27U2Model.mapSingleExplicit "转让价金" [.art27_u2]

@[legal_model] def cconArt27U3Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 27 "2.4"
    "（四）交付转让价金的日期和方式；").literalModel
    "第27条第2.4款（项）原文规范内容：交付转让价金的日期和方式。"
    "补齐第27条第2.4款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art27_u3]

@[legal_model] def cconArt27U3Mapping : LegalModel.EnumerationMapping cconArt27U3Model :=
  cconArt27U3Model.mapSingleExplicit "交付转让价金的日期和方式" [.art27_u3]

@[legal_model] def cconArt27U4Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 27 "2.5"
    "（五）违约责任；").literalModel
    "第27条第2.5款（项）原文规范内容：违约责任。"
    "补齐第27条第2.5款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art27_u4]

@[legal_model] def cconArt27U4Mapping : LegalModel.EnumerationMapping cconArt27U4Model :=
  cconArt27U4Model.mapSingleExplicit "违约责任" [.art27_u4]

@[legal_model] def cconArt27U5Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 27 "2.6"
    "（六）双方认为需要约定的其他内容。").literalModel
    "第27条第2.6款（项）原文规范内容：双方认为需要约定的其他内容。"
    "补齐第27条第2.6款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art27_u5]

@[legal_model] def cconArt27U5Mapping : LegalModel.EnumerationMapping cconArt27U5Model :=
  cconArt27U5Model.mapSingleExplicit "双方认为需要约定的其他内容" [.art27_u5]

@[legal_model] def cconArt27R0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 27 "1"
    "转让本法第十条第一款第五项至第十七项规定的权利，应当订立书面合同。").literalModel
    "第27条第1款规定：转让著作权权利的人——订立书面合同。"
    "仅核对第27条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art27_r0]

@[legal_model] def cconArt27R0Mapping : LegalModel.EnumerationMapping cconArt27R0Model :=
  cconArt27R0Model.mapSingleExplicit "转让本法第十条第一款第五项至第十七项规定的权利，应当订立书面合同" [.art27_r0]

@[norm_projection] def cconArt27R0Projection : LegalModel.EnumerationProjection cconArt27R0Model :=
  cconArt27R0Mapping.statement .duty "转让著作权权利的人"
    (decode := cconArt27R0Mapping.decodeExact "订立书面合同"
      "转让本法第十条第一款第五项至第十七项规定的权利，应当订立书面合同")
    (prerequisites := ["转让本法第十条第一款第五项至第十七项规定的权利"])

@[legal_model] def cconArt27R1Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 27 "2"
    "权利转让合同包括下列主要内容：").literalModel
    "第27条第2款规定：权利转让合同当事人——权利转让合同包括下列主要内容：（一）作品的名称；（二）转让的权利种类、地域范围；（三）转让价金；（四）交付转让价金的日期和方式；（五）违约责任；（六）双方认为需要约定的其他内容。"
    "仅核对第27条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art27_r1]

@[legal_model] def cconArt27R1Mapping : LegalModel.EnumerationMapping cconArt27R1Model :=
  cconArt27R1Model.mapSingleExplicit "权利转让合同包括下列主要内容" [.art27_r1]

@[norm_projection] def cconArt27R1Projection : LegalModel.EnumerationProjection cconArt27R1Model :=
  cconArt27R1Mapping.statement .composition "权利转让合同当事人"
    (decode := cconArt27R1Mapping.decodeExact "权利转让合同包括下列主要内容：（一）作品的名称；（二）转让的权利种类、地域范围；（三）转让价金；（四）交付转让价金的日期和方式；（五）违约责任；（六）双方认为需要约定的其他内容"
      "权利转让合同包括下列主要内容")
    (territorialScope := some "权利转让合同内容")

@[legal_model] def cconArt29R0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 29 "1"
    "许可使用合同和转让合同中著作权人未明确许可、转让的权利，未经著作权人同意，另一方当事人不得行使。").literalModel
    "第29条第1款规定：另一方当事人——行使许可使用合同和转让合同中著作权人未明确许可、转让的权利。"
    "仅核对第29条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art29_r0]

@[legal_model] def cconArt29R0Mapping : LegalModel.EnumerationMapping cconArt29R0Model :=
  cconArt29R0Model.mapSingleExplicit "许可使用合同和转让合同中著作权人未明确许可、转让的权利，未经著作权人同意，另一方当事人不得行使" [.art29_r0]

@[norm_projection] def cconArt29R0Projection : LegalModel.EnumerationProjection cconArt29R0Model :=
  cconArt29R0Mapping.statement .prohibition "另一方当事人"
    (decode := cconArt29R0Mapping.decodeExact "行使许可使用合同和转让合同中著作权人未明确许可、转让的权利"
      "许可使用合同和转让合同中著作权人未明确许可、转让的权利，未经著作权人同意，另一方当事人不得行使")
    (prerequisites := ["著作权人未明确许可、转让的权利"])
    (exceptions := ["未经著作权人同意"])

@[legal_model] def cconArt30R0Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 30 "1"
    "使用作品的付酬标准可以由当事人约定，也可以按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬。").literalModel
    "第30条第1款规定：当事人——约定使用作品的付酬标准，或者按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬。"
    "仅核对第30条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art30_r0]

@[legal_model] def cconArt30R0Mapping : LegalModel.EnumerationMapping cconArt30R0Model :=
  cconArt30R0Model.mapSingleExplicit "使用作品的付酬标准可以由当事人约定，也可以按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬" [.art30_r0]

@[norm_projection] def cconArt30R0Projection : LegalModel.EnumerationProjection cconArt30R0Model :=
  cconArt30R0Mapping.statement .permission "当事人"
    (decode := cconArt30R0Mapping.decodeExact "约定使用作品的付酬标准，或者按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬"
      "使用作品的付酬标准可以由当事人约定，也可以按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬")
    (prerequisites := ["使用作品"])

@[legal_model] def cconArt30R1Model : LegalModel (List CopyrightContractsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 30 "1"
    "当事人约定不明确的，按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬。").literalModel
    "第30条第1款规定：当事人——按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬。"
    "仅核对第30条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art30_r1]

@[legal_model] def cconArt30R1Mapping : LegalModel.EnumerationMapping cconArt30R1Model :=
  cconArt30R1Model.mapSingleExplicit "当事人约定不明确的，按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬" [.art30_r1]

@[norm_projection] def cconArt30R1Projection : LegalModel.EnumerationProjection cconArt30R1Model :=
  cconArt30R1Mapping.statement .duty "当事人"
    (decode := cconArt30R1Mapping.decodeExact "按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬"
      "当事人约定不明确的，按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬")
    (prerequisites := ["当事人约定不明确"])

end CnLaw.Semantics.CopyrightContracts
