import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第五十四至五十八条：剥夺政治权利的范围、期限与执行

2023 年修正、2024-03-01 施行的现行《中华人民共和国刑法》总则文本
（`cn_08_001`，`corpus/criminal_law_general.md`）第五十四条至第五十八条：
剥夺政治权利的四项权利范围、一般期限一至五年与管制附加期限相等、
危害国家安全罪犯应当附加、严重破坏社会秩序罪犯可以附加、
独立适用的分则依据、死刑/无期徒刑应当剥夺终身及减刑后三年至十年、
附加刑期起算与主刑执行期间效力、执行期间监督管理与禁止行使第五十四条权利。

本模块只核上述条文明列的选项、期限、起算与执行义务；具体罪名、刑罚裁量、
执行日期、主刑是否执行完毕、是否假释、是否遵守监督管理规定与是否实际行使权利
由外部事实核定。本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CriminalPoliticalRights

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为否定的通用展开"]
private theorem not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值布尔提升成立的充要条件"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 一、第五十四条：剥夺政治权利的四项权利范围 -/

@[legal_model, legal_non_action] inductive PoliticalRight where
  | electionAndStanding
  | speechPressAssemblyAssociationDemonstration
  | stateOffice
  | stateEnterpriseLeadership
  deriving DecidableEq, Repr

@[legal_model] def politicalRights : LegalModel (List PoliticalRight) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 54 "1"
       "剥夺政治权利是剥夺下列权利："
     methods := [.literal]
     conclusion := "剥夺政治权利包括四项：选举权和被选举权；言论、出版、集会、结社、游行、示威自由的权利；担任国家机关职务的权利；担任国有公司、企业、事业单位和人民团体领导职务的权利。"
     scopeNote := "只列第五十四条明列的四项权利，不扩张到其他政治权利或具体执行限制；具体权利内容与边界由外部规范核定。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 54 "1.1"
         "（一）选举权和被选举权；", .relatedProvision, "第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 54 "1.2"
         "（二）言论、出版、集会、结社、游行、示威自由的权利；", .relatedProvision, "第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 54 "1.3"
         "（三）担任国家机关职务的权利；", .relatedProvision, "第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 54 "1.4"
         "（四）担任国有公司、企业、事业单位和人民团体领导职务的权利。", .relatedProvision, "第（四）项。"⟩]
     externalFacts := ["具体权利人的身份及是否属于国有公司、企业、事业单位、人民团体等主体范围由外部核定。"] },
   [.electionAndStanding, .speechPressAssemblyAssociationDemonstration,
    .stateOffice, .stateEnterpriseLeadership]⟩

@[legal_model] def politicalRightsMapping : LegalModel.EnumerationMapping politicalRights where
  entries := [
    ("选举权和被选举权", [.electionAndStanding]),
    ("言论、出版、集会、结社、游行、示威自由的权利",
      [.speechPressAssemblyAssociationDemonstration]),
    ("担任国家机关职务的权利", [.stateOffice]),
    ("担任国有公司、企业、事业单位和人民团体领导职务的权利",
      [.stateEnterpriseLeadership])]

theorem political_rights_exact (r : PoliticalRight) :
    r ∈ politicalRights.expected ↔
      r = .electionAndStanding ∨
      r = .speechPressAssemblyAssociationDemonstration ∨
      r = .stateOffice ∨ r = .stateEnterpriseLeadership := by
  cases r <;> simp [politicalRights]

/-! ## 二、第五十五条：一般期限与管制附加的期限 -/

@[legal_model] structure GeneralTermFacts where
  /-- 是否属于第五十七条规定的情形（被判处死刑、无期徒刑或减为有期徒刑后的改期）。 -/
  governedByArt57 : FactStatus
  /-- 拟定的剥夺政治权利期限（整月）。 -/
  termMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art55GeneralTerm :
    LegalModel (GeneralTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 55 "1"
       "剥夺政治权利的期限，除本法第五十七条规定外，为一年以上五年以下。"
     methods := [.literal]
     conclusion := "除第五十七条另有规定外，剥夺政治权利的期限为一年以上五年以下；期限含一年和五年端点（12至60个月）。"
     scopeNote := "第五十七条情形由外部事实 governedByArt57 标记并适用第五十七条模型；本模型只判断非第五十七条情形下的一般期限。"
     externalFacts := ["是否属于第五十七条规定的情形，拟定剥夺政治权利期限的整月数。"] },
   fun f =>
     let generalRange := FactStatus.ofBool (decide (12 ≤ f.termMonths ∧ f.termMonths ≤ 60))
     f.governedByArt57.not.and generalRange⟩

theorem art55_general_term_iff (f : GeneralTermFacts) :
    art55GeneralTerm.expected f = .established ↔
      f.governedByArt57 = .negated ∧ 12 ≤ f.termMonths ∧ f.termMonths ≤ 60 := by
  unfold art55GeneralTerm
  simp only [FactStatus.and_eq_established_iff, not_established_iff,
    ofBool_established_iff, decide_eq_true_eq]

theorem art55_general_term_edges :
    art55GeneralTerm.expected ⟨.negated, 12⟩ = .established ∧
    art55GeneralTerm.expected ⟨.negated, 60⟩ = .established ∧
    art55GeneralTerm.expected ⟨.negated, 11⟩ = .negated ∧
    art55GeneralTerm.expected ⟨.negated, 61⟩ = .negated ∧
    art55GeneralTerm.expected ⟨.established, 60⟩ = .negated := by
  decide

@[legal_model] structure ControlAttachmentFacts where
  controlMonths : Nat
  deprivationMonths : Nat
  simultaneousExecution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55ControlAttachment :
    LegalModel (ControlAttachmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 55 "2"
       "判处管制附加剥夺政治权利的，剥夺政治权利的期限与管制的期限相等，同时执行。"
     methods := [.literal]
     conclusion := "判处管制附加剥夺政治权利的，剥夺政治权利的期限与管制期限相等，并同时执行；期限不等或未同时执行的，不符合本款。"
     scopeNote := "只核管制附加剥夺政治权利的期限相等与同时执行要求；管制期限与起算由其他规范与外部事实核定。"
     externalFacts := ["管制期限、拟附加剥夺政治权利期限的整月数，以及是否同时执行。"] },
   fun f =>
     let equalTerms := FactStatus.ofBool (decide (f.deprivationMonths = f.controlMonths))
     equalTerms.and f.simultaneousExecution⟩

theorem art55_control_attachment_iff (f : ControlAttachmentFacts) :
    art55ControlAttachment.expected f = .established ↔
      f.deprivationMonths = f.controlMonths ∧
        f.simultaneousExecution = .established := by
  unfold art55ControlAttachment
  simp only [FactStatus.and_eq_established_iff, ofBool_established_iff, decide_eq_true_eq]

theorem art55_control_attachment_edges :
    art55ControlAttachment.expected ⟨24, 24, .established⟩ = .established ∧
    art55ControlAttachment.expected ⟨24, 23, .established⟩ = .negated ∧
    art55ControlAttachment.expected ⟨24, 24, .negated⟩ = .negated := by
  decide

/-! ## 三、第五十六条：应当附加、可以附加与独立适用 -/

@[legal_model] structure AttachmentFacts where
  nationalSecurityCrime : FactStatus
  seriousPublicOrderViolentCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56Attachment :
    LegalModel (AttachmentFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 56 "1"
       "对于危害国家安全的犯罪分子应当附加剥夺政治权利；对于故意杀人、强奸、放火、爆炸、投毒、抢劫等严重破坏社会秩序的犯罪分子，可以附加剥夺政治权利。"
     methods := [.literal]
     conclusion := "危害国家安全的犯罪分子应当附加剥夺政治权利；故意杀人、强奸、放火、爆炸、投毒、抢劫等严重破坏社会秩序的犯罪分子，可以附加剥夺政治权利。前一分量记录应当附加，后一分量记录可以附加的许可范围。"
     scopeNote := "只核第五十六条第一款的两类情形；具体罪名认定、是否属于‘等严重破坏社会秩序’由外部核定；应当附加当然产生可以附加的许可逻辑，但不改变必须附加。"
     externalFacts := ["是否危害国家安全的犯罪分子，是否属于故意杀人、强奸、放火、爆炸、投毒、抢劫等严重破坏社会秩序的犯罪分子。"] },
   fun f =>
     let must := f.nationalSecurityCrime
     let may := f.nationalSecurityCrime.or f.seriousPublicOrderViolentCrime
     (must, may)⟩

theorem art56_attachment_exact (f : AttachmentFacts) :
    art56Attachment.expected f =
      (f.nationalSecurityCrime,
        f.nationalSecurityCrime.or f.seriousPublicOrderViolentCrime) := rfl

/-- 仅国安事实待核时，应当附加位必须保持未定。 -/
theorem art56_national_security_undetermined :
    (art56Attachment.expected ⟨.undetermined, .negated⟩).1 = .undetermined ∧
    (art56Attachment.expected ⟨.undetermined, .negated⟩).2 = .undetermined := by
  decide

theorem art56_attachment_iff (f : AttachmentFacts) :
    ((art56Attachment.expected f).1 = .established ↔
      f.nationalSecurityCrime = .established) ∧
    ((art56Attachment.expected f).2 = .established ↔
      f.nationalSecurityCrime = .established ∨
        f.seriousPublicOrderViolentCrime = .established) := by
  unfold art56Attachment
  simp only [either_iff]
  grind

theorem art56_attachment_edges :
    ((art56Attachment.expected ⟨.established, .negated⟩).1 = .established) ∧
    ((art56Attachment.expected ⟨.established, .negated⟩).2 = .established) ∧
    ((art56Attachment.expected ⟨.negated, .established⟩).1 = .negated) ∧
    ((art56Attachment.expected ⟨.negated, .established⟩).2 = .established) ∧
    ((art56Attachment.expected ⟨.negated, .negated⟩).2 = .negated) := by
  decide

@[legal_model] structure IndependentApplicationFacts where
  specificProvisionAuthorizes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56Independent :
    LegalModel (IndependentApplicationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 56 "2"
       "独立适用剥夺政治权利的，依照本法分则的规定。"
     methods := [.literal]
     conclusion := "独立适用剥夺政治权利须依照本法分则的规定；分则具体条文明文授权独立适用的，才具备独立适用依据。"
     scopeNote := "只核独立适用的授权前提；分则具体条文范围与独立适用的罪名由外部核对。"
     externalFacts := ["刑法分则具体条文是否规定可以独立适用剥夺政治权利。"] },
   fun f => f.specificProvisionAuthorizes⟩

theorem art56_independent_iff (f : IndependentApplicationFacts) :
    art56Independent.expected f = .established ↔
      f.specificProvisionAuthorizes = .established := by
  simp [art56Independent]

theorem art56_independent_edges :
    art56Independent.expected ⟨.established⟩ = .established ∧
    art56Independent.expected ⟨.negated⟩ = .negated := by
  decide

/-! ## 四、第五十七条：死刑、无期徒刑的终身剥夺与减刑后的改期 -/

@[legal_model] structure DeathOrLifeFacts where
  deathSentence : FactStatus
  lifeSentence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57LifeDeprivation :
    LegalModel (DeathOrLifeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 57 "1"
       "对于被判处死刑、无期徒刑的犯罪分子，应当剥夺政治权利终身。"
     methods := [.literal]
     conclusion := "被判处死刑或者无期徒刑的犯罪分子，应当剥夺政治权利终身；死刑、无期徒刑任一成立即触发本款。"
     scopeNote := "只核第五十七条第一款的终身剥夺；死刑缓期执行与无期徒刑减为有期徒刑后的改期见第五十七条第二款模型。"
     externalFacts := ["是否被判处死刑或无期徒刑。"] },
   fun f => f.deathSentence.or f.lifeSentence⟩

theorem art57_life_iff (f : DeathOrLifeFacts) :
    art57LifeDeprivation.expected f = .established ↔
      f.deathSentence = .established ∨ f.lifeSentence = .established := by
  simp [art57LifeDeprivation, either_iff]

@[legal_model] structure CommutedTermFacts where
  /-- 死刑缓期执行减为有期徒刑，或者无期徒刑减为有期徒刑。 -/
  commutedToFixedTerm : FactStatus
  /-- 改期后的附加剥夺政治权利期限（整月）。 -/
  newTermMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art57CommutedTerm :
    LegalModel (CommutedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 57 "2"
       "在死刑缓期执行减为有期徒刑或者无期徒刑减为有期徒刑的时候，应当把附加剥夺政治权利的期限改为三年以上十年以下。"
     methods := [.literal]
     conclusion := "死刑缓期执行减为有期徒刑或者无期徒刑减为有期徒刑时，附加剥夺政治权利的期限改为三年以上十年以下；期限含三年和十年端点（36至120个月）。"
     scopeNote := "只核第五十七条第二款的改期范围；减刑程序、实际减刑裁定日与主刑刑期另核。"
     externalFacts := ["是否由死刑缓期执行或者无期徒刑减为有期徒刑，改期后的剥夺政治权利期限整月数。"] },
   fun f =>
     let inRange := FactStatus.ofBool (decide (36 ≤ f.newTermMonths ∧ f.newTermMonths ≤ 120))
     f.commutedToFixedTerm.and inRange⟩

theorem art57_commuted_term_iff (f : CommutedTermFacts) :
    art57CommutedTerm.expected f = .established ↔
      f.commutedToFixedTerm = .established ∧
        36 ≤ f.newTermMonths ∧ f.newTermMonths ≤ 120 := by
  unfold art57CommutedTerm
  simp only [FactStatus.and_eq_established_iff, ofBool_established_iff, decide_eq_true_eq]

theorem art57_commuted_term_edges :
    art57CommutedTerm.expected ⟨.established, 36⟩ = .established ∧
    art57CommutedTerm.expected ⟨.established, 120⟩ = .established ∧
    art57CommutedTerm.expected ⟨.established, 35⟩ = .negated ∧
    art57CommutedTerm.expected ⟨.established, 121⟩ = .negated ∧
    art57CommutedTerm.expected ⟨.negated, 60⟩ = .negated := by
  decide

/-! ## 五、第五十八条：刑期起算、主刑期间效力与执行期间义务 -/

@[legal_model] structure StartFacts where
  /-- 徒刑、拘役执行完毕之日（日序号）。 -/
  sentenceCompletedDay : Nat
  /-- 假释之日（日序号）。 -/
  paroleDay : Nat
  /-- 是否从假释之日起算；否定表示从徒刑、拘役执行完毕之日起算。 -/
  fromParole : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58StartDay :
    LegalModel (StartFacts → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 58 "1"
       "附加剥夺政治权利的刑期，从徒刑、拘役执行完毕之日或者从假释之日起计算；剥夺政治权利的效力当然施用于主刑执行期间。"
     methods := [.literal]
     conclusion := "附加剥夺政治权利的刑期从徒刑、拘役执行完毕之日或者从假释之日起计算；从假释起算时以假释之日为起点，否则以执行完毕之日为起点。"
     scopeNote := "只核第五十八条第一款的起算日选择；执行完毕日、假释日及是否存在假释由外部事实核定。日期为同一尺度日序号，不自行换算日历。"
     assumptions := ["sentenceCompletedDay 与 paroleDay 为同一日序号尺度；两日相等时任一路径给出相同起算日。"],
     externalFacts := ["徒刑、拘役执行完毕之日，假释之日，是否从假释之日起算。"] },
   fun f =>
     match f.fromParole with
     | .established => some f.paroleDay
     | .negated => some f.sentenceCompletedDay
     | .undetermined =>
       if f.sentenceCompletedDay = f.paroleDay then some f.sentenceCompletedDay else none⟩

theorem art58_start_day_iff (f : StartFacts) :
    (f.fromParole = .established →
      art58StartDay.expected f = some f.paroleDay) ∧
    (f.fromParole = .negated →
      art58StartDay.expected f = some f.sentenceCompletedDay) ∧
    (f.fromParole = .undetermined →
      (f.sentenceCompletedDay = f.paroleDay →
        art58StartDay.expected f = some f.sentenceCompletedDay) ∧
      (f.sentenceCompletedDay ≠ f.paroleDay → art58StartDay.expected f = none)) := by
  unfold art58StartDay
  constructor
  · intro h
    simp [h]
  · constructor
    · intro h
      simp [h]
    · intro h
      constructor
      · intro hd
        simp [h, hd]
      · intro hd
        simp [h, hd]

@[legal_model] structure EffectDuringMainFacts where
  mainSentenceExecuting : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58EffectDuringMain :
    LegalModel (EffectDuringMainFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 58 "1"
       "剥夺政治权利的效力当然施用于主刑执行期间。"
     methods := [.literal]
     conclusion := "剥夺政治权利的效力当然施用于主刑执行期间；处于主刑执行期间即产生该效力。"
     scopeNote := "只核第五十八条第一款后段的效力期间；主刑是否正在执行由外部事实核定。"
     externalFacts := ["主刑是否正在执行期间。"] },
   fun f => f.mainSentenceExecuting⟩

theorem art58_effect_during_main_iff (f : EffectDuringMainFacts) :
    art58EffectDuringMain.expected f = .established ↔
      f.mainSentenceExecuting = .established := by
  simp [art58EffectDuringMain]

@[legal_model] structure ComplianceFacts where
  /-- 遵守法律、行政法规和国务院公安部门有关监督管理的规定，服从监督。 -/
  obeysSupervision : FactStatus
  /-- 是否行使第五十四条规定的权利。 -/
  exercisesArticle54Right : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58Compliance :
    LegalModel (ComplianceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 58 "2"
       "被剥夺政治权利的犯罪分子，在执行期间，应当遵守法律、行政法规和国务院公安部门有关监督管理的规定，服从监督；不得行使本法第五十四条规定的各项权利。"
     methods := [.literal]
     conclusion := "被剥夺政治权利的犯罪分子在执行期间应当遵守法律、行政法规和国务院公安部门有关监督管理的规定并服从监督，不得行使第五十四条规定的各项权利；两项义务任一不满足即不符合本款。"
     scopeNote := "只核第五十八条第二款两项义务的合规状态；具体监督管理规定、是否实际行使权利与违反后果由外部规范核定。"
     externalFacts := ["执行期间是否遵守法律、行政法规和监督管理规定并服从监督，是否行使第五十四条规定的权利。"] },
   fun f => f.obeysSupervision.and f.exercisesArticle54Right.not⟩

theorem art58_compliance_iff (f : ComplianceFacts) :
    art58Compliance.expected f = .established ↔
      f.obeysSupervision = .established ∧
        f.exercisesArticle54Right = .negated := by
  unfold art58Compliance
  simp only [FactStatus.and_eq_established_iff, not_established_iff]

theorem art58_compliance_exact (f : ComplianceFacts) :
    art58Compliance.expected f =
      f.obeysSupervision.and f.exercisesArticle54Right.not := rfl

/-- 服从监督已证、是否行使权利未知时必须保持未定，不能折为违反。 -/
theorem art58_compliance_negated_iff (f : ComplianceFacts) :
    art58Compliance.expected f = .negated ↔
      f.obeysSupervision = .negated ∨
        f.exercisesArticle54Right = .established := by
  simp [art58Compliance, and_negated_iff, not_negated_iff]

theorem art58_compliance_edges :
    art58Compliance.expected ⟨.established, .negated⟩ = .established ∧
    art58Compliance.expected ⟨.established, .established⟩ = .negated ∧
    art58Compliance.expected ⟨.negated, .negated⟩ = .negated ∧
    art58Compliance.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号与主要辅助来源，防止条文错位。
example :
    [(politicalRights.reading.source.provision.article.base,
        politicalRights.reading.source.provision.paragraph),
      (art55GeneralTerm.reading.source.provision.article.base,
        art55GeneralTerm.reading.source.provision.paragraph),
      (art55ControlAttachment.reading.source.provision.article.base,
        art55ControlAttachment.reading.source.provision.paragraph),
      (art56Attachment.reading.source.provision.article.base,
        art56Attachment.reading.source.provision.paragraph),
      (art56Independent.reading.source.provision.article.base,
        art56Independent.reading.source.provision.paragraph),
      (art57LifeDeprivation.reading.source.provision.article.base,
        art57LifeDeprivation.reading.source.provision.paragraph),
      (art57CommutedTerm.reading.source.provision.article.base,
        art57CommutedTerm.reading.source.provision.paragraph),
      (art58StartDay.reading.source.provision.article.base,
        art58StartDay.reading.source.provision.paragraph),
      (art58EffectDuringMain.reading.source.provision.article.base,
        art58EffectDuringMain.reading.source.provision.paragraph),
      (art58Compliance.reading.source.provision.article.base,
        art58Compliance.reading.source.provision.paragraph)].map (fun p => (p.1, p.2)) =
      [(54, "1"), (55, "1"), (55, "2"), (56, "1"), (56, "2"), (57, "1"), (57, "2"),
       (58, "1"), (58, "1"), (58, "2")] := rfl

example :
    [politicalRights.reading, art55GeneralTerm.reading, art55ControlAttachment.reading,
      art56Attachment.reading, art56Independent.reading, art57LifeDeprivation.reading,
      art57CommutedTerm.reading, art58StartDay.reading, art58EffectDuringMain.reading,
      art58Compliance.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[(54, "1.1"), (54, "1.2"), (54, "1.3"), (54, "1.4")],
       [], [], [], [], [], [], [], [], []] := rfl

end CnLaw.Semantics.CriminalPoliticalRights
