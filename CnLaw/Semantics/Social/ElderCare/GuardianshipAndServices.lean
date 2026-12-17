import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国老年人权益保障法》监护与养老服务
2018-12-29 第三次修正并施行。第2、30、33、53条核对对象，第26条区分
事先协商与后来履职，第43、48、46、79条核对机构服务及责任事由。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_3c63a2ea4deb48c3810cfe7390a591e8.html

每次核对同一人、同一机构在相应时点的事实。否定只及所问要件。
未核定或证据相互冲突的单项事实用未定表示。
-/

namespace CnLaw.Semantics.Social.ElderCare.GuardianshipAndServices
open CnLaw CnLaw.Organization

@[legal_auxiliary "把三值析取的肯定结果展开成两个可分别核对的条件"]
private theorem eitherEstablished (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def elder : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 2, "1"⟩,
        "本法所称老年人是指六十周岁以上的公民。"⟩
     methods := [.literal]
     conclusion := "以上含本数，同时核对公民身份。"
     scopeNote := "只认定本法定义，不推断其他法律的年龄范围。"
     externalFacts := ["核定的已满周岁数及公民身份。"] },
   fun age citizen => citizen.and (match age with
     | none => .undetermined
     | some n => .ofBool (decide (60 ≤ n)))⟩

theorem elder_iff (age : Option Nat) (c : FactStatus) :
    elder.expected age c = .established ↔
      c = .established ∧ ∃ n, age = some n ∧ 60 ≤ n := by
  cases age with
  | none => simp [elder, FactStatus.and_eq_established_iff]
  | some n =>
    by_cases h : 60 ≤ n <;> simp [elder, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

@[legal_model] def nursing :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 30, "2"⟩,
        "对生活长期不能自理、经济困难的老年人，地方各级人民政府应当根据其失能程度等情况给予护理补贴。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨elder.reading.source, .relatedProvision, "采用本法老年人范围。"⟩]
     conclusion := "长期不能自理与经济困难须同时具备，地方各级人民政府据失能程度等给予护理补贴。"
     scopeNote := "仅核给付对象，不定补贴金额。"
     externalFacts := ["周岁、公民身份、生活长期不能自理及经济困难。"] },
   fun age c dependent hardship => (elder.expected age c).and (dependent.and hardship)⟩

theorem nursing_iff (a : Option Nat) (c d h : FactStatus) :
    nursing.expected a c d h = .established ↔
      (c = .established ∧ ∃ n, a = some n ∧ 60 ≤ n) ∧ d = .established ∧ h = .established := by
  simp only [nursing, FactStatus.and_eq_established_iff, elder_iff]

@[legal_model] def allowanceTarget : LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 33, "2"⟩,
        "国家鼓励地方建立八十周岁以上低收入老年人高龄津贴制度。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨elder.reading.source, .relatedProvision, "高龄津贴拟覆盖的老年人。"⟩]
     conclusion := "八十周岁以上包含八十，另须低收入。"
     scopeNote := "只核国家鼓励地方建立制度所指对象，不据此判定请求权。"
     externalFacts := ["周岁、公民身份、低收入。"] },
   fun age c low => (elder.expected age c).and (low.and (match age with
     | none => .undetermined
     | some n => .ofBool (decide (80 ≤ n))))⟩

@[legal_model] def equalTreatment :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 53, "2"⟩,
        "对常住在本行政区域内的外埠老年人给予同等优待。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨elder.reading.source, .relatedProvision, "对外埠老年人仍适用本法定义。"⟩]
     conclusion := "外埠且在本行政区域常住的老年人享受同等优待。"
     scopeNote := "只查同等待遇，不决定某项地方优待的具体资格。"
     externalFacts := ["周岁、公民身份、外埠身份及本地常住事实。"] },
   fun age c outside resident => (elder.expected age c).and (outside.and resident)⟩

theorem equal_iff (a : Option Nat) (c o r : FactStatus) :
    equalTreatment.expected a c o r = .established ↔
      (c = .established ∧ ∃ n, a = some n ∧ 60 ≤ n) ∧ o = .established ∧ r = .established := by
  simp only [equalTreatment, FactStatus.and_eq_established_iff, elder_iff]

theorem age_edges (c l : FactStatus) :
    elder.expected (some 59) c = .negated ∧ elder.expected (some 60) c = c ∧
    elder.expected (some 61) c = c ∧ allowanceTarget.expected (some 79) c l = .negated ∧
    allowanceTarget.expected (some 80) c l = c.and l ∧
    allowanceTarget.expected (some 81) c l = c.and l := by
  cases c <;> cases l <;> decide

theorem age_unknown (c d h : FactStatus) :
    elder.expected none c = c.and .undetermined ∧
    nursing.expected none c d h = (c.and .undetermined).and (d.and h) ∧
    equalTreatment.expected none c d h = (c.and .undetermined).and (d.and h) ∧
    allowanceTarget.expected none c h = (c.and h).and .undetermined := by
  cases c <;> cases d <;> cases h <;> decide

theorem before_eighty (n : Nat) (h : 60 ≤ n) (u : n < 80) (low : FactStatus) :
    nursing.expected (some n) .established .established .established = .established ∧
    equalTreatment.expected (some n) .established .established .established = .established ∧
    allowanceTarget.expected (some n) .established low = .negated := by
  cases low <;> simp [nursing, equalTreatment, allowanceTarget, elder, h, Nat.not_le.mpr u,
    FactStatus.ofBool, FactStatus.and]

@[legal_model, legal_non_action] inductive Candidate where
  | relative  -- 近亲属
  | individual  -- 个人
  | organization  -- 组织
  deriving DecidableEq, Repr

@[legal_model] def candidates : LegalModel (List Candidate) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 26, "1"⟩,
        "近亲属或者其他与自己关系密切、愿意承担监护责任的个人、组织"⟩
     methods := [.literal]
     conclusion := "个人指近亲属以外的个人，其他个人与组织均须核关系及意愿。"
     scopeNote := "仅列本分句的类别，具体适用条件另核。" },
   [.relative, .individual, .organization]⟩

@[legal_model] def candidatesMapping : LegalModel.EnumerationMapping candidates where
  entries := [("近亲属", [.relative]), ("个人", [.individual]), ("组织", [.organization])]

/-- 以已属本法老年人的协商者为对象。核对双方协商确定的事实条件。 -/
@[legal_model] def agreement :
    LegalModel (FactStatus → Option Candidate → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 26, "1"⟩,
        "具备完全民事行为能力的老年人，可以在近亲属或者其他与自己关系密切、愿意承担监护责任的个人、组织中协商确定自己的监护人。"⟩
     methods := [.literal]
     conclusion := "协商确定须本人当时具备完全行为能力、双方达成合意。近亲属以外另核关系密切。"
     scopeNote := "意愿是双方合意的一部分。只查本款事实，不判断书面形式、效力或嗣后解除。"
     externalFacts := ["当时完全民事行为能力、候选类别、关系密切、愿承担责任、本人同意该人选。"] },
   fun full candidate close willing assent =>
     let relation := match candidate with
       | some .relative => FactStatus.established
       | some .individual | some .organization => close
       | none => FactStatus.undetermined.or close
     (full.and relation).and (willing.and assent)⟩

theorem nonrelative_iff (k : Candidate) (hk : k ≠ .relative) (f c w a : FactStatus) :
    agreement.expected f (some k) c w a = .established ↔
      (f = .established ∧ c = .established) ∧ w = .established ∧ a = .established := by
  cases k <;> simp_all [agreement, FactStatus.and_eq_established_iff]

theorem kinship_matters (close : FactStatus) :
    agreement.expected .established (some .relative) close .established .established = .established ∧
    agreement.expected .established none close .established .established =
      FactStatus.undetermined.or close := by
  cases close <;> decide

@[legal_model, legal_non_action] inductive Loss where
  | total  -- 丧失
  | partialLoss  -- 部分丧失
  deriving DecidableEq, Repr

@[legal_model] def losses : LegalModel (List Loss) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 26, "1"⟩,
        "丧失或者部分丧失民事行为能力"⟩
     methods := [.literal]
     conclusion := "丧失与部分丧失均为履职触发情形。"
     scopeNote := "仅列本分句的类别，具体适用条件另核。" },
   [.total, .partialLoss]⟩

@[legal_model] def lossesMapping : LegalModel.EnumerationMapping losses where
  entries := [("丧失", [.total]), ("部分丧失", [.partialLoss])]

@[legal_model] def referralLosses : LegalModel (List Loss) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 26, "2"⟩,
        "丧失或者部分丧失民事行为能力"⟩
     methods := [.literal]
     conclusion := "转致同样包括全部与部分丧失。"
     scopeNote := "只列转致涉及的能力状态。" }, [.total, .partialLoss]⟩

@[legal_model] def referralLossesMapping : LegalModel.EnumerationMapping referralLosses where
  entries := [("丧失", [.total]), ("部分丧失", [.partialLoss])]

/-- 两项输出依次为事先确定的监护人履职、转依有关法律确定。 -/
@[legal_model] def guardianship : LegalModel ((Loss → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 26, "2"⟩,
        "老年人未事先确定监护人的，其丧失或者部分丧失民事行为能力时，依照有关法律的规定确定监护人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_012", "2018-12-29", 26, "1"⟩,
        "监护人在老年人丧失或者部分丧失民事行为能力时，依法承担监护责任。"⟩, .relatedProvision, "履职与转致共用能力丧失条件。"⟩]
     conclusion := "丧失或部分丧失能力时按事先确定情况分流。不能查明事先确定的，不径行转致。"
     scopeNote := "不以协商事实代替依法确定。已解除、失效等须先核定适用路径，不能确认时输入未定。"
     externalFacts := ["同一时点全部丧失、部分丧失民事行为能力的分别认定（两者同时肯定视为冲突）、此前是否已依法确定监护人。"] },
   fun state prior =>
     if state .total = .established ∧ state .partialLoss = .established then
       (.undetermined, .undetermined)
     else
       let loss := (state .total).or (state .partialLoss)
       (loss.and prior, loss.and prior.not)⟩

theorem routes (state : Loss → FactStatus) (prior : FactStatus) :
    let trigger := (state .total = .established ∨ state .partialLoss = .established) ∧
      ¬ (state .total = .established ∧ state .partialLoss = .established)
    ((guardianship.expected state prior).1 = .established ↔ trigger ∧ prior = .established) ∧
    ((guardianship.expected state prior).2 = .established ↔ trigger ∧ prior = .negated) := by
  cases ht : state .total <;> cases hp : state .partialLoss <;> cases prior <;>
    simp [guardianship, ht, hp, FactStatus.or, FactStatus.not, FactStatus.and]

theorem prior_unknown (state : Loss → FactStatus) (prior : FactStatus) :
    guardianship.expected state .undetermined =
      (if state .total = .negated ∧ state .partialLoss = .negated then (.negated, .negated)
       else (.undetermined, .undetermined)) ∧
    guardianship.expected (fun _ => .established) prior = (.undetermined, .undetermined) := by
  cases ht : state .total <;> cases hp : state .partialLoss <;>
    simp [guardianship, ht, hp, FactStatus.or, FactStatus.not, FactStatus.and]

/-- 同一设立事项只取一种性质，分类冲突或未查明时为 none。 -/
@[legal_model, legal_non_action] inductive Kind where
  | publicBenefit  -- 公益性
  | commercial  -- 经营性
  deriving DecidableEq

@[legal_model] def publicBenefitKinds : LegalModel (List Kind) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 43, "1"⟩,
        "公益性养老机构"⟩
     methods := [.literal]
     conclusion := "本款适用公益性养老机构。"
     scopeNote := "仅定位机构性质，登记事实另查。" }, [.publicBenefit]⟩

@[legal_model] def publicBenefitMapping : LegalModel.EnumerationMapping publicBenefitKinds where
  entries := [("公益性养老机构", [.publicBenefit])]

@[legal_model] def commercialKinds : LegalModel (List Kind) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 43, "2"⟩,
        "经营性养老机构"⟩
     methods := [.literal]
     conclusion := "本款适用经营性养老机构。"
     scopeNote := "仅定位机构性质，登记事实另查。" }, [.commercial]⟩

@[legal_model] def commercialMapping : LegalModel.EnumerationMapping commercialKinds where
  entries := [("经营性养老机构", [.commercial])]

/-- 依次返回登记后可开展服务的依据、已登记而尚未备案的状态。 -/
@[legal_model] def commencement :
    LegalModel (Option Kind → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 43, "3"⟩,
        "养老机构登记后即可开展服务活动，并向县级以上人民政府民政部门备案。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_012", "2018-12-29", 43, "1"⟩,
        "设立公益性养老机构，应当依法办理相应的登记。"⟩, .relatedProvision, "公益性查依法相应登记。"⟩,
       ⟨⟨⟨.registered "cn_06_012", "2018-12-29", 43, "2"⟩,
        "设立经营性养老机构，应当在市场监督管理部门办理登记。"⟩, .relatedProvision, "经营性查市场监督管理部门登记。"⟩]
     conclusion := "按性质选择登记路径。登记后即可服务，仍须向县级以上人民政府民政部门备案。"
     scopeNote := "未备案不等于逾期。只查本条依据，不推定其他准入条件均满足。"
     externalFacts := ["机构性质、公益性相应登记、经营性市场监管登记、向法定部门备案。"] },
   fun kind publicReg marketReg filed =>
     let assess := fun (reg : FactStatus) => (reg, reg.and filed.not)
     match kind with
     | some .publicBenefit => assess publicReg
     | some .commercial => assess marketReg
     | none => (.undetermined, .undetermined)⟩

theorem filing_separate (p m f : FactStatus) :
    commencement.expected (some .publicBenefit) p m f = (p, p.and f.not) ∧
    commencement.expected (some .commercial) p m f = (m, m.and f.not) ∧
    commencement.expected none p m f = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

theorem registration_before_filing (k : Kind) (other : FactStatus) :
    commencement.expected (some k) (if k = .publicBenefit then .established else other)
      (if k = .commercial then .established else other) .negated = (.established, .established) := by
  cases k <;> rfl

/-- 同一份协议，核双方签约对象及内容。未签却断言该协议已明确内容时保留未定。 -/
@[legal_model] def serviceAgreement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 48, "1"⟩,
        "养老机构应当与接受服务的老年人或者其代理人签订服务协议，明确双方的权利、义务。"⟩
     methods := [.literal]
     conclusion := "养老机构与接受服务的老年人或其代理人签约，须兼明双方权利和义务。"
     scopeNote := "只核本款要求。没有该协议时两项内容均应为否或未核。不判断合同效力。"
     externalFacts := ["与本人签、与其代理人签、明确双方权利、明确双方义务。"] },
   fun self agent rights duties =>
     let signed := self.or agent
     if signed = .negated ∧ rights.or duties = .established then .undetermined
     else signed.and (rights.and duties)⟩

theorem agreement_iff (s a r d : FactStatus) :
    serviceAgreement.expected s a r d = .established ↔
      (s = .established ∨ a = .established) ∧ r = .established ∧ d = .established := by
  cases s <;> cases a <;> cases r <;> cases d <;> decide

theorem inconsistent_document (d : FactStatus) :
    serviceAgreement.expected .negated .negated .established d = .undetermined ∧
    serviceAgreement.expected .negated .negated d .established = .undetermined := by
  cases d <;> decide

/-- 机构办理手续、对特定收住者安置、有关部门协助该安置。 -/
@[legal_model] structure Duties where
  formalities : FactStatus
  placement : FactStatus
  assistance : FactStatus
  deriving DecidableEq

@[legal_model] def transition : LegalModel (FactStatus → FactStatus → FactStatus → Duties) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 46, "1"⟩,
        "养老机构变更或者终止的，应当妥善安置收住的老年人，并依照规定到有关部门办理手续。有关部门应当为养老机构妥善安置老年人提供帮助。"⟩
     methods := [.literal]
     conclusion := "变更、终止任一即须依规办手续。对所收住的老年人须妥善安置，有关部门应提供帮助。"
     scopeNote := "后两项针对所查个人，不判断机构对其他人的义务或实际履行情况。"
     externalFacts := ["养老机构变更、终止、该老年人已被收住。"] },
   fun change stop admitted =>
     let event := change.or stop
     ⟨event, event.and admitted, event.and admitted⟩⟩

theorem placement_iff (c t a : FactStatus) :
    (transition.expected c t a).placement = .established ↔
      (c = .established ∨ t = .established) ∧ a = .established := by
  simp only [transition, FactStatus.and_eq_established_iff, eitherEstablished]

theorem either_event (other admitted : FactStatus) :
    transition.expected .established other admitted = ⟨.established, admitted, admitted⟩ ∧
    transition.expected other .established admitted = ⟨.established, admitted, admitted⟩ := by
  cases other <;> cases admitted <;> decide

@[legal_model, legal_non_action] inductive Actor where
  | provider  -- 养老机构
  | staff  -- 工作人员
  deriving DecidableEq, Repr

@[legal_model] def actors : LegalModel (List Actor) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 79, "1"⟩,
        "养老机构及其工作人员"⟩
     methods := [.literal]
     conclusion := "养老机构和该机构工作人员均为本条主体。"
     scopeNote := "仅列本分句的类别，具体适用条件另核。" },
   [.provider, .staff]⟩

@[legal_model] def actorsMapping : LegalModel.EnumerationMapping actors where
  entries := [("养老机构", [.provider]), ("工作人员", [.staff])]

/-- 同一行为的三类侵害及未按约服务事实。主体不符或不明用 none。 -/
@[legal_model] structure Incident where
  actor : Option Actor
  personal : FactStatus
  property : FactStatus
  otherInterest : FactStatus
  breach : FactStatus

@[legal_model] def infringement : LegalModel (Incident → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 48, "2"⟩,
        "养老机构及其工作人员不得以任何方式侵害老年人的权益。"⟩
     methods := [.literal]
     conclusion := "任何方式侵害老年人权益均在禁止之列。"
     scopeNote := "其他权益也受本款保护。未按约服务是否另构成侵害须据事实核对。"
     externalFacts := ["主体及人身、财产、其他权益受侵害的认定。"] },
   fun i => match i.actor with
     | none => .undetermined
     | some _ => (i.personal.or i.property).or i.otherInterest⟩

/-- 依次列出原文行为条件、主体核实后的责任事由、另构成犯罪时的刑责转致。 -/
@[legal_model] structure Grounds where
  conduct : FactStatus
  applicable : FactStatus
  criminalReferral : FactStatus
  deriving DecidableEq

/-- 左为分别保护，右为要求同时侵害的对照假设。两路共用同一事实。 -/
@[legal_model] def responsibility : LegalModel (Incident → FactStatus → Grounds × Grounds) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 79, "1"⟩,
        "养老机构及其工作人员侵害老年人人身和财产权益，或者未按照约定提供服务的，依法承担民事责任；有关主管部门依法给予行政处罚；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨infringement.reading.source, .relatedProvision, "不限侵害方式，支持分别保护。"⟩]
     conclusion := "并列保护两类权益，另以同时侵害作对照。未按约服务独立触发。构成犯罪另核。"
     scopeNote := "仅识别民事责任及行政处罚的共同事由和刑责转致，不直接定责量罚。右侧仅作研究对照。"
     externalFacts := ["行为人身份、两类侵害、未按约服务、该行为是否构成犯罪。"] },
   fun i crime =>
     let assess := fun (injury : FactStatus) =>
       let ground := injury.or i.breach
       match i.actor with
       | none => Grounds.mk ground .undetermined .undetermined
       | some _ => Grounds.mk ground ground (ground.and crime)
     (assess (i.personal.or i.property), assess (i.personal.and i.property))⟩

theorem outside_actor (p f o b crime : FactStatus) :
    let i : Incident := ⟨none, p, f, o, b⟩
    infringement.expected i = .undetermined ∧
    responsibility.expected i crime =
      (⟨(p.or f).or b, .undetermined, .undetermined⟩,
       ⟨(p.and f).or b, .undetermined, .undetermined⟩) := by
  exact ⟨rfl, rfl⟩

theorem breach_suffices (k : Actor) (p f o crime : FactStatus) :
    responsibility.expected ⟨some k, p, f, o, .established⟩ crime =
      (⟨.established, .established, crime⟩, ⟨.established, .established, crime⟩) := by
  cases p <;> cases f <;> cases crime <;> rfl

/-- 单独侵害人身而无服务违约时，是否要求财产同时受损会改变结果。 -/
theorem single_injury (k : Actor) (crime : FactStatus) :
    Interpretation.DisagreeOn
      (fun i : Incident => i.actor = some k ∧ i.personal = .established ∧
        i.property = .negated ∧ i.breach = .negated ∧ infringement.expected i = .established)
      (fun i => (responsibility.expected i crime).1.applicable = .established)
      (fun i => (responsibility.expected i crime).2.applicable = .established) := by
  exact ⟨⟨some k, .established, .negated, .negated, .negated⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by intro h; cases h⟩⟩

theorem other_interest (k : Actor) (crime : FactStatus) :
    let i : Incident := ⟨some k, .negated, .negated, .established, .negated⟩
    infringement.expected i = .established ∧
    (responsibility.expected i crime).1.applicable = .negated := by
  exact ⟨rfl, rfl⟩

-- 将主引与跨款辅引分别同核过的条款表比较，防止计算不变而出处错位。
example :
    [elder.reading.source,
     nursing.reading.source,
     allowanceTarget.reading.source,
     equalTreatment.reading.source,
     candidates.reading.source,
     agreement.reading.source,
     losses.reading.source,
     referralLosses.reading.source,
     guardianship.reading.source,
     publicBenefitKinds.reading.source,
     commercialKinds.reading.source,
     commencement.reading.source,
     serviceAgreement.reading.source,
     transition.reading.source,
     actors.reading.source,
     infringement.reading.source,
     responsibility.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(2,"1"), (30,"2"), (33,"2"), (53,"2"), (26,"1"), (26,"1"), (26,"1"), (26,"2"),
     (26,"2"), (43,"1"), (43,"2"), (43,"3"), (48,"1"), (46,"1"), (79,"1"), (48,"2"), (79,"1")] := by
  rfl

example :
    (guardianship.reading.supporting ++ commencement.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(26,"1"), (43,"1"), (43,"2")] := by
  rfl

end CnLaw.Semantics.Social.ElderCare.GuardianshipAndServices
