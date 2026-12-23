import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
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

/-! ## NormVerify 逐条原文—规则机器对照投影（第2、26、30、33、43、46、48、53、79条） -/

@[legal_model, legal_non_action] inductive ElderCareRuleClause where
  | art2ElderDefinition
  | art30p1LongTermCareWork
  | art30p2NursingSubsidy
  | art33p1ElderWelfareSystem
  | art33p2OldAgeAllowanceEncouragement
  | art33p3FamilyPlanningSupport
  | art33p4RuralCollectiveBase
  | art43p3CivilAffairsFiling
  | art46InstitutionPlacementAndFormalities
  | art46DepartmentAssistance
  | art48p1ServiceAgreementDuty
  | art48p2NoInfringementBar
  | art53p1PreferentialMeasures
  | art53p2NonLocalEqualTreatment
  deriving DecidableEq, Repr

@[legal_model] def art2Scope : LegalModel (List ElderCareRuleClause) :=
  ⟨elder.reading, [.art2ElderDefinition]⟩

@[legal_model] def art2Map : LegalModel.EnumerationMapping art2Scope :=
  art2Scope.mapSingleExplicit "本法所称老年人是指六十周岁以上的公民" [.art2ElderDefinition]

@[norm_projection] def art2Proj : LegalModel.EnumerationProjection art2Scope :=
  art2Map.statement .composition "老年人"
    (quantityConstraint := some "六十周岁以上")

@[legal_model] def art26p1AgreeScope : LegalModel (List Candidate) :=
  ⟨agreement.reading, [.relative, .individual, .organization]⟩

@[legal_model] def art26p1AgreeMap : LegalModel.EnumerationMapping art26p1AgreeScope :=
  art26p1AgreeScope.mapAtoms
    [("具备完全民事行为能力的老年人，可以在近亲属", .relative),
     ("或者其他与自己关系密切、愿意承担监护责任的个人", .individual),
     ("组织中协商确定自己的监护人", .organization)]

theorem art26p1AgreeMap_decode_pinned :
    art26p1AgreeMap.decode "具备完全民事行为能力的老年人，可以在近亲属" = some [.relative] ∧
    art26p1AgreeMap.decode "或者其他与自己关系密切、愿意承担监护责任的个人" = some [.individual] ∧
    art26p1AgreeMap.decode "组织中协商确定自己的监护人" = some [.organization] := by
  simp [art26p1AgreeMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art26p1AgreeProj : LegalModel.EnumerationProjection art26p1AgreeScope :=
  art26p1AgreeMap.statement .permission "具备完全民事行为能力的老年人"
    (decode := fun text => do
      guard (text == "在近亲属或者其他与自己关系密切、愿意承担监护责任的个人、组织中协商确定自己的监护人")
      return art26p1AgreeScope.expected)
    (prerequisites := ["具备完全民事行为能力"])

@[legal_model] def art26p1DutyScope : LegalModel (List Loss) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 26) "1"
    "监护人在老年人丧失或者部分丧失民事行为能力时，依法承担监护责任。").literalModel
    "监护人在老年人丧失或者部分丧失民事行为能力时，依法承担监护责任。"
    "对应第26条第1款后句监护人履职义务。"
    [.total, .partialLoss]

@[legal_model] def art26p1DutyMap : LegalModel.EnumerationMapping art26p1DutyScope :=
  art26p1DutyScope.mapAtoms
    [("监护人在老年人丧失", .total),
     ("或者部分丧失民事行为能力时，依法承担监护责任", .partialLoss)]

theorem art26p1DutyMap_decode_pinned :
    art26p1DutyMap.decode "监护人在老年人丧失" = some [.total] ∧
    art26p1DutyMap.decode "或者部分丧失民事行为能力时，依法承担监护责任" = some [.partialLoss] := by
  simp [art26p1DutyMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art26p1DutyProj : LegalModel.EnumerationProjection art26p1DutyScope :=
  art26p1DutyMap.statement .duty "监护人"
    (decode := fun text => do
      guard (text == "依法承担监护责任")
      return art26p1DutyScope.expected)
    (prerequisites := ["老年人丧失或者部分丧失民事行为能力"])
    (proceduralTiming := some "老年人丧失或者部分丧失民事行为能力时")

@[legal_model] def art26p2Scope : LegalModel (List Loss) :=
  ⟨guardianship.reading, [.total, .partialLoss]⟩

@[legal_model] def art26p2Map : LegalModel.EnumerationMapping art26p2Scope :=
  art26p2Scope.mapAtoms
    [("老年人未事先确定监护人的，其丧失", .total),
     ("或者部分丧失民事行为能力时，依照有关法律的规定确定监护人", .partialLoss)]

theorem art26p2Map_decode_pinned :
    art26p2Map.decode "老年人未事先确定监护人的，其丧失" = some [.total] ∧
    art26p2Map.decode "或者部分丧失民事行为能力时，依照有关法律的规定确定监护人" = some [.partialLoss] := by
  simp [art26p2Map, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art26p2Proj : LegalModel.EnumerationProjection art26p2Scope :=
  art26p2Map.statement .procedure "有关机关"
    (decode := fun text => do
      guard (text == "依照有关法律的规定确定监护人")
      return art26p2Scope.expected)
    (prerequisites := ["老年人未事先确定监护人", "老年人丧失或者部分丧失民事行为能力"])
    (proceduralTiming := some "老年人丧失或者部分丧失民事行为能力时")

@[legal_model] def art30p1Scope : LegalModel (List ElderCareRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 30) "1"
    "国家逐步开展长期护理保障工作，保障老年人的护理需求。").literalModel
    "国家逐步开展长期护理保障工作，保障老年人的护理需求。"
    "对应第30条第1款长期护理保障工作目标。"
    [.art30p1LongTermCareWork]

@[legal_model] def art30p1Map : LegalModel.EnumerationMapping art30p1Scope :=
  art30p1Scope.mapSingleExplicit "国家逐步开展长期护理保障工作，保障老年人的护理需求" [.art30p1LongTermCareWork]

@[norm_projection] def art30p1Proj : LegalModel.EnumerationProjection art30p1Scope :=
  art30p1Map.statement .purpose "国家"
    (decode := art30p1Map.decodeWrapped "国家")

@[legal_model] def art30p2Scope : LegalModel (List ElderCareRuleClause) :=
  ⟨nursing.reading, [.art30p2NursingSubsidy]⟩

@[legal_model] def art30p2Map : LegalModel.EnumerationMapping art30p2Scope :=
  art30p2Scope.mapSingleExplicit
    "对生活长期不能自理、经济困难的老年人，地方各级人民政府应当根据其失能程度等情况给予护理补贴"
    [.art30p2NursingSubsidy]

@[norm_projection] def art30p2Proj : LegalModel.EnumerationProjection art30p2Scope :=
  art30p2Map.statement .duty "地方各级人民政府"
    (decode := art30p2Map.decodeWrapped
      "对生活长期不能自理、经济困难的老年人，地方各级人民政府应当根据其失能程度等情况")
    (prerequisites := ["对生活长期不能自理、经济困难的老年人"])
    (quantityConstraint := some "根据其失能程度等情况")

@[legal_model] def art33p1Scope : LegalModel (List ElderCareRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 33) "1"
    "国家建立和完善老年人福利制度，根据经济社会发展水平和老年人的实际需要，增加老年人的社会福利。").literalModel
    "国家建立和完善老年人福利制度，根据经济社会发展水平和老年人的实际需要，增加老年人的社会福利。"
    "对应第33条第1款老年人福利制度发展目标。"
    [.art33p1ElderWelfareSystem]

@[legal_model] def art33p1Map : LegalModel.EnumerationMapping art33p1Scope :=
  art33p1Scope.mapSingleExplicit
    "国家建立和完善老年人福利制度，根据经济社会发展水平和老年人的实际需要，增加老年人的社会福利"
    [.art33p1ElderWelfareSystem]

@[norm_projection] def art33p1Proj : LegalModel.EnumerationProjection art33p1Scope :=
  art33p1Map.statement .purpose "国家"
    (decode := art33p1Map.decodeWrapped "国家")

@[legal_model] def art33p2Scope : LegalModel (List ElderCareRuleClause) :=
  ⟨allowanceTarget.reading, [.art33p2OldAgeAllowanceEncouragement]⟩

@[legal_model] def art33p2Map : LegalModel.EnumerationMapping art33p2Scope :=
  art33p2Scope.mapSingleExplicit "国家鼓励地方建立八十周岁以上低收入老年人高龄津贴制度" [.art33p2OldAgeAllowanceEncouragement]

@[norm_projection] def art33p2Proj : LegalModel.EnumerationProjection art33p2Scope :=
  art33p2Map.statement .purpose "国家"
    (decode := art33p2Map.decodeWrapped "国家")
    (quantityConstraint := some "八十周岁以上")

@[legal_model] def art33p3Scope : LegalModel (List ElderCareRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 33) "3"
    "国家建立和完善计划生育家庭老年人扶助制度。").literalModel
    "国家建立和完善计划生育家庭老年人扶助制度。"
    "对应第33条第3款计划生育家庭老年人扶助制度目标。"
    [.art33p3FamilyPlanningSupport]

@[legal_model] def art33p3Map : LegalModel.EnumerationMapping art33p3Scope :=
  art33p3Scope.mapSingleExplicit "国家建立和完善计划生育家庭老年人扶助制度" [.art33p3FamilyPlanningSupport]

@[norm_projection] def art33p3Proj : LegalModel.EnumerationProjection art33p3Scope :=
  art33p3Map.statement .purpose "国家"
    (decode := art33p3Map.decodeWrapped "国家")

@[legal_model] def art33p4Scope : LegalModel (List ElderCareRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 33) "4"
    "农村可以将未承包的集体所有的部分土地、山林、水面、滩涂等作为养老基地，收益供老年人养老。").literalModel
    "农村可以将未承包的集体所有的部分土地、山林、水面、滩涂等作为养老基地，收益供老年人养老。"
    "对应第33条第4款农村集体未承包资源用作养老基地之许可。"
    [.art33p4RuralCollectiveBase]

@[legal_model] def art33p4Map : LegalModel.EnumerationMapping art33p4Scope :=
  art33p4Scope.mapSingleExplicit "农村可以将未承包的集体所有的部分土地、山林、水面、滩涂等作为养老基地，收益供老年人养老" [.art33p4RuralCollectiveBase]

@[norm_projection] def art33p4Proj : LegalModel.EnumerationProjection art33p4Scope :=
  art33p4Map.statement .permission "农村"
    (decode := art33p4Map.decodeWrapped "农村可以")

@[legal_model] def art43p1Scope : LegalModel (List Kind) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 43) "1"
    "设立公益性养老机构，应当依法办理相应的登记。").literalModel
    "设立公益性养老机构，应当依法办理相应的登记。"
    "对应第43条第1款公益性养老机构登记义务。"
    [.publicBenefit]

@[legal_model] def art43p1Map : LegalModel.EnumerationMapping art43p1Scope :=
  art43p1Scope.mapSingleExplicit "设立公益性养老机构，应当依法办理相应的登记" [.publicBenefit]

@[norm_projection] def art43p1Proj : LegalModel.EnumerationProjection art43p1Scope :=
  art43p1Map.statement .duty "设立公益性养老机构的申请人"
    (decode := art43p1Map.decodeWrapped "设立公益性养老机构，应当")

@[legal_model] def art43p2Scope : LegalModel (List Kind) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 43) "2"
    "设立经营性养老机构，应当在市场监督管理部门办理登记。").literalModel
    "设立经营性养老机构，应当在市场监督管理部门办理登记。"
    "对应第43条第2款经营性养老机构市场监管登记义务。"
    [.commercial]

@[legal_model] def art43p2Map : LegalModel.EnumerationMapping art43p2Scope :=
  art43p2Scope.mapSingleExplicit "设立经营性养老机构，应当在市场监督管理部门办理登记" [.commercial]

@[norm_projection] def art43p2Proj : LegalModel.EnumerationProjection art43p2Scope :=
  art43p2Map.statement .duty "设立经营性养老机构的申请人"
    (decode := art43p2Map.decodeWrapped "设立经营性养老机构，应当")

@[legal_model] def art43p3Scope : LegalModel (List ElderCareRuleClause) :=
  ⟨commencement.reading, [.art43p3CivilAffairsFiling]⟩

@[legal_model] def art43p3Map : LegalModel.EnumerationMapping art43p3Scope :=
  art43p3Scope.mapSingleExplicit "养老机构登记后即可开展服务活动，并向县级以上人民政府民政部门备案" [.art43p3CivilAffairsFiling]

@[norm_projection] def art43p3Proj : LegalModel.EnumerationProjection art43p3Scope :=
  art43p3Map.statement .duty "养老机构"
    (decode := art43p3Map.decodeWrapped "养老机构登记后即可开展服务活动，并")
    (prerequisites := ["养老机构登记后即可开展服务活动"])
    (proceduralTiming := some "登记后")

@[legal_model] def art46InstScope : LegalModel (List ElderCareRuleClause) :=
  ⟨transition.reading, [.art46InstitutionPlacementAndFormalities]⟩

@[legal_model] def art46InstMap : LegalModel.EnumerationMapping art46InstScope :=
  art46InstScope.mapSingleExplicit "养老机构变更或者终止的，应当妥善安置收住的老年人，并依照规定到有关部门办理手续"
  [.art46InstitutionPlacementAndFormalities]

@[norm_projection] def art46InstProj : LegalModel.EnumerationProjection art46InstScope :=
  art46InstMap.statement .duty "养老机构"
    (decode := art46InstMap.decodeWrapped "养老机构变更或者终止的，应当")
    (prerequisites := ["养老机构变更或者终止"])
    (paragraphRelations := [.duty, .duty])

@[legal_model] def art46DeptScope : LegalModel (List ElderCareRuleClause) :=
  ⟨transition.reading, [.art46DepartmentAssistance]⟩

@[legal_model] def art46DeptMap : LegalModel.EnumerationMapping art46DeptScope :=
  art46DeptScope.mapSingleExplicit "有关部门应当为养老机构妥善安置老年人提供帮助" [.art46DepartmentAssistance]

@[norm_projection] def art46DeptProj : LegalModel.EnumerationProjection art46DeptScope :=
  art46DeptMap.statement .duty "有关部门"
    (decode := art46DeptMap.decodeWrapped "有关部门应当")
    (paragraphRelations := [.duty, .duty])

@[legal_model] def art48p1Scope : LegalModel (List ElderCareRuleClause) :=
  ⟨serviceAgreement.reading, [.art48p1ServiceAgreementDuty]⟩

@[legal_model] def art48p1Map : LegalModel.EnumerationMapping art48p1Scope :=
  art48p1Scope.mapSingleExplicit "养老机构应当与接受服务的老年人或者其代理人签订服务协议，明确双方的权利、义务" [.art48p1ServiceAgreementDuty]

@[norm_projection] def art48p1Proj : LegalModel.EnumerationProjection art48p1Scope :=
  art48p1Map.statement .duty "养老机构"
    (decode := art48p1Map.decodeWrapped "养老机构应当")

@[legal_model] def art48p2Scope : LegalModel (List ElderCareRuleClause) :=
  ⟨infringement.reading, [.art48p2NoInfringementBar]⟩

@[legal_model] def art48p2Map : LegalModel.EnumerationMapping art48p2Scope :=
  art48p2Scope.mapSingleExplicit "养老机构及其工作人员不得以任何方式侵害老年人的权益" [.art48p2NoInfringementBar]

@[norm_projection] def art48p2Proj : LegalModel.EnumerationProjection art48p2Scope :=
  art48p2Map.statement .prohibition "养老机构及其工作人员"
    (decode := art48p2Map.decodeWrapped "养老机构及其工作人员")

@[legal_model] def art53p1Scope : LegalModel (List ElderCareRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 53) "1"
    "县级以上人民政府及其有关部门根据经济社会发展情况和老年人的特殊需要，制定优待老年人的办法，逐步提高优待水平。").literalModel
    "县级以上人民政府及其有关部门根据经济社会发展情况和老年人的特殊需要，制定优待老年人的办法，逐步提高优待水平。"
    "对应第53条第1款制定优待办法并逐步提高优待水平义务。"
    [.art53p1PreferentialMeasures]

@[legal_model] def art53p1Map : LegalModel.EnumerationMapping art53p1Scope :=
  art53p1Scope.mapSingleExplicit
    "县级以上人民政府及其有关部门根据经济社会发展情况和老年人的特殊需要，制定优待老年人的办法，逐步提高优待水平"
    [.art53p1PreferentialMeasures]

@[norm_projection] def art53p1Proj : LegalModel.EnumerationProjection art53p1Scope :=
  art53p1Map.statement .duty "县级以上人民政府及其有关部门"
    (decode := art53p1Map.decodeWrapped "县级以上人民政府及其有关部门")

@[legal_model] def art53p2Scope : LegalModel (List ElderCareRuleClause) :=
  ⟨equalTreatment.reading, [.art53p2NonLocalEqualTreatment]⟩

@[legal_model] def art53p2Map : LegalModel.EnumerationMapping art53p2Scope :=
  art53p2Scope.mapSingleExplicit "对常住在本行政区域内的外埠老年人给予同等优待" [.art53p2NonLocalEqualTreatment]

@[norm_projection] def art53p2Proj : LegalModel.EnumerationProjection art53p2Scope :=
  art53p2Map.statement .duty "县级以上人民政府及其有关部门"

@[legal_model] def art79Scope : LegalModel (List Actor) :=
  ⟨responsibility.reading, [.provider, .staff]⟩

@[legal_model] def art79Map : LegalModel.EnumerationMapping art79Scope :=
  art79Scope.mapAtoms
    [("养老机构", .provider),
     ("及其工作人员侵害老年人人身和财产权益，或者未按照约定提供服务的，依法承担民事责任；有关主管部门依法给予行政处罚；构成犯罪的，依法追究刑事责任", .staff)]

theorem art79Map_decode_pinned :
    art79Map.decode "养老机构" = some [.provider] ∧
    art79Map.decode "及其工作人员侵害老年人人身和财产权益，或者未按照约定提供服务的，依法承担民事责任；有关主管部门依法给予行政处罚；构成犯罪的，依法追究刑事责任" = some [.staff] := by
  simp [art79Map, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art79Proj : LegalModel.EnumerationProjection art79Scope :=
  art79Map.statement .penalty "养老机构及其工作人员、有关主管部门、司法机关"
    (decode := fun text => do
      guard (text == "依法承担民事责任；依法给予行政处罚；依法追究刑事责任")
      return art79Scope.expected)
    (prerequisites := ["侵害老年人人身和财产权益，或者未按照约定提供服务"])

end CnLaw.Semantics.Social.ElderCare.GuardianshipAndServices
