import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国未成年人保护法》照护、用工与民政监护
2024-04-26 第二次修正并施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_54358c05e57642ab895176413f7cd4d7.html

第22、61、62、92、93、94条。每次核同一人、同一事件和同一阶段。
三值分别表示已证实、已排除、尚未核定。固定主体的规则只核法定条件，个案须另核主体与事实一致性。
只判断列明的义务、禁令或权限，不推定处罚、全面许可或实际监护状态。
-/
namespace CnLaw.Semantics.MinorsProtection.Safeguards
open CnLaw CnLaw.Organization

@[legal_auxiliary "对列表逐元素作三值析取，空列表无命中"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "未通过适用性核对时不输出确定判断"]
private def checked (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-! ## 第22条　分别判断委托必要性、选人和听取意见 -/

/-- 四类禁止事由任一即可，前两项包括经认定的同类行为或恶习。 -/
@[legal_model, legal_non_action] inductive Bar where
  | offence | habit | neglect | unsuitable
  deriving DecidableEq

@[legal_model] def bars : LegalModel (List Bar) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 22, "3"⟩,
        "具有下列情形之一的，不得作为被委托人："⟩
     supporting := [
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 22, "3.1"⟩,
         "（一）曾实施性侵害、虐待、遗弃、拐卖、暴力伤害等违法犯罪行为；"⟩, .relatedProvision, "核对违法犯罪行为这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 22, "3.2"⟩,
         "（二）有吸毒、酗酒、赌博等恶习；"⟩, .relatedProvision, "核对恶习这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 22, "3.3"⟩,
         "（三）曾拒不履行或者长期怠于履行监护、照护职责；"⟩, .relatedProvision, "核对监护、照护职责这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 22, "3.4"⟩,
         "（四）其他不适宜担任被委托人的情形。"⟩, .relatedProvision, "核对其他不适宜担任被委托人的情形这一项的完整条件。"⟩]
     methods := [.literal]
     conclusion := "四类禁止事由任一即可，前两项包括经认定的同类行为或恶习。"
     scopeNote := "各类可以并存，按对应条款逐项核实，不能以词项命中代替完整认定。" },
   [.offence, .habit, .neglect, .unsuitable]⟩

@[legal_model] def barsMapping : LegalModel.EnumerationMapping bars where
  entries := [("违法犯罪行为", [.offence]),
              ("恶习", [.habit]),
              ("监护、照护职责", [.neglect]),
              ("其他不适宜担任被委托人的情形", [.unsuitable])]

/-- 前两项须按原文认定，第三项拆分拒不履行与长期怠于履行。 -/
@[legal_model] structure Candidate where
  fullCapacity : FactStatus
  ableToCare : FactStatus
  pastOffence : FactStatus
  badHabit : FactStatus
  refused : FactStatus
  prolongedNeglect : FactStatus
  otherwiseUnsuitable : FactStatus

@[legal_model] def barred : LegalModel (Candidate → FactStatus) :=
  ⟨{ source := bars.reading.source
     supporting := bars.reading.supporting
     methods := [.literal]
     conclusion := "任一禁因成立即排除此人，不以同时欠缺行为能力为条件。"
     scopeNote := "只判第三款，未命中仍须另核第一款能力。"
     externalFacts := ["既往行为、恶习、履责及其他不适宜事实。"] },
   fun c => anyOf bars.expected fun
     | .offence => c.pastOffence
     | .habit => c.badHabit
     | .neglect => c.refused.or c.prolongedNeglect
     | .unsuitable => c.otherwiseUnsuitable⟩

theorem barred_iff (c : Candidate) :
    barred.expected c = .established ↔
      c.pastOffence = .established ∨ c.badHabit = .established ∨
      (c.refused = .established ∨ c.prolongedNeglect = .established) ∨
      c.otherwiseUnsuitable = .established := by
  simp [barred, bars, anyOf, either]

/-- 依次为应委托、禁止委托、候选人满足能力且无禁因。后者独立于委托理由。 -/
@[legal_model] def delegation :
    LegalModel (FactStatus → FactStatus → FactStatus → Candidate →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 22, "1"⟩,
        "未成年人的父母或者其他监护人因外出务工等原因在一定期限内不能完全履行监护职责的，应当委托具有照护能力的完全民事行为能力人代为照护；无正当理由的，不得委托他人代为照护。"⟩
     supporting := [⟨bars.reading.source, .relatedProvision, "选人另受第三款限制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别核定一定期限内不能完全履责和正当理由，保留两句同时命中的情形。"
     scopeNote := "只输出各条件，不裁定同时命中时的最终处置。"
     externalFacts := ["父母或其他监护人身份、阶段性不能完全履责、正当理由和候选人情况。"] },
   fun guardian unable justified c =>
     (checked guardian unable, checked guardian justified.not,
      checked guardian ((c.fullCapacity.and c.ableToCare).and (barred.expected c).not))⟩

/-- 监护人能否以此候选人履行第一款委托义务。义务与禁令同时命中时留待复核。 -/
@[legal_model] def discharge :
    LegalModel (FactStatus → FactStatus → FactStatus → Candidate → FactStatus) :=
  ⟨{ source := delegation.reading.source
     supporting := delegation.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "须确认应委托、有正当理由且人选符合要求，才能确认这条履行路径。"
     scopeNote := "仅核第一、三款。两句同时触发不自行决定优先顺序，第二款选人程序另核。"
     externalFacts := delegation.reading.externalFacts },
   fun g u j c =>
     let (required, forbidden, eligible) := delegation.expected g u j c
     checked (required.and forbidden.not) eligible⟩

theorem independent_triggers (c : Candidate) :
    (delegation.expected .established .established .negated c).1 = .established ∧
    (delegation.expected .established .established .negated c).2.1 = .established ∧
    discharge.expected .established .established .negated c = .undetermined :=
  ⟨rfl, rfl, rfl⟩

theorem eligible_iff (u j : FactStatus) (c : Candidate) :
    (delegation.expected .established u j c).2.2 = .established ↔
      (c.fullCapacity = .established ∧ c.ableToCare = .established) ∧
      barred.expected c = .negated := by
  simp only [delegation, checked, ↓reduceIte, FactStatus.and_eq_established_iff]
  cases barred.expected c <;> simp [FactStatus.not]

@[legal_model] def hearing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 22, "2"⟩,
        "未成年人的父母或者其他监护人在确定被委托人时，应当综合考虑其道德品质、家庭状况、身心健康状况、与未成年人生活情感上的联系等情况，并听取有表达意愿能力未成年人的意见。"⟩
     methods := [.literal]
     conclusion := "确定人选时有表达意愿能力而未听取意见，才确认该项遗漏。"
     scopeNote := "只查听取意见，不评价综合考虑是否充分。"
     externalFacts := ["确定人选的监护人身份、表达能力、是否听取意见。"] },
   fun guardian capable heard => checked guardian (capable.and heard.not)⟩

theorem hearing_omitted (g c h : FactStatus) :
    hearing.expected g c h = .established ↔
      g = .established ∧ c = .established ∧ h = .negated := by
  cases g <;> cases c <;> cases h <;> decide

/-! ## 第61条　招用时的周岁与演出保护 -/

/-- 前三类明列场所及经核定的其他不适宜场所均受限制。 -/
@[legal_model, legal_non_action] inductive Venue where
  | entertainment | bar | internet | comparable
  deriving DecidableEq

@[legal_model] def venues : LegalModel (List Venue) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 61, "2"⟩,
        "营业性娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动的场所不得招用已满十六周岁的未成年人。"⟩
     methods := [.literal]
     conclusion := "前三类明列场所及经核定的其他不适宜场所均受限制。"
     scopeNote := "各类可以并存，按对应条款逐项核实，不能以词项命中代替完整认定。" },
   [.entertainment, .bar, .internet, .comparable]⟩

@[legal_model] def venuesMapping : LegalModel.EnumerationMapping venues where
  entries := [("营业性娱乐场所", [.entertainment]),
              ("酒吧", [.bar]),
              ("互联网上网服务营业场所", [.internet]),
              ("等不适宜未成年人活动的场所", [.comparable])]

/-- 输入为招用时周岁、国家例外适用性、各类场所事实、危害性劳动和危险作业。
三个结果为禁止招用、执行国家劳动保护规定的义务、禁止安排该工作。后两者按实际招用场景核。 -/
@[legal_model] def employment :
    LegalModel (Option Nat → FactStatus → (Venue → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 61, "1"⟩,
        "任何组织或者个人不得招用未满十六周岁未成年人，国家另有规定的除外。"⟩
     supporting := [
       ⟨venues.reading.source, .relatedProvision, "第二款适用于已满十六周岁的未成年人。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 61, "3"⟩,
         "招用已满十六周岁未成年人的单位和个人应当执行国家在工种、劳动时间、劳动强度和保护措施等方面的规定，不得安排其从事过重、有毒、有害等危害未成年人身心健康的劳动或者危险作业。"⟩,
         .relatedProvision, "劳动保护不因场所违规而消失。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 2, "1"⟩,
         "本法所称未成年人是指未满十八周岁的公民。"⟩, .relatedProvision, "未满十八周岁为年龄上界。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未满十六仅查第一款及其例外，已满十六未满十八另查场所及工作安排。"
     scopeNote := "第二、三款在低龄档不触发，不表示可安排工作。年龄未明或成年不作本法判断。"
     externalFacts := ["周岁、国家另有规定是否适用、场所分类、劳动危害及作业危险。"] },
   fun age special venue harmful dangerous =>
     match age with
     | none => (.undetermined, .undetermined, .undetermined)
     | some n =>
       if n < 16 then (special.not, .negated, .negated)
       else if n < 18 then (anyOf venues.expected venue, .established, harmful.or dangerous)
       else (.undetermined, .undetermined, .undetermined)⟩

theorem younger (n : Nat) (h : n < 16) (s v x y) :
    employment.expected (some n) s v x y = (s.not, .negated, .negated) := by
  simp [employment, h]

theorem older_minor (n : Nat) (lo : 16 ≤ n) (hi : n < 18) (s v x y) :
    employment.expected (some n) s v x y =
      ((v .entertainment).or ((v .bar).or ((v .internet).or (v .comparable))),
       .established, x.or y) := by
  simp only [employment, ite_eq_right (Nat.not_lt.mpr lo), ite_eq_left hi, anyOf, venues, List.foldr]
  cases v .comparable <;> rfl

theorem outside_age (n : Nat) (h : 18 ≤ n) (s v x y) :
    employment.expected (some n) s v x y = (.undetermined, .undetermined, .undetermined) ∧
    employment.expected none s v x y = (.undetermined, .undetermined, .undetermined) := by
  have h16 : ¬ n < 16 := by omega
  simp [employment, h16, Nat.not_lt.mpr h]

theorem thresholds (s v x y) :
    employment.expected (some 15) s v x y = (s.not, .negated, .negated) ∧
    employment.expected (some 16) s v x y =
      (anyOf venues.expected v, .established, x.or y) ∧
    employment.expected (some 17) s v x y = employment.expected (some 16) s v x y ∧
    employment.expected (some 18) s v x y = employment.expected none s v x y ∧
    employment.expected (some 19) s v x y = (.undetermined, .undetermined, .undetermined) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 同一活动的组织方。前项查有害表演等禁令，后项查同意参与时的保障义务。 -/
@[legal_model] def performance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 61, "4"⟩,
        "任何组织或者个人不得组织未成年人进行危害其身心健康的表演等活动。经未成年人的父母或者其他监护人同意，未成年人参与演出、节目制作等活动，活动组织方应当根据国家有关规定，保障未成年人合法权益。"⟩
     methods := [.literal]
     conclusion := "同意修饰参与演出等活动的保障条款，不能排除组织有害表演的禁令。"
     scopeNote := "只核未成年人活动，不据此认定存在招用关系或国家例外。"
     externalFacts := ["组织有害表演等活动、父母或其他监护人同意、实际参与演出或节目制作等。"] },
   fun harmful consent participates => (harmful, consent.and participates)⟩

theorem consent_no_override (p : FactStatus) :
    performance.expected .established .established p = (.established, p) ∧
    performance.expected .established .negated p = (.established, .negated) := by
  cases p <;> decide

/-! ## 第62条　应聘记录与在职行为分开核定 -/

/-- 明列四类和经核定的其他同类行为，招聘查记录，在职另查实际发现。 -/
@[legal_model, legal_non_action] inductive Conduct where
  | sexual | abuse | trafficking | violence | comparable
  deriving DecidableEq

@[legal_model] def conducts : LegalModel (List Conduct) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 62, "1"⟩,
        "密切接触未成年人的单位招聘工作人员时，应当向公安机关、人民检察院查询应聘者是否具有性侵害、虐待、拐卖、暴力伤害等违法犯罪记录；发现其具有前述行为记录的，不得录用。"⟩
     methods := [.literal]
     conclusion := "明列四类和经核定的其他同类行为，招聘查记录，在职另查实际发现。"
     scopeNote := "各类可以并存，按对应条款逐项核实，不能以词项命中代替完整认定。" },
   [.sexual, .abuse, .trafficking, .violence, .comparable]⟩

@[legal_model] def conductsMapping : LegalModel.EnumerationMapping conducts where
  entries := [("性侵害", [.sexual]),
              ("虐待", [.abuse]),
              ("拐卖", [.trafficking]),
              ("暴力伤害", [.violence]),
              ("等违法犯罪记录", [.comparable])]

/-- 对招聘中的单位返回查询义务和录用禁令。 -/
@[legal_model] def recruitment :
    LegalModel (FactStatus → (Conduct → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := conducts.reading.source
     methods := [.literal]
     conclusion := "向公安机关、人民检察院查询的义务不以已发现记录为前提，发现任一记录即不得录用。"
     scopeNote := "第130条第一项单位身份另核，不裁定查询程序是否完备。"
     externalFacts := ["密切接触未成年人的单位身份、是否发现应聘者各类记录。"] },
   fun unit record => (checked unit .established, checked unit (anyOf conducts.expected record))⟩

theorem hiring_bar (r : Conduct → FactStatus) :
    recruitment.expected .established r = (.established, .established) ↔
      r .sexual = .established ∨ r .abuse = .established ∨ r .trafficking = .established ∨
      r .violence = .established ∨ r .comparable = .established := by
  simp [recruitment, checked, anyOf, conducts, either]

/-- 对在职人员返回每年定期查询义务和及时解聘义务。 -/
@[legal_model] def staff :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 62, "2"⟩,
        "密切接触未成年人的单位应当每年定期对工作人员是否具有上述违法犯罪记录进行查询。通过查询或者其他方式发现其工作人员具有上述行为的，应当及时解聘。"⟩
     supporting := [⟨conducts.reading.source, .relatedProvision, "上述行为沿用第一款范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "查询或者其他方式发现上述行为均触发及时解聘，每年定期查询另计。"
     scopeNote := "未核实的举报不能直接当作发现，不计算及时的具体天数。"
     externalFacts := ["单位身份、查询发现、其他方式发现上述行为。"] },
   fun unit query other => (checked unit .established, checked unit (query.or other))⟩

theorem other_discovery (q : FactStatus) :
    staff.expected .established q .established = (.established, .established) ∧
    staff.expected .established .negated .undetermined = (.established, .undetermined) := by
  cases q <;> decide

theorem wrong_unit (u : FactStatus) (h : u ≠ .established) (r q o) :
    recruitment.expected u r = (.undetermined, .undetermined) ∧
    staff.expected u q o = (.undetermined, .undetermined) := by
  simp [recruitment, staff, checked, h]

/-! ## 第92至94条　法定事由与实际监护阶段 -/

/-- 七项事由可独立成立，兜底项须另有法律依据。 -/
@[legal_model, legal_non_action] inductive Temporary where
  | lost | missing | inability | neglect | crime | danger | other
  deriving DecidableEq

@[legal_model] def temporaryGrounds : LegalModel (List Temporary) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 92, "1"⟩,
        "具有下列情形之一的，民政部门应当依法对未成年人进行临时监护："⟩
     supporting := [
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 92, "1.1"⟩,
         "（一）未成年人流浪乞讨或者身份不明，暂时查找不到父母或者其他监护人；"⟩, .relatedProvision, "核对暂时查找不到这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 92, "1.2"⟩,
         "（二）监护人下落不明且无其他人可以担任监护人；"⟩, .relatedProvision, "核对下落不明这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 92, "1.3"⟩,
         "（三）监护人因自身客观原因或者因发生自然灾害、事故灾难、公共卫生事件等突发事件不能履行监护职责，导致未成年人监护缺失；"⟩, .relatedProvision, "核对监护缺失这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 92, "1.4"⟩,
         "（四）监护人拒绝或者怠于履行监护职责，导致未成年人处于无人照料的状态；"⟩, .relatedProvision, "核对无人照料这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 92, "1.5"⟩,
         "（五）监护人教唆、利用未成年人实施违法犯罪行为，未成年人需要被带离安置；"⟩, .relatedProvision, "核对带离安置这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 92, "1.6"⟩,
         "（六）未成年人遭受监护人严重伤害或者面临人身安全威胁，需要被紧急安置；"⟩, .relatedProvision, "核对紧急安置这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 92, "1.7"⟩,
         "（七）法律规定的其他情形。"⟩, .relatedProvision, "核对法律规定的其他情形这一项的完整条件。"⟩]
     methods := [.literal]
     conclusion := "七项事由可独立成立，兜底项须另有法律依据。"
     scopeNote := "各类可以并存，按对应条款逐项核实，不能以词项命中代替完整认定。" },
   [.lost, .missing, .inability, .neglect, .crime, .danger, .other]⟩

@[legal_model] def temporaryGroundsMapping : LegalModel.EnumerationMapping temporaryGrounds where
  entries := [("暂时查找不到", [.lost]),
              ("下落不明", [.missing]),
              ("监护缺失", [.inability]),
              ("无人照料", [.neglect]),
              ("带离安置", [.crime]),
              ("紧急安置", [.danger]),
              ("法律规定的其他情形", [.other])]

/-- 第三、四项的后果字段包含因果认定，第五、六项的安置必要性须单独核实。 -/
@[legal_model] structure Emergency where
  begging : FactStatus
  identityUnknown : FactStatus
  temporarilyUnlocated : FactStatus
  missingGuardian : FactStatus
  objectiveInability : FactStatus
  disasterInability : FactStatus
  resultingGap : FactStatus
  refusalOrNeglect : FactStatus
  resultingNoCare : FactStatus
  incitedOrUsed : FactStatus
  removalNeeded : FactStatus
  seriousHarmByGuardian : FactStatus
  safetyThreat : FactStatus
  urgentPlacement : FactStatus
  otherStatutory : FactStatus

/-- 第二项还须查无其他人可以担任监护人。 -/
@[legal_model] def temporary : LegalModel (Emergency → FactStatus → FactStatus) :=
  ⟨{ source := temporaryGrounds.reading.source
     supporting := temporaryGrounds.reading.supporting
     methods := [.literal]
     conclusion := "第一项两个起因共用暂时查找不到条件，第三至六项均保留结果或安置要件。"
     scopeNote := "判断民政部门临时监护的法定事由，不推定已实际接管。"
     externalFacts := ["未成年人情况、监护人情况、其他可任监护人是否不存在、因果及安置需求。"] },
   fun e noOther => anyOf temporaryGrounds.expected fun
     | .lost => (e.begging.or e.identityUnknown).and e.temporarilyUnlocated
     | .missing => e.missingGuardian.and noOther
     | .inability => (e.objectiveInability.or e.disasterInability).and e.resultingGap
     | .neglect => e.refusalOrNeglect.and e.resultingNoCare
     | .crime => e.incitedOrUsed.and e.removalNeeded
     | .danger => (e.seriousHarmByGuardian.or e.safetyThreat).and e.urgentPlacement
     | .other => e.otherStatutory⟩

theorem temporary_iff (e : Emergency) (n : FactStatus) :
    temporary.expected e n = .established ↔
      ((e.begging = .established ∨ e.identityUnknown = .established) ∧
        e.temporarilyUnlocated = .established) ∨
      (e.missingGuardian = .established ∧ n = .established) ∨
      ((e.objectiveInability = .established ∨ e.disasterInability = .established) ∧
        e.resultingGap = .established) ∨
      (e.refusalOrNeglect = .established ∧ e.resultingNoCare = .established) ∨
      (e.incitedOrUsed = .established ∧ e.removalNeeded = .established) ∨
      ((e.seriousHarmByGuardian = .established ∨ e.safetyThreat = .established) ∧
        e.urgentPlacement = .established) ∨ e.otherStatutory = .established := by
  simp [temporary, temporaryGrounds, anyOf, either, FactStatus.and_eq_established_iff]

/-- 第93条第二款。分别查实际临时监护、民政评估和恢复条件。 -/
@[legal_model] def mayReturn :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 93, "2"⟩,
        "临时监护期间，经民政部门评估，监护人重新具备履行监护职责条件的，民政部门可以将未成年人送回监护人抚养。"⟩
     methods := [.literal]
     conclusion := "临时监护期间民政部门经评估确认条件恢复，方有本款送回权限。"
     scopeNote := "仅判断民政部门的本款权限，不推出必须送回或恢复监护资格。"
     externalFacts := ["实际处于临时监护期间、民政部门已评估、监护人重新具备履责条件。"] },
   fun active assessed restored => active.and (assessed.and restored)⟩

theorem return_iff (a b c : FactStatus) :
    mayReturn.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [mayReturn, FactStatus.and_eq_established_iff]

/-- 五项均为独立事由，第二、三项的无人可任条件不扩张至其他项。 -/
@[legal_model, legal_non_action] inductive LongTerm where
  | unlocated | death | incapacity | court | other
  deriving DecidableEq

@[legal_model] def longGrounds : LegalModel (List LongTerm) :=
  ⟨{ source := ⟨⟨.registered "cn_06_005", "2024-04-26", 94, "1"⟩,
        "具有下列情形之一的，民政部门应当依法对未成年人进行长期监护："⟩
     supporting := [
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 94, "1.1"⟩,
         "（一）查找不到未成年人的父母或者其他监护人；"⟩, .relatedProvision, "核对查找不到这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 94, "1.2"⟩,
         "（二）监护人死亡或者被宣告死亡且无其他人可以担任监护人；"⟩, .relatedProvision, "核对被宣告死亡这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 94, "1.3"⟩,
         "（三）监护人丧失监护能力且无其他人可以担任监护人；"⟩, .relatedProvision, "核对丧失监护能力这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 94, "1.4"⟩,
         "（四）人民法院判决撤销监护人资格并指定由民政部门担任监护人；"⟩, .relatedProvision, "核对撤销监护人资格这一项的完整条件。"⟩,
       ⟨⟨⟨.registered "cn_06_005", "2024-04-26", 94, "1.5"⟩,
         "（五）法律规定的其他情形。"⟩, .relatedProvision, "核对法律规定的其他情形这一项的完整条件。"⟩]
     methods := [.literal]
     conclusion := "五项均为独立事由，第二、三项的无人可任条件不扩张至其他项。"
     scopeNote := "各类可以并存，按对应条款逐项核实，不能以词项命中代替完整认定。" },
   [.unlocated, .death, .incapacity, .court, .other]⟩

@[legal_model] def longGroundsMapping : LegalModel.EnumerationMapping longGrounds where
  entries := [("查找不到", [.unlocated]),
              ("被宣告死亡", [.death]),
              ("丧失监护能力", [.incapacity]),
              ("撤销监护人资格", [.court]),
              ("法律规定的其他情形", [.other])]

/-- 查找结论须按长期监护标准另核，撤销和指定指同一法院判决中的相应内容。 -/
@[legal_model] structure Lasting where
  unlocated : FactStatus
  dead : FactStatus
  declaredDead : FactStatus
  lostCapacity : FactStatus
  revoked : FactStatus
  designatedCivilAffairs : FactStatus
  otherStatutory : FactStatus

@[legal_model] def longTerm : LegalModel (Lasting → FactStatus → FactStatus) :=
  ⟨{ source := longGrounds.reading.source
     supporting := longGrounds.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "死亡和宣告死亡均须无其他人可任，法院撤销还须指定民政部门。"
     scopeNote := "只查民政部门长期监护事由，不从暂时查找无果推定第一项。"
     externalFacts := ["第九十四条第一项的查找结论、死亡或宣告死亡、能力丧失、无人可任、判决内容和其他法定事由。"] },
   fun l noOther => anyOf longGrounds.expected fun
     | .unlocated => l.unlocated
     | .death => (l.dead.or l.declaredDead).and noOther
     | .incapacity => l.lostCapacity.and noOther
     | .court => l.revoked.and l.designatedCivilAffairs
     | .other => l.otherStatutory⟩

theorem long_iff (l : Lasting) (n : FactStatus) :
    longTerm.expected l n = .established ↔
      l.unlocated = .established ∨
      ((l.dead = .established ∨ l.declaredDead = .established) ∧ n = .established) ∨
      (l.lostCapacity = .established ∧ n = .established) ∨
      (l.revoked = .established ∧ l.designatedCivilAffairs = .established) ∨
      l.otherStatutory = .established := by
  simp [longTerm, longGrounds, anyOf, either, FactStatus.and_eq_established_iff]

/-- 假设仅身份不明且暂时查找无果，长期事由中仅第一项待查。
保留并存可能，不据此认定两种实际监护同时实施。 -/
theorem search_stages (n foundBasis : FactStatus) :
    temporary.expected
      ⟨.negated, .established, .established, .negated, .negated, .negated, .negated,
       .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ n =
        .established ∧
    longTerm.expected
      ⟨foundBasis, .negated, .negated, .negated, .negated, .negated, .negated⟩ n =
        foundBasis := by
  cases n <;> cases foundBasis <;> decide

theorem revocation_alone (n : FactStatus) :
    longTerm.expected
      ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated⟩ n =
        .negated ∧
    longTerm.expected
      ⟨.negated, .negated, .negated, .negated, .established, .established, .negated⟩ n =
        .established := by
  cases n <;> decide

/-- 个案适用与法定事由分开。可并存的事由不算矛盾，冲突证据须由外部核对。 -/
@[legal_model] def duties :
    LegalModel (FactStatus → FactStatus → Emergency → Lasting → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := temporary.reading.source
     supporting := [⟨longTerm.reading.source, .relatedProvision, "对同一未成年人并查长期监护。"⟩]
     methods := [.systematic]
     conclusion := "两条各自列举事由，未写明排他顺序，分别输出民政部门的监护义务。"
     scopeNote := "证据冲突或主体未核准时两项未决。两项均成立不决定实际接管顺序。"
     externalFacts := ["民政部门与未成年人身份、事实一致性、各项事由及无其他人可任。"] },
   fun subject consistent e l n =>
     let scope := subject.and consistent
     (checked scope (temporary.expected e n), checked scope (longTerm.expected l n))⟩

theorem unresolved_case (s c : FactStatus) (e l n)
    (h : s ≠ .established ∨ c ≠ .established) :
    duties.expected s c e l n = (.undetermined, .undetermined) := by
  cases s <;> cases c <;> simp_all [duties, checked, FactStatus.and]

/-! 法源定位回归。分别核定主款、分项路径和跨条援引，避免改错条号而计算不变。 -/
example :
    [bars.reading.source, delegation.reading.source, hearing.reading.source,
     venues.reading.source, employment.reading.source, performance.reading.source,
     conducts.reading.source, staff.reading.source, temporaryGrounds.reading.source,
     mayReturn.reading.source, longGrounds.reading.source].map
      (fun x => (x.provision.article, x.provision.paragraph)) =
    [(22, "3"), (22, "1"), (22, "2"), (61, "2"), (61, "1"), (61, "4"),
     (62, "1"), (62, "2"), (92, "1"), (93, "2"), (94, "1")] := by decide

example :
    [bars.reading.supporting, employment.reading.supporting,
     temporaryGrounds.reading.supporting, longGrounds.reading.supporting].map
      (fun xs => xs.map fun x => (x.source.provision.article, x.source.provision.paragraph)) =
    [[(22, "3.1"), (22, "3.2"), (22, "3.3"), (22, "3.4")],
     [(61, "2"), (61, "3"), (2, "1")],
     [(92, "1.1"), (92, "1.2"), (92, "1.3"), (92, "1.4"), (92, "1.5"),
      (92, "1.6"), (92, "1.7")],
     [(94, "1.1"), (94, "1.2"), (94, "1.3"), (94, "1.4"), (94, "1.5")]] := by decide

end CnLaw.Semantics.MinorsProtection.Safeguards
