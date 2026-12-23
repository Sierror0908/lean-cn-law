import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 中华人民共和国民用航空法（2025年12月27日修订，2026年7月1日施行）
https://www.caac.gov.cn/XXGK/XXGK/FLFG/202512/t20251227_229597.html

第128–133条逐项判断同一损失的归责与减免，第134、135、137、138、140条
分别核对限额、声明和条款效力，第143条计算原始期间。限本章适用的承运人。
事实为成立、否定或未核定。证明要件的否定指已确定未完成举证，缺材料仍未定。
金额均为已换算的整数分，不在这里认定汇率、损害数额或最终应付金额。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.CarrierLiability
open CnLaw Organization TimePeriod

/-- 机上或上下机事故致伤亡与完全源于本人健康分别核实。 -/
@[legal_model] def injury : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 128, "1"⟩,
        "因发生在民用航空器上或者在旅客上、下民用航空器过程中的事故，造成旅客人身伤亡的，承运人应当承担责任；但是，旅客的人身伤亡完全是由于旅客本人的健康状况造成的，承运人不承担责任。"⟩
     methods := [.literal]
     conclusion := "事故致伤亡是正面条件，健康因素仅部分参与不足以免责。"
     scopeNote := "只判第128条责任基础。"
     externalFacts := ["法定场合事故致旅客伤亡、是否完全因其本人健康状况。"] },
   fun accident soleHealth => accident.and soleHealth.not⟩

theorem injury_iff (a h : FactStatus) :
    injury.expected a h = .established ↔ a = .established ∧ h = .negated := by
  cases a <;> cases h <;> decide

@[legal_model, legal_non_action] inductive Bag where
  | checked
  | unchecked
  deriving DecidableEq

@[legal_model] def bags : LegalModel (List Bag) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 129, "4"⟩,
        "托运行李和非托运行李"⟩
     methods := [.literal]
     conclusion := "两类行李均进入本条。"
     scopeNote := "个人物件随非托运行李判断。" }, [.checked, .unchecked]⟩

@[legal_model] def bagTerms : LegalModel.EnumerationMapping bags :=
  { entries := [("托运行李", [.checked]), ("非托运行李", [.unchecked])] }

/-- 同一损失按可归因部分分别调用。 -/
@[legal_model] def baggage : LegalModel
    (Bag → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 129, "1"⟩,
        "因发生在民用航空器上或者在旅客上、下民用航空器过程中的事件，造成旅客非托运行李（包括个人物件）毁灭、遗失或者损坏的，承运人应当对因其过错或者其受雇人、代理人过错造成的损失承担责任。"⟩
     supporting := [⟨⟨⟨.registered "cn_05_024", "2025-12-27", 129, "2"⟩,
        "因发生在航空运输期间的事件，造成旅客的托运行李毁灭、遗失或者损坏的，承运人应当承担责任。"⟩, .relatedProvision, "托运行李适用期间标准。"⟩,
       ⟨⟨⟨.registered "cn_05_024", "2025-12-27", 129, "3"⟩,
        "旅客行李的毁灭、遗失或者损坏是由于行李本身的自然属性、质量或者缺陷造成的，承运人在此范围内不承担责任。"⟩, .relatedProvision, "两类均按自身原因所及范围排除。"⟩,
       ⟨bags.reading.source, .relatedProvision, "区分两类。"⟩]
     methods := [.literal, .systematic]
     conclusion := "非托运须机上或上下机事件及承运方过错致损，托运只查期间内事件致损。"
     scopeNote := "限毁灭、遗失或损坏。事件不要求另证第128条事故。"
     externalFacts := ["两种场合的事件因果、承运人或受雇人或代理人过错因果、该部分是否因自然属性、质量或缺陷。"] },
   fun bag onboard during fault inherent =>
     (match bag with
      | .checked => during
      | .unchecked => onboard.and fault).and inherent.not⟩

theorem fault_difference (f : FactStatus) :
    baggage.expected .checked .negated .established f .negated = .established ∧
    baggage.expected .unchecked .established .established f .negated = f ∧
    baggage.expected .checked .established .established f .established = .negated := by
  cases f <;> decide

/-- 分别输出运输本身在期间内、损失可按期间内处理。 -/
@[legal_model] def carriage : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
     FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 130, "2"⟩,
        "航空运输期间不包括机场外的任何陆路运输、海上运输、内河运输过程；但是，此种陆路运输、海上运输、内河运输是为了履行航空运输合同而装载、交付或者转运，在没有相反证据的情况下，所发生的损失视为在航空运输期间发生的损失。承运人未经托运人同意，以其他运输方式代替合同约定采用航空方式的全部或者部分运输的，前述以其他方式履行的运输视为在航空运输期间。"⟩
     supporting := [⟨⟨⟨.registered "cn_05_024", "2025-12-27", 130, "1"⟩,
        "本法所称航空运输期间，是指在机场内、民用航空器上或者机场外降落的任何地点，托运行李、货物处于承运人掌管之下的全部期间。"⟩, .relatedProvision, "普通期间要求地点及掌管。"⟩]
     methods := [.systematic]
     conclusion := "未经同意替运直接视为期间内。场外陆海内河接驳仅在无相反证据时推定损失发生于期间内。"
     scopeNote := "限托运行李和货物。反证只阻却接驳推定。"
     externalFacts := ["机场内、机上或场外降落地，承运人掌管，场外陆海内河运输，为履行航空合同装载、交付或转运，相反证据，未经托运人同意替代约定空运。"] },
   fun place custody surface connection contrary substitution =>
     let period := substitution.or (surface.not.and (place.and custody))
     (period, period.or (surface.and (connection.and contrary.not)))⟩

theorem transfer_and_substitution (p c r : FactStatus) :
    carriage.expected p c .established .established r .negated = (.negated, r.not) ∧
    carriage.expected p c .established .negated r .established = (.established, .established) := by
  cases p <;> cases c <;> cases r <;> decide

/-- 每项单独记录完全致损证明，包装项另核包装者与质量。 -/
@[legal_model] structure CargoProof where
  inherent : FactStatus
  outsidePacker : FactStatus
  poorPacking : FactStatus
  packingSole : FactStatus
  conflict : FactStatus
  borderAct : FactStatus

@[legal_model] def cargo : LegalModel (FactStatus → CargoProof → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 131, "1"⟩,
        "因发生在航空运输期间的事件，造成货物毁灭、遗失或者损坏的，承运人应当承担责任；但是，承运人证明货物的毁灭、遗失或者损坏完全是由于下列原因之一造成的，不承担责任："⟩
     supporting := [⟨⟨⟨.registered "cn_05_024", "2025-12-27", 131, "1.1"⟩,
        "（一）货物本身的自然属性、质量或者缺陷；"⟩, .relatedProvision, "货物自身原因。"⟩,
       ⟨⟨⟨.registered "cn_05_024", "2025-12-27", 131, "1.2"⟩,
        "（二）承运人或者其受雇人、代理人以外的人包装货物并且货物包装不良；"⟩, .relatedProvision, "包装者与包装不良须兼具。"⟩,
       ⟨⟨⟨.registered "cn_05_024", "2025-12-27", 131, "1.3"⟩,
        "（三）战争或者武装冲突；"⟩, .relatedProvision, "战争或武装冲突。"⟩,
       ⟨⟨⟨.registered "cn_05_024", "2025-12-27", 131, "1.4"⟩,
        "（四）政府有关部门实施的与货物入境、出境或者过境有关的行为。"⟩, .relatedProvision, "限所列进出境或过境行为。"⟩]
     methods := [.literal]
     conclusion := "逐项核完全因果，不能合并不同项的部分原因充作一项完全原因。"
     scopeNote := "限期间内事件造成的货物毁灭、遗失、损坏。相互排斥的完全原因同时获证时未决。"
     externalFacts := ["期间内事件因果，各项完整证明。包装项分别核承运方以外的人包装、包装不良及包装完全致损。"] },
   fun event p =>
     let packing := p.outsidePacker.and (p.poorPacking.and p.packingSole)
     let causes := [p.inherent, p.packingSole, p.conflict, p.borderAct]
     if causes.count .established > 1 then .undetermined
     else event.and (p.inherent.or (packing.or (p.conflict.or p.borderAct))).not⟩

theorem packing_defence (o b s : FactStatus) :
    cargo.expected .established ⟨.negated, o, b, s, .negated, .negated⟩ = .negated ↔
      o = .established ∧ b = .established ∧ s = .established := by
  cases o <;> cases b <;> cases s <;> decide

example : cargo.expected .established
    ⟨.established, .negated, .negated, .negated, .established, .negated⟩ =
    .undetermined := by decide

example : cargo.expected .established
    ⟨.negated, .established, .established, .negated, .negated, .negated⟩ =
    .established := by decide

/-- 针对同一组措施，同时认定已全部采取和不可能采取时不裁断。 -/
@[legal_model] def delay : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 132, "1"⟩,
        "旅客、行李或者货物在航空运输中因延误造成的损失，承运人应当承担责任；但是，承运人证明本人或者其受雇人、代理人为了避免损失的发生，已经采取一切合理措施或者不可能采取此种措施的，不承担责任。"⟩
     methods := [.literal]
     conclusion := "延误须造成损失，承运方证明已尽一切合理措施或不可能采取即可抗辩。"
     scopeNote := "旅客、行李和货物均适用。矛盾证明留待核实。"
     externalFacts := ["航空运输延误因果，承运人对本人或受雇人、代理人避损措施的两项举证。"] },
   fun loss taken impossible =>
     match taken, impossible with
     | .established, .established => .undetermined
     | _, _ => loss.and (taken.or impossible).not⟩

theorem delay_liability (l t i : FactStatus) :
    delay.expected l t i = .established ↔
      l = .established ∧ t = .negated ∧ i = .negated := by
  cases l <;> cases t <;> cases i <;> decide

example : delay.expected .established .established .established = .undetermined := by decide

/-- 第一项为索赔人或代行权利人的过错证明，第二项为他人索赔旅客伤亡，第三项为旅客过错证明。 -/
@[legal_model] def reduction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 133, "1"⟩,
        "在旅客、行李运输中，经承运人证明，损失是由索赔人或者代行权利人的过错造成或者促成的，应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任。旅客以外的其他人就旅客人身伤亡提出赔偿请求时，经承运人证明，人身伤亡是旅客本人的过错造成或者促成的，同样应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任。"⟩
     supporting := [⟨⟨⟨.registered "cn_05_024", "2025-12-27", 133, "2"⟩,
        "在货物运输中，经承运人证明，损失是由索赔人或者代行权利人的过错造成或者促成的，应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任。"⟩, .relatedProvision, "货物亦适用一般路径。"⟩]
     methods := [.literal]
     conclusion := "一般路径及他人索赔旅客伤亡的特别路径均触发按过错程度减免。"
     scopeNote := "只判减免依据，不定比例。货物、行李不属于他人请求旅客伤亡赔偿。"
     externalFacts := ["承运人证明相应主体过错造成或促成损失、请求人和标的。"] },
   fun claimant otherInjury passenger => claimant.or (otherInjury.and passenger)⟩

theorem passenger_contribution (c p : FactStatus) :
    reduction.expected c .negated p = c ∧
    reduction.expected .negated .established p = p := by
  cases c <;> cases p <;> decide

/-- 已成立第128条责任时，返回限内金额、超额金额及超额部分能否免责。 -/
@[legal_model] def tiers : LegalModel
    (Nat → Nat → FactStatus → FactStatus → Nat × Nat × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 134, "2"⟩,
        "对于超过前款规定的赔偿责任限额的损害，承运人证明有下列情形之一的，不承担赔偿责任："⟩
     supporting := [⟨⟨⟨.registered "cn_05_024", "2025-12-27", 134, "1"⟩,
        "对于依据本法第一百二十八条规定所产生的赔偿责任，按照造成损害的事故发生时我国参加的相关国际民用航空公约规定的赔偿责任限额确定。"⟩, .relatedProvision, "事故时的公约限额。"⟩,
       ⟨⟨⟨.registered "cn_05_024", "2025-12-27", 134, "2.1"⟩,
        "（一）损失不是由于承运人或者其受雇人、代理人的过错造成；"⟩, .relatedProvision, "非承运方过错致损。"⟩,
       ⟨⟨⟨.registered "cn_05_024", "2025-12-27", 134, "2.2"⟩,
        "（二）损失完全是由第三人的过错造成。"⟩, .relatedProvision, "完全由第三人过错致损。"⟩,
       ⟨injury.reading.source, .relatedProvision, "先核伤亡责任。"⟩]
     methods := [.systematic]
     conclusion := "超过是严格大于，两项证明任一成立仅排除超额部分。"
     scopeNote := "分层不处理第133条减免。无超额时不存在超额免责。"
     externalFacts := ["损害、事故时适用的限额（分）、承运人对两项抗辩的举证结果。"] },
   fun loss limit noFault third =>
     (min loss limit, loss - limit, if loss > limit then noFault.or third else .negated)⟩

theorem tier_edges (n : Nat) (a b : FactStatus) :
    tiers.expected n (n+1) a b = (n, 0, .negated) ∧
    tiers.expected n n a b = (n, 0, .negated) ∧
    tiers.expected (n+1) n a b = (n, 1, a.or b) ∧
    tiers.expected 0 n a b = (0, 0, .negated) := by
  simp [tiers, Nat.min_def] <;> omega

theorem excess_only (loss limit : Nat) (h : limit < loss) (a b : FactStatus) :
    tiers.expected loss limit a b = (limit, loss - limit, .established) ↔
      a = .established ∨ b = .established := by
  simp [tiers, h, Nat.min_eq_right (Nat.le_of_lt h)]
  cases a <;> cases b <;> decide

/-- 同一行李或货物可以分别发生实物损失和延误损失。 -/
@[legal_model, legal_non_action] inductive Claim where
  | bagDamage
  | cargoDamage
  | passengerDelay
  | bagDelay
  | cargoDelay
  deriving DecidableEq

@[legal_model] def claims : LegalModel (List Claim) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 135, "1"⟩,
        "行李、货物毁灭、遗失、损坏，或者旅客、行李和货物延误"⟩
     methods := [.literal]
     conclusion := "实物损失分两类，延误分三类。"
     scopeNote := "旅客伤亡另按第134条。" },
   [.bagDamage, .cargoDamage, .passengerDelay, .bagDelay, .cargoDelay]⟩

@[legal_model] def claimTerms : LegalModel.EnumerationMapping claims :=
  { entries := [("行李、货物毁灭、遗失、损坏", [.bagDamage, .cargoDamage]),
                ("旅客、行李和货物延误", [.passengerDelay, .bagDelay, .cargoDelay])] }

/-- 从按事由、时点核定的限额表取值，适用于通常限额可援用的场合。 -/
@[legal_model] def ordinary : LegalModel (Claim → Nat → (Claim → Nat) → (Claim → Nat) → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 135, "1"⟩,
        "在航空运输中，行李、货物毁灭、遗失、损坏，或者旅客、行李和货物延误所造成的损失，承运人的赔偿责任，以造成损害的事件或者延误发生时我国参加的相关国际民用航空公约规定的赔偿责任限额为限。"⟩
     methods := [.literal]
     conclusion := "实物损失取事件时限额，延误取延误时限额。"
     scopeNote := "限额截取前已核定责任金额，另查特别声明与限额丧失。"
     externalFacts := ["损失及按两时点核定的相应公约限额（分）。"] },
   fun kind loss atEvent atDelay =>
     min loss (match kind with
       | .bagDamage | .cargoDamage => atEvent kind
       | _ => atDelay kind)⟩

theorem loss_clocks (n : Nat) (e d : Claim → Nat) :
    ordinary.expected .cargoDamage n e d = min n (e .cargoDamage) ∧
    ordinary.expected .cargoDelay n e d = min n (d .cargoDelay) ∧
    ordinary.expected .bagDamage n e d = min n (e .bagDamage) ∧
    ordinary.expected .bagDelay n e d = min n (d .bagDelay) ∧
    ordinary.expected .passengerDelay n e d = min n (d .passengerDelay) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cap_edges (k : Claim) (n : Nat) :
    ordinary.expected k n (fun _ => n+1) (fun _ => n+1) = n ∧
    ordinary.expected k n (fun _ => n) (fun _ => n) = n ∧
    ordinary.expected k (n+1) (fun _ => n) (fun _ => n) = n := by
  cases k <;> simp [ordinary, Nat.min_def]

/-- 是否须在声明金额范围内负责。外层缺失为举证待核，内层缺失为已确定未证高报。 -/
@[legal_model] def declaration : LegalModel
    (FactStatus → FactStatus → FactStatus → Nat → Option (Option Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 137, "1"⟩,
        "旅客或者托运人在交运托运行李或者货物时，特别声明在目的地点交付时的利益，并在必要时支付附加费的，除承运人证明旅客或者托运人声明的金额高于托运行李或者货物在目的地点交付时的实际利益外，承运人应当在声明金额范围内承担责任。"⟩
     methods := [.literal]
     conclusion := "必要时才查附加费。高于不含等额，承运人未能证明高报时仍依声明范围。"
     scopeNote := "限旅客或托运人交运托运行李或货物。高报例外不决定替代金额。"
     externalFacts := ["交运时特别声明目的地交付利益、缴费必要性与支付、声明额及已证明实际利益（分）、高报举证是否已失败。"] },
   fun declared necessary paid amount proof =>
     let eligible := declared.and (necessary.not.or paid)
     match proof with
     | none => FactStatus.undetermined.and eligible
     | some none => eligible
     | some (some value) => if amount > value then .negated else eligible⟩

theorem declaration_edges (n : Nat) (paid : FactStatus) :
    declaration.expected .established .negated paid n (some (some (n+1))) = .established ∧
    declaration.expected .established .established paid n (some (some n)) = paid ∧
    declaration.expected .established .negated paid (n+1) (some (some n)) = .negated := by
  cases paid <;> simp [declaration, FactStatus.not, FactStatus.and, FactStatus.or]

theorem missing_interest (n : Nat) (paid : FactStatus) :
    declaration.expected .established .negated paid n none = .undetermined ∧
    declaration.expected .established .negated paid n (some none) = .established := by
  cases paid <;> exact ⟨rfl, rfl⟩

/-- 对每一包件判断重量是否计入，避免重复计重。 -/
@[legal_model] def includeWeight : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 137, "2"⟩,
        "托运行李或者货物的一部分或者托运行李、货物中的任何物件毁灭、遗失、损坏或者延误的，用以确定承运人赔偿责任限额的重量，仅为该一包件或者数包件的总重量；但是，因托运行李或者货物的一部分或者托运行李、货物中的任何物件的毁灭、遗失、损坏或者延误，影响同一份行李票或者同一份航空货运单所列其他包件的价值的，确定承运人的赔偿责任限额时，此种包件的总重量也应当考虑在内。"⟩
     methods := [.literal]
     conclusion := "直接涉损包件计入，其他包件须同单且价值受影响。"
     scopeNote := "仅部分损失或延误的计重范围，不设每公斤金额。"
     externalFacts := ["该包件直接涉损、同一行李票或航空货运单、价值受牵连。"] },
   fun direct same affected => direct.or (same.and affected)⟩

theorem other_package (s a : FactStatus) :
    includeWeight.expected .negated s a = .established ↔
      s = .established ∧ a = .established := by
  cases s <;> cases a <;> decide

@[legal_model] def severance : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 138, "1"⟩,
        "任何旨在免除本法规定的承运人责任或者降低本法规定的赔偿责任限额的条款，均属无效；但是，此种条款的无效，不影响整个航空运输合同的效力。"⟩
     methods := [.literal]
     conclusion := "任一目的均使条款无效，合同整体效力维持独立判断。"
     scopeNote := "输出本条无效事由及合同整体效力，不排除其他无效原因。"
     externalFacts := ["旨在免责、旨在降低法定限额、独立核定的合同整体效力。"] },
   fun exclude lower contract => (exclude.or lower, contract)⟩

theorem clause_only (x y c : FactStatus) :
    severance.expected x y c = (.established, c) ↔
      x = .established ∨ y = .established := by
  cases x <;> cases y <;> cases c <;> decide

/-- 每一行为人单独核实造成损失的作为或不作为。 -/
@[legal_model] def misconduct : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 140, "1"⟩,
        "经证明，航空运输中的损失是由于承运人或者其受雇人、代理人的故意或者明知可能造成损失而轻率地作为或者不作为造成的，承运人无权援用本法有关旅客延误以及行李运输赔偿责任限制的规定。"⟩
     methods := [.literal]
     conclusion := "故意独立成立；轻率还须明知可能造成损失。"
     scopeNote := "限已证明与航空运输损失有因果关系的行为，作为和不作为均查。"
     externalFacts := ["故意、明知风险、轻率的证明结果。"] },
   fun intent knowledge reckless => intent.or (knowledge.and reckless)⟩

@[legal_model] def forfeiture : LegalModel
    (Claim → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 140, "2"⟩,
        "证明承运人的受雇人、代理人有此种作为或者不作为的，还应当证明该受雇人、代理人是在受雇、代理范围内行事。"⟩
     supporting := [⟨misconduct.reading.source, .relatedProvision, "承运人本人和受雇人、代理人的行为标准与限额种类。"⟩,
       ⟨claims.reading.source, .relatedProvision, "按第135条损失区分。"⟩]
     methods := [.systematic]
     conclusion := "承运人本人行为独立判断。受雇人或代理人须另证行为在范围内。"
     scopeNote := "仅判断第140条是否剥夺限额抗辩，货物两类均未列入。"
     externalFacts := ["承运人及所查受雇人或代理人的致损行为证明、后者职务范围证明。"] },
   fun kind carrier staff withinScope =>
     match kind with
     | .cargoDamage | .cargoDelay => .negated
     | _ => carrier.or (staff.and withinScope)⟩

theorem cargo_not_listed (c s w : FactStatus) :
    forfeiture.expected .cargoDamage c s w = .negated ∧
    forfeiture.expected .cargoDelay c s w = .negated ∧
    forfeiture.expected .passengerDelay .established s w = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem staff_recklessness (k r w : FactStatus) :
    forfeiture.expected .bagDamage .negated (misconduct.expected .negated k r) w =
      .established ↔ (k = .established ∧ r = .established) ∧ w = .established := by
  cases k <;> cases r <;> cases w <;> decide

@[legal_model, legal_non_action] inductive Start where
  | arrival
  | due
  | termination
  deriving DecidableEq

@[legal_model] def starts : LegalModel (List Start) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 143, "1"⟩,
        "民用航空器到达目的地点、应当到达目的地点或者运输终止"⟩
     methods := [.literal]
     conclusion := "逐一保留实际到达、应到、终止。"
     scopeNote := "并存时不按列举次序择日。" }, [.arrival, .due, .termination]⟩

@[legal_model] def startTerms : LegalModel.EnumerationMapping starts :=
  { entries := [("民用航空器到达目的地点", [.arrival]), ("应当到达目的地点", [.due]),
                ("运输终止", [.termination])] }

/-- 原始届满日。未选定起算事由或没有有效日期时不推算。 -/
@[legal_model] def expiry : LegalModel (Option Start → (Start → Option Ymd) → Option Ymd) :=
  ⟨{ source := ⟨⟨.registered "cn_05_024", "2025-12-27", 143, "1"⟩,
        "航空运输的诉讼时效期间为二年，自民用航空器到达目的地点、应当到达目的地点或者运输终止之日起计算。"⟩
     supporting := [⟨⟨⟨.registered "cn_03_001", "2020-05-28", 201, "1"⟩,
         "按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。"⟩,
         .companionNorm, "起日不计。"⟩,
       ⟨⟨⟨.registered "cn_03_001", "2020-05-28", 202, "1"⟩,
         "按照年、月计算期间的，到期月的对应日为期间的最后一日；没有对应日的，月末日为期间的最后一日。"⟩,
         .companionNorm, "对应日或月末。"⟩]
     methods := [.systematic]
     conclusion := "从选定事由按公历加二年，无对应日取月末。"
     scopeNote := "仅计算未经调整的末日，不裁判中止、中断、顺延或条约适用。"
     externalFacts := ["起算事由及相应日期。"] },
   fun selected dates => (selected.bind dates).bind fun d => d.addYearsClamped? 2⟩

theorem absent_expiry (k : Option Start) (dates : Start → Option Ymd) :
    expiry.expected k dates = none ↔
      (k.bind dates).all (fun d => !d.valid) = true := by
  change ((k.bind dates).bind fun d => d.addYearsClamped? 2) = none ↔ _
  cases k.bind dates with
  | none => simp
  | some d => cases h : d.valid <;> simp [Ymd.addYearsClamped?, h]

theorem two_year_end (k : Start) (dates : Start → Option Ymd) (d : Ymd)
    (hd : dates k = some d) (hv : d.valid = true) :
    expiry.expected (some k) dates =
      some ⟨d.year + 2, d.month, min d.day (daysInMonth (d.year + 2) d.month)⟩ := by
  simp [expiry, hd, Ymd.addYearsClamped?, hv]

/-- 仅核是否未过末日。待查或存在调整事项时，不用原始末日代替最终末日。 -/
@[legal_model] def timely : LegalModel
    (Option Start → (Start → Option Ymd) → Ymd → FactStatus → FactStatus) :=
  ⟨{ source := expiry.reading.source
     methods := [.systematic]
     conclusion := "在排除调整且日期有效时，起算事由当日至原始末日均未过期。"
     scopeNote := "起诉早于起算事件或调整未排除时未决。不判受理或时效抗辩结果。"
     externalFacts := ["日期及是否存在须另算的中止、中断、休假顺延等事项。"] },
   fun k dates filing adjustment =>
     match k.bind dates, expiry.expected k dates with
     | some d, some last =>
       if filing.valid && d.toOrdinal ≤ filing.toOrdinal && adjustment == .negated then
         FactStatus.ofBool (decide (filing.toOrdinal ≤ last.toOrdinal))
       else .undetermined
     | _, _ => .undetermined⟩

theorem filing_boundary (k : Start) (dates : Start → Option Ymd) (d last f : Ymd)
    (start : dates k = some d) (finish : expiry.expected (some k) dates = some last)
    (valid : f.valid = true) (after : d.toOrdinal ≤ f.toOrdinal) :
    (timely.expected (some k) dates f .negated = .established ↔
      f.toOrdinal ≤ last.toOrdinal) ∧
    (timely.expected (some k) dates f .negated = .negated ↔
      last.toOrdinal < f.toOrdinal) ∧
    (f.toOrdinal + 1 = last.toOrdinal ∨ f.toOrdinal = last.toOrdinal →
      timely.expected (some k) dates f .negated = .established) ∧
    (f.toOrdinal = last.toOrdinal + 1 →
      timely.expected (some k) dates f .negated = .negated) := by
  unfold timely
  simp [start, finish, valid, after, FactStatus.ofBool]
  split <;> simp_all <;> omega

theorem adjustment_pending (k : Option Start) (dates : Start → Option Ymd) (f : Ymd)
    (a : FactStatus) (h : a ≠ .negated) :
    timely.expected k dates f a = .undetermined := by
  unfold timely
  cases a <;> simp_all <;> split <;> simp

example : expiry.expected (some .termination) (fun _ => some ⟨2028, 2, 29⟩) =
    some ⟨2030, 2, 28⟩ := by decide

example : expiry.expected (some .due) (fun _ => some ⟨2027, 2, 29⟩) = none := by decide

-- 同一航班实际晚到一天，改选起算事由足以改变原始期间判断。
example :
    let dates : Start → Option Ymd := fun
      | .arrival => some ⟨2026, 7, 2⟩
      | .due => some ⟨2026, 7, 1⟩
      | .termination => none
    timely.expected (some .arrival) dates ⟨2028, 7, 2⟩ .negated = .established ∧
    timely.expected (some .due) dates ⟨2028, 7, 2⟩ .negated = .negated ∧
    timely.expected none dates ⟨2028, 7, 2⟩ .negated = .undetermined := by decide

-- 防止改版时将现行模型误挂到相邻条文，逐组检查主引和分项位置。
example :
    [injury.reading, baggage.reading, carriage.reading, cargo.reading, delay.reading,
     reduction.reading, tiers.reading, ordinary.reading, declaration.reading,
     includeWeight.reading, severance.reading, misconduct.reading, forfeiture.reading,
     expiry.reading, bags.reading, claims.reading, starts.reading].map
       (fun r => r.source.provision.article) =
      [128, 129, 130, 131, 132, 133, 134, 135, 137, 137, 138, 140, 140, 143, 129, 135, 143] := by
  decide

example :
    [baggage.reading, carriage.reading, cargo.reading, reduction.reading, tiers.reading,
     forfeiture.reading, expiry.reading].flatMap (fun r => r.supporting.map fun e =>
        (e.source.provision.article, e.source.provision.paragraph)) =
      [(129, "2"), (129, "3"), (129, "4"), (130, "1"),
       (131, "1.1"), (131, "1.2"), (131, "1.3"), (131, "1.4"), (133, "2"),
       (134, "1"), (134, "2.1"), (134, "2.2"), (128, "1"),
       (140, "1"), (135, "1"), (201, "1"), (202, "1")] := by
  decide

/-! ## NormVerify 逐条逐款结构化对照投影（第 128–135、137、138、140、143 条） -/

/-- 第 131 条第 1 款四项法定货物免责事由枚举。 -/
@[legal_model, legal_non_action] inductive CargoExemptionCause where
  | inherent | poorPacking | warConflict | borderAct
  deriving DecidableEq

@[legal_model] def art131Causes : LegalModel (List CargoExemptionCause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 131, "1"⟩,
     "因发生在航空运输期间的事件，造成货物毁灭、遗失或者损坏的，承运人应当承担责任；但是，承运人证明货物的毁灭、遗失或者损坏完全是由于下列原因之一造成的，不承担责任：\n（一）货物本身的自然属性、质量或者缺陷；\n（二）承运人或者其受雇人、代理人以外的人包装货物并且货物包装不良；\n（三）战争或者武装冲突；\n（四）政府有关部门实施的与货物入境、出境或者过境有关的行为。"⟩
    "第 131 条完整列举四项承运人举证完全因果即可免责的货物损毁原因。"
    "完整覆盖第 131 条统领句及全部四项，实体判断见 cargo。"
    [.inherent, .poorPacking, .warConflict, .borderAct]

@[legal_model] def art131CausesMapping : LegalModel.EnumerationMapping art131Causes :=
  art131Causes.mapAtoms [
    ("货物本身的自然属性、质量或者缺陷", .inherent),
    ("承运人或者其受雇人、代理人以外的人包装货物并且货物包装不良", .poorPacking),
    ("战争或者武装冲突", .warConflict),
    ("政府有关部门实施的与货物入境、出境或者过境有关的行为", .borderAct)
  ]

/-- 《民用航空法》承运人责任专题逐款对照条款标记。 -/
@[legal_model, legal_non_action] inductive AviationLiabilityNormClause where
  | art128Injury
  | art129p1Unchecked
  | art129p2Checked
  | art129p3Inherent
  | art129p4Def
  | art130p1Period
  | art130p2SurfaceSub
  | art131Intro
  | art132Delay
  | art133p1Claimant
  | art133p1OtherInjury
  | art133p2Cargo
  | art134p1Limit
  | art134p2Intro
  | art134p2Item1
  | art134p2Item2
  | art135OrdinaryLimit
  | art137p1Declaration
  | art137p2BaseWeight
  | art137p2AffectedWeight
  | art138Severance
  | art140p1Forfeiture
  | art140p2StaffScope
  | art143Limitation
  deriving DecidableEq

@[legal_model] def art128Clause : LegalModel (List AviationLiabilityNormClause) :=
  injury.withExpected [.art128Injury]
    (conclusion := "第 128 条：航空器上或上下机事故致旅客伤亡承运人担责，完全因本人健康免责。")
    (scopeNote := "对照第 128 条全文，实体判断见 injury。")

@[legal_model] def art128Mapping : LegalModel.EnumerationMapping art128Clause :=
  art128Clause.mapSingleExplicit
    "因发生在民用航空器上或者在旅客上、下民用航空器过程中的事故，造成旅客人身伤亡的，承运人应当承担责任；但是，旅客的人身伤亡完全是由于旅客本人的健康状况造成的，承运人不承担责任"
    [.art128Injury]

@[norm_projection] def art128Projection : LegalModel.EnumerationProjection art128Clause :=
  art128Mapping.statement .duty "承运人"
    (decode := art128Mapping.decodeExact "应当承担责任"
      "因发生在民用航空器上或者在旅客上、下民用航空器过程中的事故，造成旅客人身伤亡的，承运人应当承担责任；但是，旅客的人身伤亡完全是由于旅客本人的健康状况造成的，承运人不承担责任")
    (prerequisites := ["因发生在民用航空器上或者在旅客上、下民用航空器过程中的事故，造成旅客人身伤亡"])
    (exceptions := ["旅客的人身伤亡完全是由于旅客本人的健康状况造成的"])

@[legal_model] def art129p1Clause : LegalModel (List AviationLiabilityNormClause) :=
  baggage.withExpected [.art129p1Unchecked]
    (conclusion := "第 129 条第 1 款：非托运行李因机上或上下机事件损毁，承运人对过错损失担责。")
    (scopeNote := "对照第 129 条第 1 款全文，实体判断见 baggage。")

@[legal_model] def art129p1Mapping : LegalModel.EnumerationMapping art129p1Clause :=
  art129p1Clause.mapSingleExplicit
    "因发生在民用航空器上或者在旅客上、下民用航空器过程中的事件，造成旅客非托运行李（包括个人物件）毁灭、遗失或者损坏的，承运人应当对因其过错或者其受雇人、代理人过错造成的损失承担责任"
    [.art129p1Unchecked]

@[norm_projection] def art129p1Projection : LegalModel.EnumerationProjection art129p1Clause :=
  art129p1Mapping.statement .duty "承运人"
    (decode := art129p1Mapping.decodeWrapped
      "因发生在民用航空器上或者在旅客上、下民用航空器过程中的事件，造成旅客非托运行李（包括个人物件）毁灭、遗失或者损坏的，承运人应当")
    (prerequisites := ["因发生在民用航空器上或者在旅客上、下民用航空器过程中的事件，造成旅客非托运行李（包括个人物件）毁灭、遗失或者损坏"])

@[legal_model] def art129p2Clause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 129, "2"⟩,
     "因发生在航空运输期间的事件，造成旅客的托运行李毁灭、遗失或者损坏的，承运人应当承担责任。"⟩
    "第 129 条第 2 款：航空运输期间事件致托运行李损毁承运人担责。"
    "对照第 129 条第 2 款全文，实体判断见 baggage。"
    [.art129p2Checked]

@[legal_model] def art129p2Mapping : LegalModel.EnumerationMapping art129p2Clause :=
  art129p2Clause.mapSingleExplicit
    "因发生在航空运输期间的事件，造成旅客的托运行李毁灭、遗失或者损坏的，承运人应当承担责任"
    [.art129p2Checked]

@[norm_projection] def art129p2Projection : LegalModel.EnumerationProjection art129p2Clause :=
  art129p2Mapping.statement .duty "承运人"
    (decode := art129p2Mapping.decodeWrapped
      "因发生在航空运输期间的事件，造成旅客的托运行李毁灭、遗失或者损坏的，承运人")
    (prerequisites := ["因发生在航空运输期间的事件，造成旅客的托运行李毁灭、遗失或者损坏"])

@[legal_model] def art129p3Clause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 129, "3"⟩,
     "旅客行李的毁灭、遗失或者损坏是由于行李本身的自然属性、质量或者缺陷造成的，承运人在此范围内不承担责任。"⟩
    "第 129 条第 3 款：因行李本身自然属性、质量或缺陷造成损毁，承运人在此范围内免责。"
    "对照第 129 条第 3 款全文，实体判断见 baggage。"
    [.art129p3Inherent]

@[legal_model] def art129p3Mapping : LegalModel.EnumerationMapping art129p3Clause :=
  art129p3Clause.mapSingleExplicit
    "旅客行李的毁灭、遗失或者损坏是由于行李本身的自然属性、质量或者缺陷造成的，承运人在此范围内不承担责任"
    [.art129p3Inherent]

@[norm_projection] def art129p3Projection : LegalModel.EnumerationProjection art129p3Clause :=
  art129p3Mapping.statement .exemption "承运人"
    (decode := art129p3Mapping.decodeWrapped
      "旅客行李的毁灭、遗失或者损坏是由于行李本身的自然属性、质量或者缺陷造成的，承运人")
    (prerequisites := ["旅客行李的毁灭、遗失或者损坏是由于行李本身的自然属性、质量或者缺陷造成的"])
    (territorialScope := some "在此范围内")

@[legal_model] def art129p4Clause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 129, "4"⟩,
     "本法所称行李，包括托运行李和非托运行李。"⟩
    "第 129 条第 4 款：行李包括托运行李和非托运行李。"
    "对照第 129 条第 4 款全文，分类定义见 bags。"
    [.art129p4Def]

@[legal_model] def art129p4Mapping : LegalModel.EnumerationMapping art129p4Clause :=
  art129p4Clause.mapSingleExplicit "本法所称行李，包括托运行李和非托运行李" [.art129p4Def]

@[norm_projection] def art129p4Projection : LegalModel.EnumerationProjection art129p4Clause :=
  art129p4Mapping.statement .composition "本法"
    (decode := art129p4Mapping.decodeExact "界定行李包括托运行李和非托运行李"
      "本法所称行李，包括托运行李和非托运行李")
    (territorialScope := some "民用航空运输")

@[legal_model] def art130p1Clause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 130, "1"⟩,
     "本法所称航空运输期间，是指在机场内、民用航空器上或者机场外降落的任何地点，托运行李、货物处于承运人掌管之下的全部期间。"⟩
    "第 130 条第 1 款：界定航空运输期间为法定地点内托运行李、货物处于承运人掌管之下的全部期间。"
    "对照第 130 条第 1 款全文，实体判断见 carriage。"
    [.art130p1Period]

@[legal_model] def art130p1Mapping : LegalModel.EnumerationMapping art130p1Clause :=
  art130p1Clause.mapSingleExplicit
    "本法所称航空运输期间，是指在机场内、民用航空器上或者机场外降落的任何地点，托运行李、货物处于承运人掌管之下的全部期间"
    [.art130p1Period]

@[norm_projection] def art130p1Projection : LegalModel.EnumerationProjection art130p1Clause :=
  art130p1Mapping.statement .composition "本法"
    (decode := art130p1Mapping.decodeExact
      "界定航空运输期间为托运行李、货物处于承运人掌管之下的全部期间"
      "本法所称航空运输期间，是指在机场内、民用航空器上或者机场外降落的任何地点，托运行李、货物处于承运人掌管之下的全部期间")
    (territorialScope := some "在机场内、民用航空器上或者机场外降落的任何地点")

@[legal_model] def art130p2Clause : LegalModel (List AviationLiabilityNormClause) :=
  carriage.withExpected [.art130p2SurfaceSub]
    (conclusion := "第 130 条第 2 款：航空运输期间不含机场外陆海内河运输，但接驳推定及未经同意替运除外。")
    (scopeNote := "对照第 130 条第 2 款全文，实体判断见 carriage。")

@[legal_model] def art130p2Mapping : LegalModel.EnumerationMapping art130p2Clause :=
  art130p2Clause.mapSingleExplicit
    "航空运输期间不包括机场外的任何陆路运输、海上运输、内河运输过程；但是，此种陆路运输、海上运输、内河运输是为了履行航空运输合同而装载、交付或者转运，在没有相反证据的情况下，所发生的损失视为在航空运输期间发生的损失。承运人未经托运人同意，以其他运输方式代替合同约定采用航空方式的全部或者部分运输的，前述以其他方式履行的运输视为在航空运输期间"
    [.art130p2SurfaceSub]

@[norm_projection] def art130p2Projection : LegalModel.EnumerationProjection art130p2Clause :=
  art130p2Mapping.statement .composition "本法"
    (decode := art130p2Mapping.decodeExact
      "界定航空运输期间不包括机场外的陆路、海上、内河运输过程，但为履行航空运输合同而装载、交付或转运的除外，且承运人未经同意以其他运输方式代替航空运输的视为在航空运输期间"
      "航空运输期间不包括机场外的任何陆路运输、海上运输、内河运输过程；但是，此种陆路运输、海上运输、内河运输是为了履行航空运输合同而装载、交付或者转运，在没有相反证据的情况下，所发生的损失视为在航空运输期间发生的损失。承运人未经托运人同意，以其他运输方式代替合同约定采用航空方式的全部或者部分运输的，前述以其他方式履行的运输视为在航空运输期间")
    (prerequisites := [
      "陆路运输、海上运输、内河运输是为了履行航空运输合同而装载、交付或者转运",
      "承运人未经托运人同意，以其他运输方式代替合同约定采用航空方式的全部或者部分运输"
    ])
    (exceptions := ["在没有相反证据的情况下，所发生的损失视为在航空运输期间发生的损失"])
    (territorialScope := some "机场外的任何陆路运输、海上运输、内河运输过程")

@[legal_model] def art131IntroClause : LegalModel (List AviationLiabilityNormClause) :=
  cargo.withExpected [.art131Intro]
    (conclusion := "第 131 条统领句：期间内事件致货物损毁承运人担责，证明完全因所列四项之一免责。")
    (scopeNote := "对照第 131 条统领句，四项原因明细见 art131CausesMapping。")

@[legal_model] def art131IntroMapping : LegalModel.EnumerationMapping art131IntroClause :=
  art131IntroClause.mapSingleExplicit
    "因发生在航空运输期间的事件，造成货物毁灭、遗失或者损坏的，承运人应当承担责任；但是，承运人证明货物的毁灭、遗失或者损坏完全是由于下列原因之一造成的，不承担责任"
    [.art131Intro]

@[norm_projection] def art131IntroProjection : LegalModel.EnumerationProjection art131IntroClause :=
  art131IntroMapping.statement .duty "承运人"
    (decode := art131IntroMapping.decodeExact "应当承担责任"
      "因发生在航空运输期间的事件，造成货物毁灭、遗失或者损坏的，承运人应当承担责任；但是，承运人证明货物的毁灭、遗失或者损坏完全是由于下列原因之一造成的，不承担责任")
    (prerequisites := ["因发生在航空运输期间的事件，造成货物毁灭、遗失或者损坏"])
    (exceptions := [
      "货物本身的自然属性、质量或者缺陷",
      "承运人或者其受雇人、代理人以外的人包装货物并且货物包装不良",
      "战争或者武装冲突",
      "政府有关部门实施的与货物入境、出境或者过境有关的行为"
    ])

@[legal_model] def art132Clause : LegalModel (List AviationLiabilityNormClause) :=
  delay.withExpected [.art132Delay]
    (conclusion := "第 132 条：航空运输延误致损承运人担责，证明已尽一切合理措施或不可能采取的免责。")
    (scopeNote := "对照第 132 条全文，实体判断见 delay。")

@[legal_model] def art132Mapping : LegalModel.EnumerationMapping art132Clause :=
  art132Clause.mapSingleExplicit
    "旅客、行李或者货物在航空运输中因延误造成的损失，承运人应当承担责任；但是，承运人证明本人或者其受雇人、代理人为了避免损失的发生，已经采取一切合理措施或者不可能采取此种措施的，不承担责任"
    [.art132Delay]

@[norm_projection] def art132Projection : LegalModel.EnumerationProjection art132Clause :=
  art132Mapping.statement .duty "承运人"
    (decode := art132Mapping.decodeExact "应当承担责任"
      "旅客、行李或者货物在航空运输中因延误造成的损失，承运人应当承担责任；但是，承运人证明本人或者其受雇人、代理人为了避免损失的发生，已经采取一切合理措施或者不可能采取此种措施的，不承担责任")
    (prerequisites := ["旅客、行李或者货物在航空运输中因延误造成的损失"])
    (exceptions := ["承运人证明本人或者其受雇人、代理人为了避免损失的发生，已经采取一切合理措施或者不可能采取此种措施"])

@[legal_model] def art133p1ClaimantClause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 133, "1"⟩,
     "在旅客、行李运输中，经承运人证明，损失是由索赔人或者代行权利人的过错造成或者促成的，应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任。"⟩
    "第 133 条第 1 款前句：旅客、行李运输中索赔人或代行权利人过错按程度减免承运人责任。"
    "对照第 133 条第 1 款前句，实体判断见 reduction。"
    [.art133p1Claimant]

@[legal_model] def art133p1ClaimantMapping : LegalModel.EnumerationMapping art133p1ClaimantClause :=
  art133p1ClaimantClause.mapSingleExplicit
    "在旅客、行李运输中，经承运人证明，损失是由索赔人或者代行权利人的过错造成或者促成的，应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任"
    [.art133p1Claimant]

@[norm_projection] def art133p1ClaimantProjection : LegalModel.EnumerationProjection art133p1ClaimantClause :=
  art133p1ClaimantMapping.statement .exemption "承运人"
    (decode := art133p1ClaimantMapping.decodeWrapped
      "在旅客、行李运输中，经承运人证明，损失是由索赔人或者代行权利人的过错造成或者促成的，应当根据造成或者促成此种损失的过错的程度，")
    (prerequisites := ["经承运人证明", "损失是由索赔人或者代行权利人的过错造成或者促成的"])
    (territorialScope := some "旅客、行李运输")

@[legal_model] def art133p1OtherClause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 133, "1"⟩,
     "旅客以外的其他人就旅客人身伤亡提出赔偿请求时，经承运人证明，人身伤亡是旅客本人的过错造成或者促成的，同样应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任。"⟩
    "第 133 条第 1 款后句：他人就旅客伤亡索赔时旅客本人过错同样按程度减免承运人责任。"
    "对照第 133 条第 1 款后句，实体判断见 reduction。"
    [.art133p1OtherInjury]

@[legal_model] def art133p1OtherMapping : LegalModel.EnumerationMapping art133p1OtherClause :=
  art133p1OtherClause.mapSingleExplicit
    "旅客以外的其他人就旅客人身伤亡提出赔偿请求时，经承运人证明，人身伤亡是旅客本人的过错造成或者促成的，同样应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任"
    [.art133p1OtherInjury]

@[norm_projection] def art133p1OtherProjection : LegalModel.EnumerationProjection art133p1OtherClause :=
  art133p1OtherMapping.statement .exemption "承运人"
    (decode := art133p1OtherMapping.decodeWrapped
      "旅客以外的其他人就旅客人身伤亡提出赔偿请求时，经承运人证明，人身伤亡是旅客本人的过错造成或者促成的，同样应当根据造成或者促成此种损失的过错的程度，")
    (prerequisites := [
      "旅客以外的其他人就旅客人身伤亡提出赔偿请求",
      "经承运人证明",
      "人身伤亡是旅客本人的过错造成或者促成的"
    ])
    (territorialScope := some "旅客人身伤亡赔偿请求")

@[legal_model] def art133p2Clause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 133, "2"⟩,
     "在货物运输中，经承运人证明，损失是由索赔人或者代行权利人的过错造成或者促成的，应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任。"⟩
    "第 133 条第 2 款：货物运输中索赔人或代行权利人过错按程度减免承运人责任。"
    "对照第 133 条第 2 款全文，实体判断见 reduction。"
    [.art133p2Cargo]

@[legal_model] def art133p2Mapping : LegalModel.EnumerationMapping art133p2Clause :=
  art133p2Clause.mapSingleExplicit
    "在货物运输中，经承运人证明，损失是由索赔人或者代行权利人的过错造成或者促成的，应当根据造成或者促成此种损失的过错的程度，相应免除或者减轻承运人的责任"
    [.art133p2Cargo]

@[norm_projection] def art133p2Projection : LegalModel.EnumerationProjection art133p2Clause :=
  art133p2Mapping.statement .exemption "承运人"
    (decode := art133p2Mapping.decodeWrapped
      "在货物运输中，经承运人证明，损失是由索赔人或者代行权利人的过错造成或者促成的，应当根据造成或者促成此种损失的过错的程度，")
    (prerequisites := ["经承运人证明", "损失是由索赔人或者代行权利人的过错造成或者促成的"])
    (territorialScope := some "货物运输")

@[legal_model] def art134p1Clause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 134, "1"⟩,
     "对于依据本法第一百二十八条规定所产生的赔偿责任，按照造成损害的事故发生时我国参加的相关国际民用航空公约规定的赔偿责任限额确定。"⟩
    "第 134 条第 1 款：第 128 条赔偿责任按事故发生时我国参加的相关国际民用航空公约限额确定。"
    "对照第 134 条第 1 款全文，分层计算见 tiers。"
    [.art134p1Limit]

@[legal_model] def art134p1Mapping : LegalModel.EnumerationMapping art134p1Clause :=
  art134p1Clause.mapSingleExplicit
    "对于依据本法第一百二十八条规定所产生的赔偿责任，按照造成损害的事故发生时我国参加的相关国际民用航空公约规定的赔偿责任限额确定"
    [.art134p1Limit]

@[norm_projection] def art134p1Projection : LegalModel.EnumerationProjection art134p1Clause :=
  art134p1Mapping.statement .procedure "承运人"
    (decode := art134p1Mapping.decodeExact
      "按照我国参加的相关国际民用航空公约规定的赔偿责任限额确定赔偿责任"
      "对于依据本法第一百二十八条规定所产生的赔偿责任，按照造成损害的事故发生时我国参加的相关国际民用航空公约规定的赔偿责任限额确定")
    (prerequisites := ["依据本法第一百二十八条规定所产生的赔偿责任"])
    (proceduralTiming := some "造成损害的事故发生时")
    (territorialScope := some "国际航空运输")

@[legal_model] def art134p2IntroClause : LegalModel (List AviationLiabilityNormClause) :=
  tiers.withExpected [.art134p2Intro]
    (conclusion := "第 134 条第 2 款统领句：超限额损害承运人证明具有所列两项情形之一的免责。")
    (scopeNote := "对照第 134 条第 2 款统领句，实体判断见 tiers。")

@[legal_model] def art134p2IntroMapping : LegalModel.EnumerationMapping art134p2IntroClause :=
  art134p2IntroClause.mapSingleExplicit
    "对于超过前款规定的赔偿责任限额的损害，承运人证明有下列情形之一的，不承担赔偿责任"
    [.art134p2Intro]

@[norm_projection] def art134p2IntroProjection : LegalModel.EnumerationProjection art134p2IntroClause :=
  art134p2IntroMapping.statement .exemption "承运人"
    (decode := art134p2IntroMapping.decodeWrapped
      "对于超过前款规定的赔偿责任限额的损害，承运人证明有下列情形之一的，")
    (prerequisites := ["对于超过前款规定的赔偿责任限额的损害", "承运人证明有下列情形之一"])
    (territorialScope := some "超过赔偿责任限额的损害")

@[legal_model] def art134p2Item1Clause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 134, "2.1"⟩,
     "（一）损失不是由于承运人或者其受雇人、代理人的过错造成；"⟩
    "第 134 条第 2 款第（一）项：损失非因承运人或其受雇人、代理人过错造成。"
    "对照第 134 条第 2 款第（一）项，实体判断见 tiers。"
    [.art134p2Item1]

@[legal_model] def art134p2Item1Mapping : LegalModel.EnumerationMapping art134p2Item1Clause :=
  art134p2Item1Clause.mapSingleExplicit "损失不是由于承运人或者其受雇人、代理人的过错造成" [.art134p2Item1]

@[norm_projection] def art134p2Item1Projection : LegalModel.EnumerationProjection art134p2Item1Clause :=
  art134p2Item1Mapping.statement .exemption "承运人"
    (decode := art134p2Item1Mapping.decodeExact "不承担赔偿责任"
      "损失不是由于承运人或者其受雇人、代理人的过错造成")
    (prerequisites := ["损失不是由于承运人或者其受雇人、代理人的过错造成"])
    (territorialScope := some "超过赔偿责任限额的损害")

@[legal_model] def art134p2Item2Clause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 134, "2.2"⟩,
     "（二）损失完全是由第三人的过错造成。"⟩
    "第 134 条第 2 款第（二）项：损失完全由第三人过错造成。"
    "对照第 134 条第 2 款第（二）项，实体判断见 tiers。"
    [.art134p2Item2]

@[legal_model] def art134p2Item2Mapping : LegalModel.EnumerationMapping art134p2Item2Clause :=
  art134p2Item2Clause.mapSingleExplicit "损失完全是由第三人的过错造成" [.art134p2Item2]

@[norm_projection] def art134p2Item2Projection : LegalModel.EnumerationProjection art134p2Item2Clause :=
  art134p2Item2Mapping.statement .exemption "承运人"
    (decode := art134p2Item2Mapping.decodeExact "不承担赔偿责任"
      "损失完全是由第三人的过错造成")
    (prerequisites := ["损失完全是由第三人的过错造成"])
    (territorialScope := some "超过赔偿责任限额的损害")

@[legal_model] def art135Clause : LegalModel (List AviationLiabilityNormClause) :=
  ordinary.withExpected [.art135OrdinaryLimit]
    (conclusion := "第 135 条：行李货物损毁及旅客行李货物延误以事件或延误发生时公约限额为限。")
    (scopeNote := "对照第 135 条全文，实体判断见 ordinary。")

@[legal_model] def art135Mapping : LegalModel.EnumerationMapping art135Clause :=
  art135Clause.mapSingleExplicit
    "在航空运输中，行李、货物毁灭、遗失、损坏，或者旅客、行李和货物延误所造成的损失，承运人的赔偿责任，以造成损害的事件或者延误发生时我国参加的相关国际民用航空公约规定的赔偿责任限额为限"
    [.art135OrdinaryLimit]

@[norm_projection] def art135Projection : LegalModel.EnumerationProjection art135Clause :=
  art135Mapping.statement .procedure "承运人"
    (decode := art135Mapping.decodeExact
      "赔偿责任以我国参加的相关国际民用航空公约规定的赔偿责任限额为限"
      "在航空运输中，行李、货物毁灭、遗失、损坏，或者旅客、行李和货物延误所造成的损失，承运人的赔偿责任，以造成损害的事件或者延误发生时我国参加的相关国际民用航空公约规定的赔偿责任限额为限")
    (prerequisites := ["在航空运输中", "行李、货物毁灭、遗失、损坏，或者旅客、行李和货物延误所造成的损失"])
    (proceduralTiming := some "造成损害的事件或者延误发生时")
    (territorialScope := some "航空运输")

@[legal_model] def art137p1Clause : LegalModel (List AviationLiabilityNormClause) :=
  declaration.withExpected [.art137p1Declaration]
    (conclusion := "第 137 条第 1 款：特别声明利益并在必要时付附加费的，除证明高报外在声明额内担责。")
    (scopeNote := "对照第 137 条第 1 款全文，实体判断见 declaration。")

@[legal_model] def art137p1Mapping : LegalModel.EnumerationMapping art137p1Clause :=
  art137p1Clause.mapSingleExplicit
    "旅客或者托运人在交运托运行李或者货物时，特别声明在目的地点交付时的利益，并在必要时支付附加费的，除承运人证明旅客或者托运人声明的金额高于托运行李或者货物在目的地点交付时的实际利益外，承运人应当在声明金额范围内承担责任"
    [.art137p1Declaration]

@[norm_projection] def art137p1Projection : LegalModel.EnumerationProjection art137p1Clause :=
  art137p1Mapping.statement .duty "承运人"
    (decode := art137p1Mapping.decodeWrapped
      "旅客或者托运人在交运托运行李或者货物时，特别声明在目的地点交付时的利益，并在必要时支付附加费的，除承运人证明旅客或者托运人声明的金额高于托运行李或者货物在目的地点交付时的实际利益外，承运人应当")
    (prerequisites := ["旅客或者托运人在交运托运行李或者货物时，特别声明在目的地点交付时的利益，并在必要时支付附加费"])
    (exceptions := ["承运人证明旅客或者托运人声明的金额高于托运行李或者货物在目的地点交付时的实际利益"])
    (territorialScope := some "托运行李或者货物运输")
    (quantityConstraint := some "声明金额范围内")

@[legal_model] def art137p2BaseClause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 137, "2"⟩,
     "托运行李或者货物的一部分或者托运行李、货物中的任何物件毁灭、遗失、损坏或者延误的，用以确定承运人赔偿责任限额的重量，仅为该一包件或者数包件的总重量；"⟩
    "第 137 条第 2 款前句：部分损毁或延误的计重原则上仅限该涉损包件总重量。"
    "对照第 137 条第 2 款前句，实体判断见 includeWeight。"
    [.art137p2BaseWeight]

@[legal_model] def art137p2BaseMapping : LegalModel.EnumerationMapping art137p2BaseClause :=
  art137p2BaseClause.mapSingleExplicit
    "托运行李或者货物的一部分或者托运行李、货物中的任何物件毁灭、遗失、损坏或者延误的，用以确定承运人赔偿责任限额的重量，仅为该一包件或者数包件的总重量"
    [.art137p2BaseWeight]

@[norm_projection] def art137p2BaseProjection : LegalModel.EnumerationProjection art137p2BaseClause :=
  art137p2BaseMapping.statement .procedure "承运人"
    (decode := art137p2BaseMapping.decodeWrapped
      "托运行李或者货物的一部分或者托运行李、货物中的任何物件毁灭、遗失、损坏或者延误的，")
    (prerequisites := ["托运行李或者货物的一部分或者托运行李、货物中的任何物件毁灭、遗失、损坏或者延误"])
    (territorialScope := some "托运行李或者货物运输")

@[legal_model] def art137p2AffectedClause : LegalModel (List AviationLiabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 137, "2"⟩,
     "但是，因托运行李或者货物的一部分或者托运行李、货物中的任何物件的毁灭、遗失、损坏或者延误，影响同一份行李票或者同一份航空货运单所列其他包件的价值的，确定承运人的赔偿责任限额时，此种包件的总重量也应当考虑在内。"⟩
    "第 137 条第 2 款后句：影响同单其他包件价值的，该包件总重量也应考虑在内。"
    "对照第 137 条第 2 款后句，实体判断见 includeWeight。"
    [.art137p2AffectedWeight]

@[legal_model] def art137p2AffectedMapping : LegalModel.EnumerationMapping art137p2AffectedClause :=
  art137p2AffectedClause.mapSingleExplicit
    "但是，因托运行李或者货物的一部分或者托运行李、货物中的任何物件的毁灭、遗失、损坏或者延误，影响同一份行李票或者同一份航空货运单所列其他包件的价值的，确定承运人的赔偿责任限额时，此种包件的总重量也应当考虑在内"
    [.art137p2AffectedWeight]

@[norm_projection] def art137p2AffectedProjection : LegalModel.EnumerationProjection art137p2AffectedClause :=
  art137p2AffectedMapping.statement .procedure "承运人"
    (decode := art137p2AffectedMapping.decodeWrapped
      "但是，因托运行李或者货物的一部分或者托运行李、货物中的任何物件的毁灭、遗失、损坏或者延误，影响同一份行李票或者同一份航空货运单所列其他包件的价值的，")
    (prerequisites := ["因托运行李或者货物的一部分或者托运行李、货物中的任何物件的毁灭、遗失、损坏或者延误，影响同一份行李票或者同一份航空货运单所列其他包件的价值的"])
    (territorialScope := some "托运行李或者货物运输")

@[legal_model] def art138Clause : LegalModel (List AviationLiabilityNormClause) :=
  severance.withExpected [.art138Severance]
    (conclusion := "第 138 条：免除法定责任或降低法定限额的条款无效，不影响合同整体效力。")
    (scopeNote := "对照第 138 条全文，实体判断见 severance。")

@[legal_model] def art138Mapping : LegalModel.EnumerationMapping art138Clause :=
  art138Clause.mapSingleExplicit
    "任何旨在免除本法规定的承运人责任或者降低本法规定的赔偿责任限额的条款，均属无效；但是，此种条款的无效，不影响整个航空运输合同的效力"
    [.art138Severance]

@[norm_projection] def art138Projection : LegalModel.EnumerationProjection art138Clause :=
  art138Mapping.statement .effect
    "任何旨在免除本法规定的承运人责任或者降低本法规定的赔偿责任限额的条款"
    (decode := art138Mapping.decodeExact "该条款无效"
      "任何旨在免除本法规定的承运人责任或者降低本法规定的赔偿责任限额的条款，均属无效；但是，此种条款的无效，不影响整个航空运输合同的效力")
    (exceptions := ["此种条款的无效，不影响整个航空运输合同的效力"])
    (territorialScope := some "航空运输合同")

@[legal_model] def art140p1Clause : LegalModel (List AviationLiabilityNormClause) :=
  misconduct.withExpected [.art140p1Forfeiture]
    (conclusion := "第 140 条第 1 款：承运人或其受雇人、代理人故意或明知风险轻率致损的，丧失限额抗辩。")
    (scopeNote := "对照第 140 条第 1 款全文，实体判断见 misconduct 与 forfeiture。")

@[legal_model] def art140p1Mapping : LegalModel.EnumerationMapping art140p1Clause :=
  art140p1Clause.mapSingleExplicit
    "经证明，航空运输中的损失是由于承运人或者其受雇人、代理人的故意或者明知可能造成损失而轻率地作为或者不作为造成的，承运人无权援用本法有关旅客延误以及行李运输赔偿责任限制的规定"
    [.art140p1Forfeiture]

@[norm_projection] def art140p1Projection : LegalModel.EnumerationProjection art140p1Clause :=
  art140p1Mapping.statement .exemption "承运人"
    (decode := art140p1Mapping.decodeWrapped
      "经证明，航空运输中的损失是由于承运人或者其受雇人、代理人的故意或者明知可能造成损失而轻率地作为或者不作为造成的，承运人")
    (prerequisites := ["经证明，航空运输中的损失是由于承运人或者其受雇人、代理人的故意或者明知可能造成损失而轻率地作为或者不作为造成的"])
    (territorialScope := some "旅客延误以及行李运输")

@[legal_model] def art140p2Clause : LegalModel (List AviationLiabilityNormClause) :=
  forfeiture.withExpected [.art140p2StaffScope]
    (conclusion := "第 140 条第 2 款：证明受雇人、代理人有此行为的还须证明在受雇、代理范围内行事。")
    (scopeNote := "对照第 140 条第 2 款全文，实体判断见 forfeiture。")

@[legal_model] def art140p2Mapping : LegalModel.EnumerationMapping art140p2Clause :=
  art140p2Clause.mapSingleExplicit
    "证明承运人的受雇人、代理人有此种作为或者不作为的，还应当证明该受雇人、代理人是在受雇、代理范围内行事"
    [.art140p2StaffScope]

@[norm_projection] def art140p2Projection : LegalModel.EnumerationProjection art140p2Clause :=
  art140p2Mapping.statement .procedure "承运人"
    (decode := art140p2Mapping.decodeWrapped
      "证明承运人的受雇人、代理人有此种作为或者不作为的，")
    (prerequisites := ["证明承运人的受雇人、代理人有此种作为或者不作为的"])
    (territorialScope := some "航空运输中的损失")

@[legal_model] def art143Clause : LegalModel (List AviationLiabilityNormClause) :=
  expiry.withExpected [.art143Limitation]
    (conclusion := "第 143 条：航空运输诉讼时效二年，自到达、应到或运输终止之日起算。")
    (scopeNote := "对照第 143 条全文，实体判断见 expiry 与 timely。")

@[legal_model] def art143Mapping : LegalModel.EnumerationMapping art143Clause :=
  art143Clause.mapSingleExplicit
    "航空运输的诉讼时效期间为二年，自民用航空器到达目的地点、应当到达目的地点或者运输终止之日起计算"
    [.art143Limitation]

@[norm_projection] def art143Projection : LegalModel.EnumerationProjection art143Clause :=
  art143Mapping.statement .procedure "航空运输的诉讼当事人"
    (decode := art143Mapping.decodeWrapped "航空运输的")
    (proceduralTiming := some "自民用航空器到达目的地点、应当到达目的地点或者运输终止之日起计算")
    (quantityConstraint := some "二年")

end CnLaw.Semantics.Economic.CivilAviation.CarrierLiability
