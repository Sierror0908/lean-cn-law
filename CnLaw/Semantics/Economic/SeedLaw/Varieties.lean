import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国种子法》品种推广、授权、用种与赔偿
2021年修正，2022-03-01施行。第15、19、90、25、29、31、38、45、72条选段。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_3c122cd0aad3449ba5db0d64302f43c4.html

逐项检查法定条件。否定单一路径不推断行为违法。矛盾证据与待查事实均输入未定。
期间按已核定的日历周年，金额按分。新品种权许可和生产经营许可证分别判断。
-/

namespace CnLaw.Semantics.Economic.SeedLaw.Varieties
open CnLaw Organization

/-- 依次为主要农作物、国家确定的主要林木、省级另定的主要林木。 -/
@[legal_model, legal_non_action] inductive Major where
  | crop | tree | localTree
  deriving DecidableEq

@[legal_model] def kinds : LegalModel (List Major) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 15, "1"⟩,
        "主要农作物品种和主要林木品种在推广前应当通过国家级或者省级审定。由省、自治区、直辖市人民政府林业草原主管部门确定的主要林木品种实行省级审定。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_05_031", "2022-03-01", 90, "1.4"⟩,
        "主要林木由国务院林业草原主管部门确定并公布；省、自治区、直辖市人民政府林业草原主管部门可以在国务院林业草原主管部门确定的主要林木之外确定其他八种以下的主要林木。"⟩,
       .relatedProvision, "省级补充确定的范围在国家名单之外。"⟩]
     conclusion := "按确定主要林木的主体拆分林木类，省定种类另查省级审定。"
     scopeNote := "只核推广前的主要品种。" },
   [.crop, .tree, .localTree]⟩

@[legal_model] def kindTerms : LegalModel.EnumerationMapping kinds :=
  { entries := [("主要农作物品种", [.crop]), ("主要林木品种", [.tree, .localTree])] }

@[legal_model] def reviewed : LegalModel (Major → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := kinds.reading.source
     methods := [.literal]
     conclusion := "省定主要林木须过省审，其余两类任一级通过即可。"
     scopeNote := "不判断跨区推广资格。"
     externalFacts := ["类别、推广前国家级和省级审定通过情况。"] },
   fun k national provincial => match k with
   | .localTree => provincial
   | _ => national.or provincial⟩

theorem national_only (k : Major) :
    reviewed.expected k .established .negated = .established ↔ k ≠ .localTree := by
  cases k <;> decide

/-- 就省审农作物品种或林木良种，查跨省引种备案义务与应报内容是否齐全。 -/
@[legal_model] def introduction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 19, "1"⟩,
        "通过省级审定的农作物品种和林木良种由省、自治区、直辖市人民政府农业农村、林业草原主管部门公告，可以在本行政区域内适宜的生态区域推广；其他省、自治区、直辖市属于同一适宜生态区的地域引种农作物品种、林木良种的，引种者应当将引种的品种和区域报所在省、自治区、直辖市人民政府农业农村、林业草原主管部门备案。"⟩
     methods := [.literal]
     conclusion := "省审、异省引种与同一适宜生态区共同触发备案。品种与区域均须报送。"
     scopeNote := "第二项表示义务触发且内容欠缺。不推断异区许可或免试。"
     externalFacts := ["省审通过、异省引种、生态区相同、向所在省级主管部门分别报送品种和区域。"] },
   fun approved other same variety area =>
     let duty := approved.and (other.and same)
     (duty, duty.and (variety.and area).not)⟩

theorem incomplete_filing (a o s v r : FactStatus) :
    (introduction.expected a o s v r).2 = .established ↔
      (a = .established ∧ o = .established ∧ s = .established) ∧
      (v = .negated ∨ r = .negated) := by
  simp only [introduction, FactStatus.and_eq_established_iff]
  cases v <;> cases r <;> simp [FactStatus.and, FactStatus.not]

/-- 经外部依法换算的期间。记录整周年数与是否另有余日，避免按365日折年。
销售、推广均确认不存在时以零期间表示，取最早相关行为，未知用 none。 -/
@[legal_model] structure Age where
  years : Nat
  extra : Bool

@[legal_model] def withinYears (limit : Nat) (age : Option Age) : FactStatus :=
  match age with
  | none => .undetermined
  | some a => .ofBool (decide (a.years + a.extra.toNat ≤ limit))

/-- 从名录公布到申请，以公布日起的法定期间为准。 -/
@[legal_model] def domestic : LegalModel (Option Age → FactStatus → Option Age → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 90, "1.6"⟩,
        "（六）新颖性是指申请植物新品种权的品种在申请日前，经申请权人自行或者同意销售、推广其种子，在中国境内未超过一年；在境外，木本或者藤本植物未超过六年，其他植物未超过四年。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_05_031", "2022-03-01", 90, "2"⟩,
        "本法施行后新列入国家植物品种保护名录的植物的属或者种，从名录公布之日起一年内提出植物新品种权申请的，在境内销售、推广该品种种子未超过四年的，具备新颖性。"⟩,
        .relatedProvision, "仅放宽境内期间。"⟩]
     conclusion := "境内通常一年。施行后新列入且公布起一年内申请时放宽至四年。"
     scopeNote := "只核境内期间，未排除视为丧失。"
     externalFacts := ["申请权人自行或同意的境内销售推广至申请日的期间、新列入资格、公布至申请期间。"] },
   fun age newEntry filed =>
     (withinYears 1 age).or ((newEntry.and (withinYears 1 filed)).and (withinYears 4 age))⟩

@[legal_model] def overseas : LegalModel (Option Age → FactStatus → FactStatus) :=
  ⟨{ source := domestic.reading.source
     methods := [.literal]
     conclusion := "境外四年以内不必区分类别，超过四年但未超过六年须为木本或藤本。"
     scopeNote := "仅核境外期间。"
     externalFacts := ["申请权人自行或同意的境外销售推广至申请日的期间、是否木本或藤本。"] },
   fun age woodyOrVine => (withinYears 4 age).or (woodyOrVine.and (withinYears 6 age))⟩

theorem annual_boundary (n : Nat) :
    withinYears (n+1) (some ⟨n, true⟩) = .established ∧
    withinYears (n+1) (some ⟨n+1, false⟩) = .established ∧
    withinYears (n+1) (some ⟨n+1, true⟩) = .negated ∧
    withinYears n none = .undetermined := by
  simp [withinYears, Bool.toNat, FactStatus.ofBool, Nat.not_succ_le_self]

theorem domestic_extension (newEntry : FactStatus) (filed : Option Age) :
    domestic.expected (some ⟨1,false⟩) newEntry filed = .established ∧
    domestic.expected (some ⟨1,true⟩) newEntry filed = newEntry.and (withinYears 1 filed) ∧
    domestic.expected (some ⟨4,false⟩) newEntry filed = newEntry.and (withinYears 1 filed) ∧
    domestic.expected (some ⟨4,true⟩) newEntry filed = .negated ∧
    domestic.expected none newEntry filed = .undetermined := by
  unfold domestic
  dsimp
  cases newEntry <;> cases withinYears 1 filed <;> decide

theorem foreign_limits (kind : FactStatus) :
    overseas.expected (some ⟨4,false⟩) kind = .established ∧
    overseas.expected (some ⟨4,true⟩) kind = kind ∧
    overseas.expected (some ⟨6,false⟩) kind = kind ∧
    overseas.expected (some ⟨6,true⟩) kind = .negated ∧
    overseas.expected none kind = .undetermined := by
  cases kind <;> decide

example : domestic.expected (some ⟨3,true⟩) .established (some ⟨1,false⟩) = .established ∧
    domestic.expected (some ⟨3,true⟩) .established (some ⟨1,true⟩) = .negated := by decide


/-- 农作物审定或登记后持续未申请的整周年数。非此类品种或确认无该期间用零。 -/
@[legal_model] def deemedLoss : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 90, "3"⟩,
        "除销售、推广行为丧失新颖性外，下列情形视为已丧失新颖性："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_031", "2022-03-01", 90, "3"⟩,
        "品种经省、自治区、直辖市人民政府农业农村、林业草原主管部门依据播种面积确认已经形成事实扩散的；"⟩,
        .relatedProvision, "须经指定机关确认。"⟩,
       ⟨⟨⟨.registered "cn_05_031", "2022-03-01", 90, "3"⟩,
        "农作物品种已审定或者登记两年以上未申请植物新品种权的。"⟩,
        .relatedProvision, "两年以上含两年。"⟩]
     conclusion := "任一视为丧失情形独立生效。"
     scopeNote := "期间从审定或登记起算，不从首次销售起算。"
     externalFacts := ["事实扩散确认、符合本目限定的整周年数。"] },
   fun spread years => spread.or (match years with
     | none => .undetermined
     | some y => .ofBool (decide (2 ≤ y)))⟩

theorem deemed_boundary (s : FactStatus) :
    deemedLoss.expected s (some 1) = s ∧
    deemedLoss.expected s (some 2) = .established ∧
    deemedLoss.expected s (some 3) = .established ∧
    deemedLoss.expected s none = s.or .undetermined := by cases s <;> decide

/-- 同一品种的申请记录。销售与推广分别查证后按地域取最长相关期间。 -/
@[legal_model] structure Application where
  listed : FactStatus
  bred : FactStatus
  wildImproved : FactStatus
  distinct : FactStatus
  uniform : FactStatus
  stable : FactStatus
  named : FactStatus
  home : Option Age
  newlyListed : FactStatus
  filingAge : Option Age
  abroad : Option Age
  woodyOrVine : FactStatus
  spread : FactStatus
  unfiled : Option Nat

@[legal_model] def prerequisites : LegalModel (Application → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 25, "1"⟩,
        "对国家植物品种保护名录内经过人工选育或者发现的野生植物加以改良，具备新颖性、特异性、一致性、稳定性和适当命名的植物品种，由国务院农业农村、林业草原主管部门授予植物新品种权，保护植物新品种权所有人的合法权益。"⟩
     methods := [.systematic]
     supporting := [⟨domestic.reading.source, .relatedProvision, "境内外分别审查。"⟩,
       ⟨deemedLoss.reading.source, .relatedProvision, "另查视为丧失。"⟩]
     conclusion := "两种来源择一。新颖性合并境内外期间并排除视为丧失，与其他条件累积。"
     scopeNote := "仅查本句积极条件，不裁判第26条竞合及禁止授权事项。"
     externalFacts := ["名录、来源、特异性、一致性、稳定性、命名及第90条各项事实。"] },
   fun a => FactStatus.all [a.listed, a.bred.or a.wildImproved, a.distinct, a.uniform,
     a.stable, a.named, domestic.expected a.home a.newlyListed a.filingAge,
     overseas.expected a.abroad a.woodyOrVine, (deemedLoss.expected a.spread a.unfiled).not]⟩

theorem grant_conditions (a : Application) :
    prerequisites.expected a = .established ↔
      a.listed = .established ∧ (a.bred = .established ∨ a.wildImproved = .established) ∧
      a.distinct = .established ∧ a.uniform = .established ∧ a.stable = .established ∧
      a.named = .established ∧ domestic.expected a.home a.newlyListed a.filingAge = .established ∧
      overseas.expected a.abroad a.woodyOrVine = .established ∧
      deemedLoss.expected a.spread a.unfiled = .negated := by
  have h (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [prerequisites, FactStatus.all, FactStatus.and_eq_established_iff, h, hn]

theorem spread_blocks (a : Application) :
    prerequisites.expected {a with spread := .established} = .negated := by
  have h (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  simp [prerequisites, FactStatus.all, deemedLoss, FactStatus.or, FactStatus.not, FactStatus.and_established, h]

/-- 针对同一次使用。分别核实育种、其他科研和农民对繁殖材料自繁自用。 -/
@[legal_model] def freeUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 29, "1"⟩,
        "在下列情况下使用授权品种的，可以不经植物新品种权所有人许可，不向其支付使用费，但不得侵犯植物新品种权所有人依照本法、有关法律、行政法规享有的其他权利："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_031", "2022-03-01", 29, "1.1"⟩,
        "（一）利用授权品种进行育种及其他科研活动；"⟩, .relatedProvision, "育种或其他科研。"⟩,
       ⟨⟨⟨.registered "cn_05_031", "2022-03-01", 29, "1.2"⟩,
        "（二）农民自繁自用授权品种的繁殖材料。"⟩, .relatedProvision, "农民身份和两项行为缺一不可。"⟩]
     conclusion := "命中任一路径可免许可及使用费。"
     scopeNote := "其他权利仍受保护。未核实使用授权品种时不作适用结论。"
     externalFacts := ["授权品种使用事实、育种及科研性质、农民身份、该繁殖材料自繁与自用。"] },
   fun covered breed research farmer propagate own =>
     match covered with
     | .established => (breed.or research).or (farmer.and (propagate.and own))
     | _ => .undetermined⟩

theorem free_use_iff (b r f p u : FactStatus) :
    freeUse.expected .established b r f p u = .established ↔
      (b = .established ∨ r = .established) ∨
      (f = .established ∧ p = .established ∧ u = .established) := by
  have h (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [freeUse, h, FactStatus.and_eq_established_iff]

example : freeUse.expected .negated .established .negated .negated .negated .negated =
    .undetermined := by decide

/-- 分别输出进出口核发、专类省级核发、其余属地核发三条的范围条件。
按所申请业务分别查，重合时不自行设定优先权。 -/
@[legal_model] def issuing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 31, "3"⟩,
        "前两款规定以外的其他种子的生产经营许可证，由生产经营者所在地县级以上地方人民政府农业农村、林业草原主管部门核发。"⟩
     methods := [.systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_031", "2022-03-01", 31, "1"⟩,
        "从事种子进出口业务的种子生产经营许可证，由国务院农业农村、林业草原主管部门核发。"⟩,
        .relatedProvision, "受托接收材料不改变核发层级。"⟩,
       ⟨⟨⟨.registered "cn_05_031", "2022-03-01", 31, "2"⟩,
        "从事主要农作物杂交种子及其亲本种子、林木良种繁殖材料生产经营的，以及符合国务院农业农村主管部门规定条件的实行选育生产经营相结合的农作物种子企业的种子生产经营许可证，由省、自治区、直辖市人民政府农业农村、林业草原主管部门核发。"⟩,
        .relatedProvision, "三类省级事由。"⟩]
     conclusion := "进出口与省级事项均排除后才进入所在地县级以上地方主管部门路径。"
     scopeNote := "只判核发条款范围，是否需办证另查。"
     externalFacts := ["进出口、主要农作物杂交或亲本种子、林木良种繁殖材料、符合规定的一体化农作物种子企业。"] },
   fun trade hybrid forest integrated =>
     let province := hybrid.or (forest.or integrated)
     (trade, province, (trade.or province).not)⟩

theorem residual_iff (t h f i : FactStatus) :
    (issuing.expected t h f i).2.2 = .established ↔
      t = .negated ∧ h = .negated ∧ f = .negated ∧ i = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [issuing, hn, FactStatus.or_eq_negated_iff]

example (f i : FactStatus) :
    issuing.expected .established .established f i = (.established, .established, .negated) := by rfl

@[legal_model] def productionOnly : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 31, "4"⟩,
        "只从事非主要农作物种子和非主要林木种子生产的，不需要办理种子生产经营许可证。"⟩
     methods := [.literal]
     conclusion := "只生产且所有种子都在两类非主要种子范围内。"
     scopeNote := "限有实际种子业务者，只检查本款免证条件。"
     externalFacts := ["业务是否仅生产、所涉种子是否全部属于上述范围。"] },
   fun onlyProduction allNonMajor => onlyProduction.and allNonMajor⟩

/-- 同一项业务的分支机构、包装种子、持证者书面委托三条路径。 -/
@[legal_model] def localRecord :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 38, "1"⟩,
        "种子生产经营者在种子生产经营许可证载明的有效区域设立分支机构的，专门经营不再分装的包装种子的，或者受具有种子生产经营许可证的种子生产经营者以书面委托生产、代销其种子的，不需要办理种子生产经营许可证，但应当向当地农业农村、林业草原主管部门备案。"⟩
     methods := [.literal]
     conclusion := "任一情形成立即可免办且应备案，另查有义务而未报。"
     scopeNote := "限种子生产经营者。只查本句，不由其他免证条款推出备案。"
     externalFacts := ["分支机构、证载区域、专营不再分装的包装种子、委托人持证、书面委托、受托生产或代销其种子、当地备案。"] },
   fun branch inside packaged licensed written produce sell filed =>
     let duty := (branch.and inside).or (packaged.or (licensed.and (written.and (produce.or sell))))
     (duty, duty.and filed.not)⟩

theorem written_mandate (b a k l w p s f : FactStatus) :
    (localRecord.expected b a k l w p s f).2 = .established ↔
      ((b = .established ∧ a = .established) ∨ k = .established ∨
        (l = .established ∧ w = .established ∧ (p = .established ∨ s = .established))) ∧
      f = .negated := by
  have h (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [localRecord, h, hn, FactStatus.and_eq_established_iff]

theorem production_exemption_iff (onlyProduction allNonMajor : FactStatus) :
    (productionOnly.expected onlyProduction allNonMajor = .established ↔
      onlyProduction = .established ∧ allNonMajor = .established) ∧
    (productionOnly.expected onlyProduction allNonMajor = .negated ↔
      onlyProduction = .negated ∨ allNonMajor = .negated) := by
  cases onlyProduction <;> cases allNonMajor <;> decide

example : localRecord.expected .negated .undetermined .established .negated
    .undetermined .negated .negated .undetermined = (.established, .undetermined) := by decide

/-- 已核实为种子使用者的同一笔损害。两个原因分别要求与损害有因果关系。 -/
@[legal_model] def userClaim :
    LegalModel (FactStatus → FactStatus → Option Nat → Option Nat → Option Nat →
      FactStatus × Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 45, "1"⟩,
        "种子使用者因种子质量问题或者因种子的标签和使用说明标注的内容不真实，遭受损失的，种子使用者可以向出售种子的经营者要求赔偿，也可以向种子生产者或者其他经营者要求赔偿。赔偿额包括购种价款、可得利益损失和其他损失。"⟩
     methods := [.literal]
     conclusion := "任一原因致损可向所列主体请求，三项已核金额相加。"
     scopeNote := "仅算列明项目合计，不判内部追偿或重复受偿。"
     externalFacts := ["质量问题致损、标注不实致损、互不重计的购种价款、可得利益损失、其他损失（分）。"] },
   fun quality inaccurate price profit other =>
     let claim := quality.or inaccurate
     (claim, match claim, price, profit, other with
       | .established, some p, some q, some r => some (p + q + r)
       | _, _, _, _ => none)⟩

theorem subtotal_missing (a b : FactStatus) (p q r : Option Nat) :
    (userClaim.expected a b p q r).2 = none ↔
      (a ≠ .established ∧ b ≠ .established) ∨ p = none ∨ q = none ∨ r = none := by
  have h : (a ≠ .established ∧ b ≠ .established) ↔ a.or b ≠ .established := by
    cases a <;> cases b <;> decide
  simp only [userClaim, h]
  cases a.or b
  · cases p <;> cases q <;> cases r <;> simp
  · simp
  · simp

theorem annotation_loss (a : FactStatus) (p q r : Nat) :
    userClaim.expected a .established (some p) (some q) (some r) =
      (.established, some (p + q + r)) := by cases a <;> rfl

/-- 同一已核实的品种权侵权案件。三项均问是否难以确定，能确定为零时填否。 -/
@[legal_model] structure Difficulty where
  loss : FactStatus
  gain : FactStatus
  fee : FactStatus

/-- 各方法的条件分列。最后一项只问许可费是否可供参照及前序条件是否满足。 -/
@[legal_model] structure Methods where
  actual : FactStatus
  profits : FactStatus
  royalty : FactStatus
  deriving DecidableEq

/-- strict 为真时顺次穷尽，为假时按“或者”任一即足。 -/
@[legal_model] def methods : LegalModel (Bool → Difficulty → Methods) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 72, "3"⟩,
        "侵犯植物新品种权的赔偿数额按照权利人因被侵权所受到的实际损失确定；实际损失难以确定的，可以按照侵权人因侵权所获得的利益确定。权利人的损失或者侵权人获得的利益难以确定的，可以参照该植物新品种权许可使用费的倍数合理确定。"⟩
     methods := [.literal, .systematic]
     conclusion := "损失优先，难定才可查获利。参照许可费并列比较任一难定和两者均难定。"
     scopeNote := "普通赔偿方法的候选条件，不以任一难定直接认定惩罚性赔偿基数。"
     externalFacts := ["三项难定事实。"]
     assumptions := ["读法参数只改变许可费参照门槛。"] },
   fun strict d =>
     let prior := if strict then d.loss.and d.gain else d.loss.or d.gain
     ⟨d.loss.not, d.loss.and d.gain.not, prior.and d.fee.not⟩⟩

theorem fee_divergence (l g : FactStatus)
    (h : (l = .established ∧ g = .negated) ∨ (l = .negated ∧ g = .established)) :
    (methods.expected false ⟨l,g,.negated⟩).royalty = .established ∧
    (methods.expected true ⟨l,g,.negated⟩).royalty = .negated := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

example (strict : Bool) (fee : FactStatus) :
    (methods.expected strict ⟨.established,.negated,fee⟩).profits = .established ∧
    (methods.expected strict ⟨.undetermined,.negated,fee⟩).profits = .undetermined ∧
    (methods.expected strict ⟨.negated,.negated,fee⟩).profits = .negated := by
  exact ⟨rfl,rfl,rfl⟩

/-- 依次为法定赔偿入口、所提金额是否同时满足入口和上限。 -/
@[legal_model] def statutory : LegalModel (Difficulty → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 72, "4"⟩,
        "权利人的损失、侵权人获得的利益和植物新品种权许可使用费均难以确定的，人民法院可以根据植物新品种权的类型、侵权行为的性质和情节等因素，确定给予五百万元以下的赔偿。"⟩
     methods := [.literal]
     conclusion := "三项均难定才可酌定，以下含五百万元。"
     scopeNote := "只验上限，不判断零额是否适当或开支与上限的关系。"
     externalFacts := ["三项难定事实及拟议法定赔偿额（分）。"] },
   fun d amount =>
     let eligible := d.loss.and (d.gain.and d.fee)
     (eligible, eligible.and (match amount with
       | none => .undetermined
       | some n => .ofBool (decide (n ≤ 500000000))))⟩

theorem statutory_iff (d : Difficulty) (n : Nat) :
    (statutory.expected d (some n)).2 = .established ↔
      (d.loss = .established ∧ d.gain = .established ∧ d.fee = .established) ∧
      n < 500000001 := by
  simp only [statutory, FactStatus.and_eq_established_iff]
  rw [Nat.lt_succ_iff]
  by_cases h : n ≤ 500000000 <;> simp [h, FactStatus.ofBool]

theorem statutory_boundary (d : Difficulty) :
    (statutory.expected d (some 499999999)).2 = (statutory.expected d none).1 ∧
    (statutory.expected d (some 500000000)).2 = (statutory.expected d none).1 ∧
    (statutory.expected d (some 500000001)).2 = .negated ∧
    (statutory.expected d none).2 ≠ .established := by
  rcases d with ⟨l,g,f⟩
  cases l <;> cases g <;> cases f <;> decide

/-- 检查已依法选定基数的倍数区间。基数不含维权合理开支，输出亦未加该开支。
基数来源未核、与三项均难定矛盾，均不输出金额。 -/
@[legal_model] def punitive :
    LegalModel (Difficulty → FactStatus → FactStatus → Option Nat → Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2022-03-01", 72, "3"⟩,
        "故意侵犯植物新品种权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。"⟩
     methods := [.systematic]
     supporting := [⟨methods.reading.source, .relatedProvision, "上述方法的范围。"⟩,
       ⟨statutory.reading.source, .relatedProvision, "三项均难定另查法定赔偿。"⟩,
       ⟨⟨⟨.registered "cn_05_031", "2022-03-01", 72, "5"⟩,
        "赔偿数额应当包括权利人为制止侵权行为所支付的合理开支。"⟩,
        .relatedProvision, "最终赔偿另计开支。"⟩,
       ⟨⟨⟨.registered "ip_punitive_interp", "2026-04-07", 8, "3"⟩,
          "法定赔偿数额不能作为惩罚性赔偿的计算基数。"⟩, .companionNorm, "排除法定赔偿。"⟩,
       ⟨⟨⟨.registered "ip_punitive_interp", "2026-04-07", 12, "1"⟩,
          "人民法院适用惩罚性赔偿确定的赔偿数额总额，最高为计算基数的五倍。权利人为制止侵权行为所支付的合理开支在该总额之外另行计算。"⟩,
        .companionNorm, "限法释〔2026〕7号适用案件。"⟩]
     conclusion := "故意且严重、排除三项均难定、有核定基数时给出一至五倍闭区间。"
     scopeNote := "只给数学区间，零基数不产生正额。不判断是否应判或倍数取值。"
     externalFacts := ["解释适用与程序条件另核，故意、情节严重、按第3款及解释第8条核定的基数（分）。"] },
   fun d intent serious base =>
     match (statutory.expected d none).1, intent, serious, base with
     | .negated, .established, .established, some b => some (b, 5 * b)
     | _, _, _, _ => none⟩

theorem no_band (d : Difficulty) (i s : FactStatus) (b : Option Nat) :
    punitive.expected d i s b = none ↔
      (statutory.expected d none).1 ≠ .negated ∨ i ≠ .established ∨ s ≠ .established ∨ b = none := by
  simp only [punitive]
  cases (statutory.expected d none).1 <;> cases i <;> cases s <;> cases b <;> simp

theorem exclusive_routes (d : Difficulty) (i s : FactStatus) (b : Option Nat)
    (h : (statutory.expected d none).1 = .established) :
    punitive.expected d i s b = none ∧
    ∀ strict, methods.expected strict d = ⟨.negated,.negated,.negated⟩ := by
  refine ⟨(no_band ..).mpr (.inl (by rw [h]; decide)), ?_⟩
  simp only [statutory, FactStatus.and_eq_established_iff] at h
  intro strict
  cases strict <;> simp [methods, h, FactStatus.and, FactStatus.or, FactStatus.not]

theorem band_edges (d : Difficulty) (b : Nat) (h : (statutory.expected d none).1 = .negated) :
    punitive.expected d .established .established (some b) = some (b, b * 5) ∧
    ∀ n : Nat, (∃ pair, punitive.expected d .established .established (some b) = some pair ∧
      pair.1 ≤ n ∧ n ≤ pair.2) ↔ b ≤ n ∧ n < 5 * b + 1 := by
  simp [punitive, h, Nat.mul_comm, Nat.lt_succ_iff]

-- 固定主引和辅引的位置，尤其防止把第90条的续段并入第1款或沿用旧法赔偿条号。
example :
    let positions := fun r : Interpretation.Reading LawSource.SourceText =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [kinds.reading, introduction.reading, domestic.reading, deemedLoss.reading,
      prerequisites.reading, freeUse.reading, issuing.reading, productionOnly.reading,
      localRecord.reading, userClaim.reading, methods.reading, statutory.reading,
      punitive.reading].map positions =
    [[(15,"1"),(90,"1.4")], [(19,"1")], [(90,"1.6"),(90,"2")],
     [(90,"3"),(90,"3"),(90,"3")], [(25,"1"),(90,"1.6"),(90,"3")],
     [(29,"1"),(29,"1.1"),(29,"1.2")], [(31,"3"),(31,"1"),(31,"2")], [(31,"4")],
     [(38,"1")], [(45,"1")], [(72,"3")], [(72,"4")],
     [(72,"3"),(72,"3"),(72,"4"),(72,"5"),(8,"3"),(12,"1")]] := by rfl

end CnLaw.Semantics.Economic.SeedLaw.Varieties
