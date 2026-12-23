import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 15, "1"⟩,
        "主要农作物品种和主要林木品种在推广前应当通过国家级或者省级审定。由省、自治区、直辖市人民政府林业草原主管部门确定的主要林木品种实行省级审定。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_05_031", "2021-12-24", 90, "1.4"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 19, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 90, "1.6"⟩,
        "（六）新颖性是指申请植物新品种权的品种在申请日前，经申请权人自行或者同意销售、推广其种子，在中国境内未超过一年；在境外，木本或者藤本植物未超过六年，其他植物未超过四年。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_05_031", "2021-12-24", 90, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 90, "3"⟩,
        "除销售、推广行为丧失新颖性外，下列情形视为已丧失新颖性："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_031", "2021-12-24", 90, "3"⟩,
        "品种经省、自治区、直辖市人民政府农业农村、林业草原主管部门依据播种面积确认已经形成事实扩散的；"⟩,
        .relatedProvision, "须经指定机关确认。"⟩,
       ⟨⟨⟨.registered "cn_05_031", "2021-12-24", 90, "3"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 25, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 29, "1"⟩,
        "在下列情况下使用授权品种的，可以不经植物新品种权所有人许可，不向其支付使用费，但不得侵犯植物新品种权所有人依照本法、有关法律、行政法规享有的其他权利："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_031", "2021-12-24", 29, "1.1"⟩,
        "（一）利用授权品种进行育种及其他科研活动；"⟩, .relatedProvision, "育种或其他科研。"⟩,
       ⟨⟨⟨.registered "cn_05_031", "2021-12-24", 29, "1.2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 31, "3"⟩,
        "前两款规定以外的其他种子的生产经营许可证，由生产经营者所在地县级以上地方人民政府农业农村、林业草原主管部门核发。"⟩
     methods := [.systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_031", "2021-12-24", 31, "1"⟩,
        "从事种子进出口业务的种子生产经营许可证，由国务院农业农村、林业草原主管部门核发。"⟩,
        .relatedProvision, "受托接收材料不改变核发层级。"⟩,
       ⟨⟨⟨.registered "cn_05_031", "2021-12-24", 31, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 31, "4"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 38, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 45, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 72, "3"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 72, "4"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_05_031", "2021-12-24", 72, "3"⟩,
        "故意侵犯植物新品种权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。"⟩
     methods := [.systematic]
     supporting := [⟨methods.reading.source, .relatedProvision, "上述方法的范围。"⟩,
       ⟨statutory.reading.source, .relatedProvision, "三项均难定另查法定赔偿。"⟩,
       ⟨⟨⟨.registered "cn_05_031", "2021-12-24", 72, "5"⟩,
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

/-! ## NormVerify 逐条核验投影（第 15、19、25、29、31、38、45、72、90 条） -/

/-- 第15条主要农作物和主要林木品种审定制度七项规范。 -/
@[legal_model, legal_non_action] inductive Art15VarietyReviewRule where
  | stateReviewSystem
  | reviewBeforePromotion
  | provincialForestReview
  | dusRequirements
  | ministryReviewRules
  | reviewPrinciples
  | stakeholderConsultation
  deriving DecidableEq, Repr

@[legal_model] def art15p1SysScope : LegalModel (List Art15VarietyReviewRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 15 "1" "国家对主要农作物和主要林木实行品种审定制度。").literalModel
    "国家对主要农作物和主要林木实行品种审定制度。" "对应第15条第1款第1句。" [.stateReviewSystem]
@[legal_model] def art15p1SysMapping : LegalModel.EnumerationMapping art15p1SysScope :=
  art15p1SysScope.mapSingleExplicit "国家对主要农作物和主要林木实行品种审定制度" [.stateReviewSystem]
@[norm_projection] def art15p1SysProjection : LegalModel.EnumerationProjection art15p1SysScope :=
  art15p1SysMapping.statement .procedure "国家" (decode := art15p1SysMapping.decodeWrapped "国家")

@[legal_model] def art15p1PromScope : LegalModel (List Art15VarietyReviewRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 15 "1" "主要农作物品种和主要林木品种在推广前应当通过国家级或者省级审定。").literalModel
    "主要农作物和主要林木品种推广前应当通过国家级或省级审定。" "对应第15条第1款第2句。" [.reviewBeforePromotion]
@[legal_model] def art15p1PromMapping : LegalModel.EnumerationMapping art15p1PromScope :=
  art15p1PromScope.mapSingleExplicit "主要农作物品种和主要林木品种在推广前应当通过国家级或者省级审定" [.reviewBeforePromotion]
@[norm_projection] def art15p1PromProjection : LegalModel.EnumerationProjection art15p1PromScope :=
  art15p1PromMapping.statement .duty "主要农作物品种和主要林木品种的推广者"
    (decode := art15p1PromMapping.decodeWrapped "主要农作物品种和主要林木品种")
    (prerequisites := ["主要农作物品种和主要林木品种在推广前"])
    (proceduralTiming := some "推广前")

@[legal_model] def art15p1ProvScope : LegalModel (List Art15VarietyReviewRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 15 "1" "由省、自治区、直辖市人民政府林业草原主管部门确定的主要林木品种实行省级审定。").literalModel
    "省级林草主管部门确定的主要林木品种实行省级审定。" "对应第15条第1款第3句。" [.provincialForestReview]
@[legal_model] def art15p1ProvMapping : LegalModel.EnumerationMapping art15p1ProvScope :=
  art15p1ProvScope.mapSingleExplicit "由省、自治区、直辖市人民政府林业草原主管部门确定的主要林木品种实行省级审定" [.provincialForestReview]
@[norm_projection] def art15p1ProvProjection : LegalModel.EnumerationProjection art15p1ProvScope :=
  art15p1ProvMapping.statement .procedure "省、自治区、直辖市人民政府林业草原主管部门确定的主要林木品种"
    (decode := art15p1ProvMapping.decodeWrapped "由省、自治区、直辖市人民政府林业草原主管部门确定的主要林木品种")

@[legal_model] def art15p2Scope : LegalModel (List Art15VarietyReviewRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 15 "2" "申请审定的品种应当符合特异性、一致性、稳定性要求。").literalModel
    "申请审定的品种应当符合特异性、一致性、稳定性要求。" "对应第15条第2款。" [.dusRequirements]
@[legal_model] def art15p2Mapping : LegalModel.EnumerationMapping art15p2Scope :=
  art15p2Scope.mapSingleExplicit "申请审定的品种应当符合特异性、一致性、稳定性要求" [.dusRequirements]
@[norm_projection] def art15p2Projection : LegalModel.EnumerationProjection art15p2Scope :=
  art15p2Mapping.statement .duty "申请审定的品种"
    (decode := art15p2Mapping.decodeWrapped "申请审定的品种")

@[legal_model] def art15p3RuleScope : LegalModel (List Art15VarietyReviewRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 15 "3" "主要农作物品种和主要林木品种的审定办法由国务院农业农村、林业草原主管部门规定。").literalModel
    "审定办法由国务院农业农村、林业草原主管部门规定。" "对应第15条第3款第1句。" [.ministryReviewRules]
@[legal_model] def art15p3RuleMapping : LegalModel.EnumerationMapping art15p3RuleScope :=
  art15p3RuleScope.mapSingleExplicit "主要农作物品种和主要林木品种的审定办法由国务院农业农村、林业草原主管部门规定" [.ministryReviewRules]
@[norm_projection] def art15p3RuleProjection : LegalModel.EnumerationProjection art15p3RuleScope :=
  art15p3RuleMapping.statement .authority "国务院农业农村、林业草原主管部门"
    (decode := art15p3RuleMapping.decodeExact
      "规定主要农作物品种和主要林木品种的审定办法"
      "主要农作物品种和主要林木品种的审定办法由国务院农业农村、林业草原主管部门规定")

@[legal_model] def art15p3PrinScope : LegalModel (List Art15VarietyReviewRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 15 "3" "审定办法应当体现公正、公开、科学、效率的原则，有利于产量、品质、抗性等的提高与协调，有利于适应市场和生活消费需要的品种的推广。").literalModel
    "审定办法应当体现公正公开科学效率原则并有利于品种推广。" "对应第15条第3款第2句。" [.reviewPrinciples]
@[legal_model] def art15p3PrinMapping : LegalModel.EnumerationMapping art15p3PrinScope :=
  art15p3PrinScope.mapSingleExplicit "审定办法应当体现公正、公开、科学、效率的原则，有利于产量、品质、抗性等的提高与协调，有利于适应市场和生活消费需要的品种的推广"
  [.reviewPrinciples]
@[norm_projection] def art15p3PrinProjection : LegalModel.EnumerationProjection art15p3PrinScope :=
  art15p3PrinMapping.statement .duty "审定办法"
    (decode := art15p3PrinMapping.decodeWrapped "审定办法")

@[legal_model] def art15p3ConsultScope : LegalModel (List Art15VarietyReviewRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 15 "3" "在制定、修改审定办法时，应当充分听取育种者、种子使用者、生产经营者和相关行业代表意见。").literalModel
    "制定修改审定办法应当充分听取育种者等相关代表意见。" "对应第15条第3款第3句。" [.stakeholderConsultation]
@[legal_model] def art15p3ConsultMapping : LegalModel.EnumerationMapping art15p3ConsultScope :=
  art15p3ConsultScope.mapSingleExplicit "在制定、修改审定办法时，应当充分听取育种者、种子使用者、生产经营者和相关行业代表意见" [.stakeholderConsultation]
@[norm_projection] def art15p3ConsultProjection : LegalModel.EnumerationProjection art15p3ConsultScope :=
  art15p3ConsultMapping.statement .duty "制定、修改审定办法的部门"
    (decode := art15p3ConsultMapping.decodeWrapped "在制定、修改审定办法时，")
    (prerequisites := ["在制定、修改审定办法时"])
    (proceduralTiming := some "制定、修改审定办法时")

/-- 第19条国家级与省级审定推广及跨省引种备案、试验。 -/
@[legal_model, legal_non_action] inductive Art19IntroductionRule where
  | nationalPromotion
  | provincialPromotion
  | crossProvinceFiling
  | nonNativeForestTrial
  deriving DecidableEq, Repr

@[legal_model] def art19p1NatScope : LegalModel (List Art19IntroductionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 19 "1" "通过国家级审定的农作物品种和林木良种由国务院农业农村、林业草原主管部门公告，可以在全国适宜的生态区域推广。").literalModel
    "国家级审定品种经公告可在全国适宜生态区域推广。" "对应第19条第1款第1句。" [.nationalPromotion]
@[legal_model] def art19p1NatMapping : LegalModel.EnumerationMapping art19p1NatScope :=
  art19p1NatScope.mapSingleExplicit "通过国家级审定的农作物品种和林木良种由国务院农业农村、林业草原主管部门公告，可以在全国适宜的生态区域推广" [.nationalPromotion]
@[norm_projection] def art19p1NatProjection : LegalModel.EnumerationProjection art19p1NatScope :=
  art19p1NatMapping.statement .permission "通过国家级审定的农作物品种和林木良种"
    (decode := art19p1NatMapping.decodeWrapped "通过国家级审定的农作物品种和林木良种由国务院农业农村、林业草原主管部门公告，")
    (prerequisites := ["通过国家级审定并由国务院农业农村、林业草原主管部门公告"])
    (territorialScope := some "全国适宜的生态区域")

@[legal_model] def art19p1ProvScope : LegalModel (List Art19IntroductionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 19 "1" "通过省级审定的农作物品种和林木良种由省、自治区、直辖市人民政府农业农村、林业草原主管部门公告，可以在本行政区域内适宜的生态区域推广；").literalModel
    "省级审定品种经公告可在本行政区域内适宜生态区域推广。" "对应第19条第1款第2句前段。" [.provincialPromotion]
@[legal_model] def art19p1ProvMapping : LegalModel.EnumerationMapping art19p1ProvScope :=
  art19p1ProvScope.mapSingleExplicit "通过省级审定的农作物品种和林木良种由省、自治区、直辖市人民政府农业农村、林业草原主管部门公告，可以在本行政区域内适宜的生态区域推广"
  [.provincialPromotion]
@[norm_projection] def art19p1ProvProjection : LegalModel.EnumerationProjection art19p1ProvScope :=
  art19p1ProvMapping.statement .permission "通过省级审定的农作物品种和林木良种"
    (decode := art19p1ProvMapping.decodeWrapped "通过省级审定的农作物品种和林木良种由省、自治区、直辖市人民政府农业农村、林业草原主管部门公告，")
    (prerequisites := ["通过省级审定并由省、自治区、直辖市人民政府农业农村、林业草原主管部门公告"])
    (territorialScope := some "本行政区域内适宜的生态区域")

@[legal_model] def art19p1FileScope : LegalModel (List Art19IntroductionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 19 "1" "其他省、自治区、直辖市属于同一适宜生态区的地域引种农作物品种、林木良种的，引种者应当将引种的品种和区域报所在省、自治区、直辖市人民政府农业农村、林业草原主管部门备案。").literalModel
    "跨省同一适宜生态区引种者应当将引种品种和区域报省级主管部门备案。" "对应第19条第1款第2句后段。" [.crossProvinceFiling]
@[legal_model] def art19p1FileMapping : LegalModel.EnumerationMapping art19p1FileScope :=
  art19p1FileScope.mapSingleExplicit "其他省、自治区、直辖市属于同一适宜生态区的地域引种农作物品种、林木良种的，引种者应当将引种的品种和区域报所在省、自治区、直辖市人民政府农业农村、林业草原主管部门备案"
  [.crossProvinceFiling]
@[norm_projection] def art19p1FileProjection : LegalModel.EnumerationProjection art19p1FileScope :=
  art19p1FileMapping.statement .duty "引种者"
    (decode := art19p1FileMapping.decodeWrapped "其他省、自治区、直辖市属于同一适宜生态区的地域引种农作物品种、林木良种的，引种者")
    (prerequisites := ["其他省、自治区、直辖市属于同一适宜生态区的地域引种农作物品种、林木良种"])

@[legal_model] def art19p2Scope : LegalModel (List Art19IntroductionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 19 "2" "引种本地区没有自然分布的林木品种，应当按照国家引种标准通过试验。").literalModel
    "引种本地区没有自然分布的林木品种应当按照国家引种标准通过试验。" "对应第19条第2款。" [.nonNativeForestTrial]
@[legal_model] def art19p2Mapping : LegalModel.EnumerationMapping art19p2Scope :=
  art19p2Scope.mapSingleExplicit "引种本地区没有自然分布的林木品种，应当按照国家引种标准通过试验" [.nonNativeForestTrial]
@[norm_projection] def art19p2Projection : LegalModel.EnumerationProjection art19p2Scope :=
  art19p2Mapping.statement .duty "引种者"
    (decode := art19p2Mapping.decodeWrapped "引种本地区没有自然分布的林木品种，")
    (prerequisites := ["引种本地区没有自然分布的林木品种"])

/-- 第25条植物新品种保护制度（上游 N 遗漏第1款中间条件分句，5项记录全覆盖）。 -/
@[legal_model, legal_non_action] inductive Art25PvpProtectionRule where
  | stateProtectionSystem
  | grantPvpAuthority
  | pvpProcedureByLaw
  | encourageInnovation
  | breederEconomicBenefit
  deriving DecidableEq, Repr

@[legal_model] def art25p1SysScope : LegalModel (List Art25PvpProtectionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 25 "1" "国家实行植物新品种保护制度。").literalModel
    "国家实行植物新品种保护制度。" "对应第25条第1款第1句。" [.stateProtectionSystem]
@[legal_model] def art25p1SysMapping : LegalModel.EnumerationMapping art25p1SysScope :=
  art25p1SysScope.mapSingleExplicit "国家实行植物新品种保护制度" [.stateProtectionSystem]
@[norm_projection] def art25p1SysProjection : LegalModel.EnumerationProjection art25p1SysScope :=
  art25p1SysMapping.statement .purpose "国家"
    (decode := art25p1SysMapping.decodeExact "实行植物新品种保护制度，授予植物新品种权并保护合法权益" "国家实行植物新品种保护制度")
    (prerequisites := ["植物品种经过人工选育或发现的野生植物加以改良", "具备新颖性、特异性、一致性、稳定性和适当命名", "属于国家植物品种保护名录内"])
    (territorialScope := some "植物新品种保护")

@[legal_model] def art25p1GrantScope : LegalModel (List Art25PvpProtectionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 25 "1" "由国务院农业农村、林业草原主管部门授予植物新品种权，保护植物新品种权所有人的合法权益。").literalModel
    "由国务院农业农村、林业草原主管部门授予植物新品种权并保护合法权益。" "对应第25条第1款第2句后段。" [.grantPvpAuthority]
@[legal_model] def art25p1GrantMapping : LegalModel.EnumerationMapping art25p1GrantScope :=
  art25p1GrantScope.mapSingleExplicit "由国务院农业农村、林业草原主管部门授予植物新品种权，保护植物新品种权所有人的合法权益" [.grantPvpAuthority]
@[norm_projection] def art25p1GrantProjection : LegalModel.EnumerationProjection art25p1GrantScope :=
  art25p1GrantMapping.statement .authority "国务院农业农村、林业草原主管部门"
    (decode := art25p1GrantMapping.decodeExact "授予植物新品种权" "由国务院农业农村、林业草原主管部门授予植物新品种权，保护植物新品种权所有人的合法权益")
    (prerequisites := ["植物品种经过人工选育或发现的野生植物加以改良", "具备新颖性、特异性、一致性、稳定性和适当命名", "属于国家植物品种保护名录内"])
    (territorialScope := some "植物新品种权授予")

/-- 第25条第1款第2句植物新品种授权实质条件分句完整法源映射。 -/
@[legal_model, legal_non_action] inductive Art25GrantQualification where
  | eligibleVarietyCondition
  deriving DecidableEq, Repr

@[legal_model] def art25p1QualScope : LegalModel (List Art25GrantQualification) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 25 "1"
    "对国家植物品种保护名录内经过人工选育或者发现的野生植物加以改良，具备新颖性、特异性、一致性、稳定性和适当命名的植物品种，由国务院农业农村、林业草原主管部门授予植物新品种权，保护植物新品种权所有人的合法权益。").literalModel
    "列明可授予植物新品种权植物品种的保护名录、选育改良及五项法定实质条件。"
    "对应第25条第1款第2句条件分句。"
    [.eligibleVarietyCondition]

@[legal_model] def art25p1QualMapping : LegalModel.EnumerationMapping art25p1QualScope :=
  art25p1QualScope.mapSingle "对国家植物品种保护名录内经过人工选育或者发现的野生植物加以改良，具备新颖性、特异性、一致性、稳定性和适当命名的植物品种"

@[legal_model] def art25p1ProcScope : LegalModel (List Art25PvpProtectionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 25 "1" "植物新品种权的内容和归属、授予条件、申请和受理、审查与批准，以及期限、终止和无效等依照本法、有关法律和行政法规规定执行。").literalModel
    "植物新品种权各项实体与程序事项依照本法及有关法律行政法规执行。" "对应第25条第1款第3句。" [.pvpProcedureByLaw]
@[legal_model] def art25p1ProcMapping : LegalModel.EnumerationMapping art25p1ProcScope :=
  art25p1ProcScope.mapSingleExplicit "植物新品种权的内容和归属、授予条件、申请和受理、审查与批准，以及期限、终止和无效等依照本法、有关法律和行政法规规定执行"
  [.pvpProcedureByLaw]
@[norm_projection] def art25p1ProcProjection : LegalModel.EnumerationProjection art25p1ProcScope :=
  art25p1ProcMapping.statement .procedure "植物新品种权申请人"
    (territorialScope := some "植物新品种权程序")

@[legal_model] def art25p2EncScope : LegalModel (List Art25PvpProtectionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 25 "2" "国家鼓励和支持种业科技创新、植物新品种培育及成果转化。").literalModel
    "国家鼓励和支持种业科技创新、植物新品种培育及成果转化。" "对应第25条第2款前句。" [.encourageInnovation]
@[legal_model] def art25p2EncMapping : LegalModel.EnumerationMapping art25p2EncScope :=
  art25p2EncScope.mapSingleExplicit "国家鼓励和支持种业科技创新、植物新品种培育及成果转化" [.encourageInnovation]
@[norm_projection] def art25p2EncProjection : LegalModel.EnumerationProjection art25p2EncScope :=
  art25p2EncMapping.statement .purpose "国家"
    (decode := art25p2EncMapping.decodeWrapped "国家")
    (territorialScope := some "种业科技创新")

@[legal_model] def art25p2RightScope : LegalModel (List Art25PvpProtectionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 25 "2" "取得植物新品种权的品种得到推广应用的，育种者依法获得相应的经济利益。").literalModel
    "取得植物新品种权的品种推广应用时育种者依法获得相应经济利益。" "对应第25条第2款后句。" [.breederEconomicBenefit]
@[legal_model] def art25p2RightMapping : LegalModel.EnumerationMapping art25p2RightScope :=
  art25p2RightScope.mapSingleExplicit "取得植物新品种权的品种得到推广应用的，育种者依法获得相应的经济利益" [.breederEconomicBenefit]
@[norm_projection] def art25p2RightProjection : LegalModel.EnumerationProjection art25p2RightScope :=
  art25p2RightMapping.statement .right "育种者"
    (decode := art25p2RightMapping.decodeWrapped "取得植物新品种权的品种得到推广应用的，育种者")
    (prerequisites := ["取得植物新品种权的品种得到推广应用"])
    (territorialScope := some "植物新品种权")

/-- 第29条授权品种合理使用豁免三项记录。 -/
@[legal_model, legal_non_action] inductive Art29ExemptionRule where
  | exemptionLead
  | breedingAndResearch
  | farmerSelfPropagation
  deriving DecidableEq, Repr

@[legal_model] def art29LeadScope : LegalModel (List Art29ExemptionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 29 "1" "在下列情况下使用授权品种的，可以不经植物新品种权所有人许可，不向其支付使用费，但不得侵犯植物新品种权所有人依照本法、有关法律、行政法规享有的其他权利：").literalModel
    "授权品种法定豁免使用情形统领条款。" "对应第29条第1款统领句。" [.exemptionLead]
@[legal_model] def art29LeadMapping : LegalModel.EnumerationMapping art29LeadScope :=
  art29LeadScope.mapSingleExplicit "在下列情况下使用授权品种的，可以不经植物新品种权所有人许可，不向其支付使用费，但不得侵犯植物新品种权所有人依照本法、有关法律、行政法规享有的其他权利"
  [.exemptionLead]
@[norm_projection] def art29LeadProjection : LegalModel.EnumerationProjection art29LeadScope :=
  art29LeadMapping.statement .exemption "任何单位或者个人"
    (decode := art29LeadMapping.decodeExact
      "可以不经植物新品种权所有人许可，不向其支付使用费"
      "在下列情况下使用授权品种的，可以不经植物新品种权所有人许可，不向其支付使用费，但不得侵犯植物新品种权所有人依照本法、有关法律、行政法规享有的其他权利")
    (prerequisites := ["利用授权品种进行育种及其他科研活动", "农民自繁自用授权品种的繁殖材料"])
    (exceptions := ["不得侵犯植物新品种权所有人依照本法、有关法律、行政法规享有的其他权利"])
    (territorialScope := some "植物新品种权例外")

@[legal_model] def art29Item1Scope : LegalModel (List Art29ExemptionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 29 "1.1" "（一）利用授权品种进行育种及其他科研活动；").literalModel
    "利用授权品种进行育种及其他科研活动免经许可和付费。" "对应第29条第1项。" [.breedingAndResearch]
@[legal_model] def art29Item1Mapping : LegalModel.EnumerationMapping art29Item1Scope :=
  art29Item1Scope.mapSingleExplicit "利用授权品种进行育种及其他科研活动" [.breedingAndResearch]
@[norm_projection] def art29Item1Projection : LegalModel.EnumerationProjection art29Item1Scope :=
  art29Item1Mapping.statement .exemption "任何单位或者个人"
    (decode := art29Item1Mapping.decodeExact "可以不经植物新品种权所有人许可，不向其支付使用费" "利用授权品种进行育种及其他科研活动")
    (prerequisites := ["利用授权品种进行育种及其他科研活动"])
    (territorialScope := some "植物新品种权例外")

@[legal_model] def art29Item2Scope : LegalModel (List Art29ExemptionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 29 "1.2" "（二）农民自繁自用授权品种的繁殖材料。").literalModel
    "农民自繁自用授权品种繁殖材料免经许可和付费。" "对应第29条第2项。" [.farmerSelfPropagation]
@[legal_model] def art29Item2Mapping : LegalModel.EnumerationMapping art29Item2Scope :=
  art29Item2Scope.mapSingleExplicit "农民自繁自用授权品种的繁殖材料" [.farmerSelfPropagation]
@[norm_projection] def art29Item2Projection : LegalModel.EnumerationProjection art29Item2Scope :=
  art29Item2Mapping.statement .exemption "农民"
    (decode := art29Item2Mapping.decodeExact "可以不经植物新品种权所有人许可，不向其支付使用费" "农民自繁自用授权品种的繁殖材料")
    (prerequisites := ["自繁自用授权品种的繁殖材料"])
    (territorialScope := some "植物新品种权例外")

/-- 第31条种子生产经营许可证分级核发与免证情形。 -/
@[legal_model, legal_non_action] inductive Art31LicenseIssuingRule where
  | ministryImportExportLicense
  | ministryDelegateIntake
  | provincialSpecialLicense
  | localGeneralLicense
  | nonMajorProductionExemption
  deriving DecidableEq, Repr

@[legal_model] def art31p1IssueScope : LegalModel (List Art31LicenseIssuingRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 31 "1" "从事种子进出口业务的种子生产经营许可证，由国务院农业农村、林业草原主管部门核发。").literalModel
    "种子进出口业务许可证由国务院农业农村、林业草原主管部门核发。" "对应第31条第1款前句。" [.ministryImportExportLicense]
@[legal_model] def art31p1IssueMapping : LegalModel.EnumerationMapping art31p1IssueScope :=
  art31p1IssueScope.mapSingleExplicit "从事种子进出口业务的种子生产经营许可证，由国务院农业农村、林业草原主管部门核发" [.ministryImportExportLicense]
@[norm_projection] def art31p1IssueProjection : LegalModel.EnumerationProjection art31p1IssueScope :=
  art31p1IssueMapping.statement .authority "国务院农业农村、林业草原主管部门"
    (decode := art31p1IssueMapping.decodeExact "核发从事种子进出口业务的种子生产经营许可证" "从事种子进出口业务的种子生产经营许可证，由国务院农业农村、林业草原主管部门核发")
    (prerequisites := ["从事种子进出口业务"])
    (territorialScope := some "种子生产经营许可证核发")

@[legal_model] def art31p1DelScope : LegalModel (List Art31LicenseIssuingRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 31 "1" "国务院农业农村、林业草原主管部门可以委托省、自治区、直辖市人民政府农业农村、林业草原主管部门接收申请材料。").literalModel
    "国务院主管部门可委托省级主管部门接收申请材料。" "对应第31条第1款后句。" [.ministryDelegateIntake]
@[legal_model] def art31p1DelMapping : LegalModel.EnumerationMapping art31p1DelScope :=
  art31p1DelScope.mapSingleExplicit "国务院农业农村、林业草原主管部门可以委托省、自治区、直辖市人民政府农业农村、林业草原主管部门接收申请材料" [.ministryDelegateIntake]
@[norm_projection] def art31p1DelProjection : LegalModel.EnumerationProjection art31p1DelScope :=
  art31p1DelMapping.statement .authority "国务院农业农村、林业草原主管部门"
    (decode := art31p1DelMapping.decodeWrapped "国务院农业农村、林业草原主管部门")
    (territorialScope := some "种子生产经营许可证申请")

@[legal_model] def art31p2Scope : LegalModel (List Art31LicenseIssuingRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 31 "2" "从事主要农作物杂交种子及其亲本种子、林木良种繁殖材料生产经营的，以及符合国务院农业农村主管部门规定条件的实行选育生产经营相结合的农作物种子企业的种子生产经营许可证，由省、自治区、直辖市人民政府农业农村、林业草原主管部门核发。").literalModel
    "主要农作物杂交及亲本种子、林木良种繁殖材料及育繁推一体化企业许可证由省级主管部门核发。" "对应第31条第2款。" [.provincialSpecialLicense]
@[legal_model] def art31p2Mapping : LegalModel.EnumerationMapping art31p2Scope :=
  art31p2Scope.mapSingleExplicit "从事主要农作物杂交种子及其亲本种子、林木良种繁殖材料生产经营的，以及符合国务院农业农村主管部门规定条件的实行选育生产经营相结合的农作物种子企业的种子生产经营许可证，由省、自治区、直辖市人民政府农业农村、林业草原主管部门核发"
  [.provincialSpecialLicense]
@[norm_projection] def art31p2Projection : LegalModel.EnumerationProjection art31p2Scope :=
  art31p2Mapping.statement .authority "省、自治区、直辖市人民政府农业农村、林业草原主管部门"
    (decode := art31p2Mapping.decodeExact "核发种子生产经营许可证" "从事主要农作物杂交种子及其亲本种子、林木良种繁殖材料生产经营的，以及符合国务院农业农村主管部门规定条件的实行选育生产经营相结合的农作物种子企业的种子生产经营许可证，由省、自治区、直辖市人民政府农业农村、林业草原主管部门核发")
    (prerequisites := ["从事主要农作物杂交种子及其亲本种子、林木良种繁殖材料生产经营", "符合国务院农业农村主管部门规定条件的实行选育生产经营相结合的农作物种子企业"])
    (territorialScope := some "种子生产经营许可证核发")

@[legal_model] def art31p3Scope : LegalModel (List Art31LicenseIssuingRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 31 "3" "前两款规定以外的其他种子的生产经营许可证，由生产经营者所在地县级以上地方人民政府农业农村、林业草原主管部门核发。").literalModel
    "其余种子生产经营许可证由所在地县级以上地方主管部门核发。" "对应第31条第3款。" [.localGeneralLicense]
@[legal_model] def art31p3Mapping : LegalModel.EnumerationMapping art31p3Scope :=
  art31p3Scope.mapSingleExplicit "前两款规定以外的其他种子的生产经营许可证，由生产经营者所在地县级以上地方人民政府农业农村、林业草原主管部门核发" [.localGeneralLicense]
@[norm_projection] def art31p3Projection : LegalModel.EnumerationProjection art31p3Scope :=
  art31p3Mapping.statement .authority "县级以上地方人民政府农业农村、林业草原主管部门"
    (decode := art31p3Mapping.decodeExact "核发种子生产经营许可证" "前两款规定以外的其他种子的生产经营许可证，由生产经营者所在地县级以上地方人民政府农业农村、林业草原主管部门核发")
    (prerequisites := ["前两款规定以外的其他种子的生产经营"])
    (territorialScope := some "种子生产经营许可证核发")

@[legal_model] def art31p4Scope : LegalModel (List Art31LicenseIssuingRule) :=
  productionOnly.withExpected [.nonMajorProductionExemption]
@[legal_model] def art31p4Mapping : LegalModel.EnumerationMapping art31p4Scope :=
  art31p4Scope.mapSingleExplicit "只从事非主要农作物种子和非主要林木种子生产的，不需要办理种子生产经营许可证" [.nonMajorProductionExemption]
@[norm_projection] def art31p4Projection : LegalModel.EnumerationProjection art31p4Scope :=
  art31p4Mapping.statement .exemption "只从事非主要农作物种子和非主要林木种子生产的单位和个人"
    (decode := art31p4Mapping.decodeWrapped "只从事非主要农作物种子和非主要林木种子生产的，")
    (prerequisites := ["只从事非主要农作物种子和非主要林木种子生产"])
    (territorialScope := some "种子生产经营许可证")

/-- 第38条许可证有效区域确定、三类免证备案与育繁推一体化全国有效区域。 -/
@[legal_model, legal_non_action] inductive Art38EffectiveAreaRule where
  | determineEffectiveArea
  | exemptFromLicense
  | fileWithLocalAuthority
  | nationwideIntegratedArea
  deriving DecidableEq, Repr

@[legal_model] def art38p1DetScope : LegalModel (List Art38EffectiveAreaRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 38 "1" "种子生产经营许可证的有效区域由发证机关在其管辖范围内确定。").literalModel
    "许可证有效区域由发证机关在其管辖范围内确定。" "对应第38条第1款第1句。" [.determineEffectiveArea]
@[legal_model] def art38p1DetMapping : LegalModel.EnumerationMapping art38p1DetScope :=
  art38p1DetScope.mapSingleExplicit "种子生产经营许可证的有效区域由发证机关在其管辖范围内确定" [.determineEffectiveArea]
@[norm_projection] def art38p1DetProjection : LegalModel.EnumerationProjection art38p1DetScope :=
  art38p1DetMapping.statement .authority "发证机关"
    (decode := art38p1DetMapping.decodeExact "确定种子生产经营许可证的有效区域" "种子生产经营许可证的有效区域由发证机关在其管辖范围内确定")
    (territorialScope := some "在其管辖范围内")

@[legal_model] def art38p1ExScope : LegalModel (List Art38EffectiveAreaRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 38 "1" "种子生产经营者在种子生产经营许可证载明的有效区域设立分支机构的，专门经营不再分装的包装种子的，或者受具有种子生产经营许可证的种子生产经营者以书面委托生产、代销其种子的，不需要办理种子生产经营许可证").literalModel
    "设立分支机构、专营不再分装包装种子或受持证者书面委托生产代销不需要办理许可证。" "对应第38条第1款第2句前段。" [.exemptFromLicense]
@[legal_model] def art38p1ExMapping : LegalModel.EnumerationMapping art38p1ExScope :=
  art38p1ExScope.mapSingleExplicit "种子生产经营者在种子生产经营许可证载明的有效区域设立分支机构的，专门经营不再分装的包装种子的，或者受具有种子生产经营许可证的种子生产经营者以书面委托生产、代销其种子的，不需要办理种子生产经营许可证"
  [.exemptFromLicense]
@[norm_projection] def art38p1ExProjection : LegalModel.EnumerationProjection art38p1ExScope :=
  art38p1ExMapping.statement .exemption "种子生产经营者"
    (decode := art38p1ExMapping.decodeWrapped "种子生产经营者在种子生产经营许可证载明的有效区域设立分支机构的，专门经营不再分装的包装种子的，或者受具有种子生产经营许可证的种子生产经营者以书面委托生产、代销其种子的，")
    (prerequisites := ["在许可证载明的有效区域设立分支机构", "专门经营不再分装的包装种子", "受具有种子生产经营许可证的种子生产经营者书面委托生产、代销其种子"])

@[legal_model] def art38p1FileScope : LegalModel (List Art38EffectiveAreaRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 38 "1" "但应当向当地农业农村、林业草原主管部门备案。").literalModel
    "上述免证情形应当向当地农业农村、林业草原主管部门备案。" "对应第38条第1款第2句后段。" [.fileWithLocalAuthority]
@[legal_model] def art38p1FileMapping : LegalModel.EnumerationMapping art38p1FileScope :=
  art38p1FileScope.mapSingleExplicit "但应当向当地农业农村、林业草原主管部门备案" [.fileWithLocalAuthority]
@[norm_projection] def art38p1FileProjection : LegalModel.EnumerationProjection art38p1FileScope :=
  art38p1FileMapping.statement .duty "种子生产经营者"
    (decode := art38p1FileMapping.decodeWrapped "但应当")
    (prerequisites := ["在许可证载明的有效区域设立分支机构", "专门经营不再分装的包装种子", "受具有种子生产经营许可证的种子生产经营者书面委托生产、代销其种子"])

@[legal_model] def art38p2Scope : LegalModel (List Art38EffectiveAreaRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 38 "2" "实行选育生产经营相结合，符合国务院农业农村、林业草原主管部门规定条件的种子企业的生产经营许可证的有效区域为全国。").literalModel
    "符合条件的育繁推一体化种子企业许可证有效区域为全国。" "对应第38条第2款。" [.nationwideIntegratedArea]
@[legal_model] def art38p2Mapping : LegalModel.EnumerationMapping art38p2Scope :=
  art38p2Scope.mapSingleExplicit "实行选育生产经营相结合，符合国务院农业农村、林业草原主管部门规定条件的种子企业的生产经营许可证的有效区域为全国" [.nationwideIntegratedArea]
@[norm_projection] def art38p2Projection : LegalModel.EnumerationProjection art38p2Scope :=
  art38p2Mapping.statement .effect "实行选育生产经营相结合并符合国务院农业农村、林业草原主管部门规定条件的种子企业"
    (decode := art38p2Mapping.decodeWrapped "实行选育生产经营相结合，符合国务院农业农村、林业草原主管部门规定条件的种子企业的")
    (prerequisites := ["实行选育生产经营相结合", "符合国务院农业农村、林业草原主管部门规定条件"])
    (territorialScope := some "全国")

/-- 第45条赔偿额三项法定构成范围（对应 userClaim 所引第二句完整词项映射）。 -/
@[legal_model, legal_non_action] inductive Art45DamagesItem where
  | seedPurchasePrice
  | expectedProfitLoss
  | otherLosses
  deriving DecidableEq, Repr

@[legal_model] def art45DamagesScope : LegalModel (List Art45DamagesItem) :=
  userClaim.withExpected [.seedPurchasePrice, .expectedProfitLoss, .otherLosses]

@[legal_model] def art45DamagesMapping : LegalModel.EnumerationMapping art45DamagesScope :=
  art45DamagesScope.mapAtoms
    [("赔偿额包括购种价款", .seedPurchasePrice),
     ("可得利益损失", .expectedProfitLoss),
     ("和其他损失", .otherLosses)]

/-- 第45条种子使用者索赔权与经营者生产者相互追偿权（上游 N 遗漏赔偿额句，3项记录全覆盖）。 -/
@[legal_model, legal_non_action] inductive Art45CompensationRule where
  | userClaimRight
  | sellerRecourseRight
  | producerRecourseRight
  deriving DecidableEq, Repr

@[legal_model] def art45ClaimScope : LegalModel (List Art45CompensationRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 45 "1" "种子使用者因种子质量问题或者因种子的标签和使用说明标注的内容不真实，遭受损失的，种子使用者可以向出售种子的经营者要求赔偿，也可以向种子生产者或者其他经营者要求赔偿。").literalModel
    "种子使用者因质量问题或标签说明不实受损可向销售者、生产者或其他经营者索赔。" "对应第45条第1句。" [.userClaimRight]
@[legal_model] def art45ClaimMapping : LegalModel.EnumerationMapping art45ClaimScope :=
  art45ClaimScope.mapSingleExplicit "种子使用者因种子质量问题或者因种子的标签和使用说明标注的内容不真实，遭受损失的，种子使用者可以向出售种子的经营者要求赔偿，也可以向种子生产者或者其他经营者要求赔偿"
  [.userClaimRight]
@[norm_projection] def art45ClaimProjection : LegalModel.EnumerationProjection art45ClaimScope :=
  art45ClaimMapping.statement .right "种子使用者"
    (decode := art45ClaimMapping.decodeWrapped "种子使用者因种子质量问题或者因种子的标签和使用说明标注的内容不真实，遭受损失的，种子使用者可以")
    (prerequisites := ["因种子质量问题或者因种子的标签和使用说明标注的内容不真实，遭受损失"])
    (quantityConstraint := some "赔偿额包括购种价款、可得利益损失和其他损失")

@[legal_model] def art45SellerScope : LegalModel (List Art45CompensationRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 45 "1" "属于种子生产者或者其他经营者责任的，出售种子的经营者赔偿后，有权向种子生产者或者其他经营者追偿").literalModel
    "属生产者或其他经营者责任时销售者赔偿后有权追偿。" "对应第45条第3句前段。" [.sellerRecourseRight]
@[legal_model] def art45SellerMapping : LegalModel.EnumerationMapping art45SellerScope :=
  art45SellerScope.mapSingleExplicit "属于种子生产者或者其他经营者责任的，出售种子的经营者赔偿后，有权向种子生产者或者其他经营者追偿" [.sellerRecourseRight]
@[norm_projection] def art45SellerProjection : LegalModel.EnumerationProjection art45SellerScope :=
  art45SellerMapping.statement .right "出售种子的经营者"
    (decode := art45SellerMapping.decodeWrapped "属于种子生产者或者其他经营者责任的，出售种子的经营者赔偿后，有权")
    (prerequisites := ["属于种子生产者或者其他经营者责任", "出售种子的经营者已赔偿"])

@[legal_model] def art45ProdScope : LegalModel (List Art45CompensationRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 45 "1" "属于出售种子的经营者责任的，种子生产者或者其他经营者赔偿后，有权向出售种子的经营者追偿。").literalModel
    "属销售者责任时生产者或其他经营者赔偿后有权追偿。" "对应第45条第3句后段。" [.producerRecourseRight]
@[legal_model] def art45ProdMapping : LegalModel.EnumerationMapping art45ProdScope :=
  art45ProdScope.mapSingleExplicit "属于出售种子的经营者责任的，种子生产者或者其他经营者赔偿后，有权向出售种子的经营者追偿" [.producerRecourseRight]
@[norm_projection] def art45ProdProjection : LegalModel.EnumerationProjection art45ProdScope :=
  art45ProdMapping.statement .right "种子生产者或者其他经营者"
    (decode := art45ProdMapping.decodeWrapped "属于出售种子的经营者责任的，种子生产者或者其他经营者赔偿后，有权")
    (prerequisites := ["属于出售种子的经营者责任", "种子生产者或者其他经营者已赔偿"])

/-- 第72条植物新品种权侵权救济、赔偿方法、法定赔偿与行政处罚七款规范。 -/
@[legal_model, legal_non_action] inductive Art72PvpEnforcementRule where
  | disputeResolutionChannels
  | administrativeMediation
  | damagesAndPunitiveMethods
  | statutoryDamagesCap
  | reasonableExpensesIncluded
  | publicInterestAdminPenalty
  | counterfeitingAdminPenalty
  deriving DecidableEq, Repr

@[legal_model] def art72p1Scope : LegalModel (List Art72PvpEnforcementRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 72 "1" "违反本法第二十八条规定，有侵犯植物新品种权行为的，由当事人协商解决，不愿协商或者协商不成的，植物新品种权所有人或者利害关系人可以请求县级以上人民政府农业农村、林业草原主管部门进行处理，也可以直接向人民法院提起诉讼。").literalModel
    "侵犯植物新品种权可协商、请求主管部门处理或直接向法院起诉。" "对应第72条第1款。" [.disputeResolutionChannels]
@[legal_model] def art72p1Mapping : LegalModel.EnumerationMapping art72p1Scope :=
  art72p1Scope.mapSingleExplicit "违反本法第二十八条规定，有侵犯植物新品种权行为的，由当事人协商解决，不愿协商或者协商不成的，植物新品种权所有人或者利害关系人可以请求县级以上人民政府农业农村、林业草原主管部门进行处理，也可以直接向人民法院提起诉讼"
  [.disputeResolutionChannels]
@[norm_projection] def art72p1Projection : LegalModel.EnumerationProjection art72p1Scope :=
  art72p1Mapping.statement .procedure "当事人"
    (decode := art72p1Mapping.decodeWrapped "违反本法第二十八条规定，")
    (prerequisites := ["有侵犯植物新品种权行为"])

@[legal_model] def art72p2Scope : LegalModel (List Art72PvpEnforcementRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 72 "2" "县级以上人民政府农业农村、林业草原主管部门，根据当事人自愿的原则，对侵犯植物新品种权所造成的损害赔偿可以进行调解。调解达成协议的，当事人应当履行；当事人不履行协议或者调解未达成协议的，植物新品种权所有人或者利害关系人可以依法向人民法院提起诉讼。").literalModel
    "主管部门可根据自愿原则调解侵权损害赔偿，不履行或未成可起诉。" "对应第72条第2款。" [.administrativeMediation]
@[legal_model] def art72p2Mapping : LegalModel.EnumerationMapping art72p2Scope :=
  art72p2Scope.mapSingleExplicit "县级以上人民政府农业农村、林业草原主管部门，根据当事人自愿的原则，对侵犯植物新品种权所造成的损害赔偿可以进行调解。调解达成协议的，当事人应当履行；当事人不履行协议或者调解未达成协议的，植物新品种权所有人或者利害关系人可以依法向人民法院提起诉讼"
  [.administrativeMediation]
@[norm_projection] def art72p2Projection : LegalModel.EnumerationProjection art72p2Scope :=
  art72p2Mapping.statement .procedure "县级以上人民政府农业农村、林业草原主管部门"
    (decode := art72p2Mapping.decodeWrapped "县级以上人民政府农业农村、林业草原主管部门，")
    (prerequisites := ["根据当事人自愿的原则"])

@[legal_model] def art72p3Scope : LegalModel (List Art72PvpEnforcementRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 72 "3" "侵犯植物新品种权的赔偿数额按照权利人因被侵权所受到的实际损失确定；实际损失难以确定的，可以按照侵权人因侵权所获得的利益确定。权利人的损失或者侵权人获得的利益难以确定的，可以参照该植物新品种权许可使用费的倍数合理确定。故意侵犯植物新品种权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。").literalModel
    "侵权赔偿依次按实际损失、侵权获利、许可使用费倍数确定，故意且情节严重一至五倍惩罚性赔偿。" "对应第72条第3款。" [.damagesAndPunitiveMethods]
@[legal_model] def art72p3Mapping : LegalModel.EnumerationMapping art72p3Scope :=
  art72p3Scope.mapSingleExplicit "侵犯植物新品种权的赔偿数额按照权利人因被侵权所受到的实际损失确定；实际损失难以确定的，可以按照侵权人因侵权所获得的利益确定。权利人的损失或者侵权人获得的利益难以确定的，可以参照该植物新品种权许可使用费的倍数合理确定。故意侵犯植物新品种权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额"
  [.damagesAndPunitiveMethods]
@[norm_projection] def art72p3Projection : LegalModel.EnumerationProjection art72p3Scope :=
  art72p3Mapping.statement .penalty "侵权人"
    (prerequisites := ["侵犯植物新品种权"])
    (quantityConstraint := some "故意侵犯植物新品种权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额")

@[legal_model] def art72p4Scope : LegalModel (List Art72PvpEnforcementRule) :=
  statutory.withExpected [.statutoryDamagesCap]
@[legal_model] def art72p4Mapping : LegalModel.EnumerationMapping art72p4Scope :=
  art72p4Scope.mapSingleExplicit "权利人的损失、侵权人获得的利益和植物新品种权许可使用费均难以确定的，人民法院可以根据植物新品种权的类型、侵权行为的性质和情节等因素，确定给予五百万元以下的赔偿"
  [.statutoryDamagesCap]
@[norm_projection] def art72p4Projection : LegalModel.EnumerationProjection art72p4Scope :=
  art72p4Mapping.statement .penalty "人民法院"
    (prerequisites := ["权利人的损失、侵权人获得的利益和植物新品种权许可使用费均难以确定"])
    (quantityConstraint := some "五百万元以下的赔偿")

@[legal_model] def art72p5Scope : LegalModel (List Art72PvpEnforcementRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 72 "5" "赔偿数额应当包括权利人为制止侵权行为所支付的合理开支。").literalModel
    "赔偿数额应当包括制止侵权合理开支。" "对应第72条第5款。" [.reasonableExpensesIncluded]
@[legal_model] def art72p5Mapping : LegalModel.EnumerationMapping art72p5Scope :=
  art72p5Scope.mapSingleExplicit "赔偿数额应当包括权利人为制止侵权行为所支付的合理开支" [.reasonableExpensesIncluded]
@[norm_projection] def art72p5Projection : LegalModel.EnumerationProjection art72p5Scope :=
  art72p5Mapping.statement .penalty "侵权人"

@[legal_model] def art72p6Scope : LegalModel (List Art72PvpEnforcementRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 72 "6" "县级以上人民政府农业农村、林业草原主管部门处理侵犯植物新品种权案件时，为了维护社会公共利益，责令侵权人停止侵权行为，没收违法所得和种子；货值金额不足五万元的，并处一万元以上二十五万元以下罚款；货值金额五万元以上的，并处货值金额五倍以上十倍以下罚款。").literalModel
    "主管部门维护公共利益处理侵权案件的停止侵权、没收及分档罚款。" "对应第72条第6款。" [.publicInterestAdminPenalty]
@[legal_model] def art72p6Mapping : LegalModel.EnumerationMapping art72p6Scope :=
  art72p6Scope.mapSingleExplicit "县级以上人民政府农业农村、林业草原主管部门处理侵犯植物新品种权案件时，为了维护社会公共利益，责令侵权人停止侵权行为，没收违法所得和种子；货值金额不足五万元的，并处一万元以上二十五万元以下罚款；货值金额五万元以上的，并处货值金额五倍以上十倍以下罚款"
  [.publicInterestAdminPenalty]
@[norm_projection] def art72p6Projection : LegalModel.EnumerationProjection art72p6Scope :=
  art72p6Mapping.statement .penalty "县级以上人民政府农业农村、林业草原主管部门"
    (decode := art72p6Mapping.decodeWrapped "县级以上人民政府农业农村、林业草原主管部门")
    (prerequisites := ["处理侵犯植物新品种权案件时", "为了维护社会公共利益"])
    (quantityConstraint := some "货值金额不足五万元的，并处一万元以上二十五万元以下罚款；货值金额五万元以上的，并处货值金额五倍以上十倍以下罚款")

@[legal_model] def art72p7Scope : LegalModel (List Art72PvpEnforcementRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 72 "7" "假冒授权品种的，由县级以上人民政府农业农村、林业草原主管部门责令停止假冒行为，没收违法所得和种子；货值金额不足五万元的，并处一万元以上二十五万元以下罚款；货值金额五万元以上的，并处货值金额五倍以上十倍以下罚款。").literalModel
    "假冒授权品种的停止假冒、没收及分档罚款处罚。" "对应第72条第7款。" [.counterfeitingAdminPenalty]
@[legal_model] def art72p7Mapping : LegalModel.EnumerationMapping art72p7Scope :=
  art72p7Scope.mapSingleExplicit "假冒授权品种的，由县级以上人民政府农业农村、林业草原主管部门责令停止假冒行为，没收违法所得和种子；货值金额不足五万元的，并处一万元以上二十五万元以下罚款；货值金额五万元以上的，并处货值金额五倍以上十倍以下罚款"
  [.counterfeitingAdminPenalty]
@[norm_projection] def art72p7Projection : LegalModel.EnumerationProjection art72p7Scope :=
  art72p7Mapping.statement .penalty "县级以上人民政府农业农村、林业草原主管部门"
    (prerequisites := ["假冒授权品种"])
    (quantityConstraint := some "货值金额不足五万元的，并处一万元以上二十五万元以下罚款；货值金额五万元以上的，并处货值金额五倍以上十倍以下罚款")

/-- 第90条用语定义与新颖性例外/视为丧失（上游 N 截断第1、3款子项并触发300字截断上限，三项记录全覆盖）。 -/
@[legal_model, legal_non_action] inductive Art90DefinitionsRule where
  | termsLead
  | newlyListedFourYearNovelty
  | deemedLossOfNoveltyLead
  deriving DecidableEq, Repr

@[legal_model] def art90p1Scope : LegalModel (List Art90DefinitionsRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 90 "1" "本法下列用语的含义是：").literalModel
    "本法用语含义统领句（上游 N 截断第1至6项引文并触发旧版300字字段截断）。" "对应第90条第1款。" [.termsLead]
@[legal_model] def art90p1Mapping : LegalModel.EnumerationMapping art90p1Scope :=
  art90p1Scope.mapSingleExplicit "本法下列用语的含义是" [.termsLead]
@[norm_projection] def art90p1Projection : LegalModel.EnumerationProjection art90p1Scope :=
  art90p1Mapping.statement .composition "本法"
    (decode := art90p1Mapping.decodeExact
      "本法下列用语的含义是：（一）种质资源是指选育植物新品种的基础材料，包括各种植物的栽培种、野生种的繁殖材料以及利用上述繁殖材料人工创造的各种植物的遗传材料。（二）品种是指经过人工选育或者发现并经过改良，形态特征和生物学特性一致，遗传性状相对稳定的植物群体。（三）主要农作物是指稻、小麦、玉米、棉花、大豆。（四）主要林木由国务院林业草原主管部门确定并公布；省、自治区、直辖市人民政府林业草原主管部门可以在国务院林业草原主管部门确定的主要林木之外确定其他八种以下的主要林木。（五）林木良种是指通过审定的主要林木品种，在一定的区域内，其产量、适应性、抗性等方面明显优于当前主栽材料的繁殖材料和种植材料。（六）"
      "本法下列用语的含义是")

@[legal_model] def art90p2Scope : LegalModel (List Art90DefinitionsRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 90 "2" "本法施行后新列入国家植物品种保护名录的植物的属或者种，从名录公布之日起一年内提出植物新品种权申请的，在境内销售、推广该品种种子未超过四年的，具备新颖性。").literalModel
    "新列入名录植物属种公布起一年内申请且境内销售推广未超四年具备新颖性。" "对应第90条第2款。" [.newlyListedFourYearNovelty]
@[legal_model] def art90p2Mapping : LegalModel.EnumerationMapping art90p2Scope :=
  art90p2Scope.mapSingleExplicit "本法施行后新列入国家植物品种保护名录的植物的属或者种，从名录公布之日起一年内提出植物新品种权申请的，在境内销售、推广该品种种子未超过四年的，具备新颖性"
  [.newlyListedFourYearNovelty]
@[norm_projection] def art90p2Projection : LegalModel.EnumerationProjection art90p2Scope :=
  art90p2Mapping.statement .composition "植物品种"
    (decode := art90p2Mapping.decodeStripped (dropSuf := "。"))
    (prerequisites := ["本法施行后新列入国家植物品种保护名录的植物的属或者种", "从名录公布之日起一年内提出植物新品种权申请", "在境内销售、推广该品种种子未超过四年"])
    (proceduralTiming := some "从名录公布之日起一年内")
    (quantityConstraint := some "四年")

@[legal_model] def art90p3Scope : LegalModel (List Art90DefinitionsRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 90 "3" "除销售、推广行为丧失新颖性外，下列情形视为已丧失新颖性：").literalModel
    "视为已丧失新颖性情形统领句（上游 N 截断第7至12项引文）。" "对应第90条第3款。" [.deemedLossOfNoveltyLead]
@[legal_model] def art90p3Mapping : LegalModel.EnumerationMapping art90p3Scope :=
  art90p3Scope.mapSingleExplicit "除销售、推广行为丧失新颖性外，下列情形视为已丧失新颖性" [.deemedLossOfNoveltyLead]
@[norm_projection] def art90p3Projection : LegalModel.EnumerationProjection art90p3Scope :=
  art90p3Mapping.statement .composition "植物品种"
    (decode := art90p3Mapping.decodeExact
      "除销售、推广行为丧失新颖性外，下列情形视为已丧失新颖性：1.品种经省、自治区、直辖市人民政府农业农村、林业草原主管部门依据播种面积确认已经形成事实扩散的；2.农作物品种已审定或者登记两年以上未申请植物新品种权的。"
      "除销售、推广行为丧失新颖性外，下列情形视为已丧失新颖性")
    (exceptions := ["销售、推广行为丧失新颖性"])
    (proceduralTiming := some "两年以上")

/-- 第90条十二项法定用语及两项视为丧失新颖性情形分段完整法源词项映射（覆盖官方全文）。 -/
@[legal_model, legal_non_action] inductive Art90TermItem where
  | germplasmResource
  | variety
  | majorCrop
  | majorForestTree
  | improvedForestVariety
  | novelty
  | deemedLossDiffused
  | deemedLossOverTwoYears
  | distinctness
  | uniformity
  | stability
  | essentiallyDerivedVariety
  | knownVariety
  | label
  deriving DecidableEq, Repr

@[legal_model] def art90p1FullItemsScope : LegalModel (List Art90TermItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 90 "1"
    "本法下列用语的含义是：\n（一）种质资源是指选育植物新品种的基础材料，包括各种植物的栽培种、野生种的繁殖材料以及利用上述繁殖材料人工创造的各种植物的遗传材料。\n（二）品种是指经过人工选育或者发现并经过改良，形态特征和生物学特性一致，遗传性状相对稳定的植物群体。\n（三）主要农作物是指稻、小麦、玉米、棉花、大豆。\n（四）主要林木由国务院林业草原主管部门确定并公布；省、自治区、直辖市人民政府林业草原主管部门可以在国务院林业草原主管部门确定的主要林木之外确定其他八种以下的主要林木。\n（五）林木良种是指通过审定的主要林木品种，在一定的区域内，其产量、适应性、抗性等方面明显优于当前主栽材料的繁殖材料和种植材料。\n（六）新颖性是指申请植物新品种权的品种在申请日前，经申请权人自行或者同意销售、推广其种子，在中国境内未超过一年；在境外，木本或者藤本植物未超过六年，其他植物未超过四年。").literalModel
    "完整列明第90条第1款第（一）至（六）项法定用语定义。"
    "对应第90条第1款完整官方正文。"
    [.germplasmResource, .variety, .majorCrop, .majorForestTree, .improvedForestVariety, .novelty]

@[legal_model] def art90p1FullItemsMapping : LegalModel.EnumerationMapping art90p1FullItemsScope :=
  art90p1FullItemsScope.mapAtoms
    [("种质资源是指选育植物新品种的基础材料，包括各种植物的栽培种、野生种的繁殖材料以及利用上述繁殖材料人工创造的各种植物的遗传材料", .germplasmResource),
     ("品种是指经过人工选育或者发现并经过改良，形态特征和生物学特性一致，遗传性状相对稳定的植物群体", .variety),
     ("主要农作物是指稻、小麦、玉米、棉花、大豆", .majorCrop),
     ("主要林木由国务院林业草原主管部门确定并公布；省、自治区、直辖市人民政府林业草原主管部门可以在国务院林业草原主管部门确定的主要林木之外确定其他八种以下的主要林木", .majorForestTree),
     ("林木良种是指通过审定的主要林木品种，在一定的区域内，其产量、适应性、抗性等方面明显优于当前主栽材料的繁殖材料和种植材料", .improvedForestVariety),
     ("新颖性是指申请植物新品种权的品种在申请日前，经申请权人自行或者同意销售、推广其种子，在中国境内未超过一年；在境外，木本或者藤本植物未超过六年，其他植物未超过四年", .novelty)]

@[legal_model] def art90p3FullItemsScope : LegalModel (List Art90TermItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 90 "3"
    "除销售、推广行为丧失新颖性外，下列情形视为已丧失新颖性：\n1.品种经省、自治区、直辖市人民政府农业农村、林业草原主管部门依据播种面积确认已经形成事实扩散的；\n2.农作物品种已审定或者登记两年以上未申请植物新品种权的。\n（七）特异性是指一个植物品种有一个以上性状明显区别于已知品种。\n（八）一致性是指一个植物品种的特性除可预期的自然变异外，群体内个体间相关的特征或者特性表现一致。\n（九）稳定性是指一个植物品种经过反复繁殖后或者在特定繁殖周期结束时，其主要性状保持不变。\n（十）实质性派生品种是指由原始品种实质性派生，或者由该原始品种的实质性派生品种派生出来的品种，与原始品种有明显区别，并且除派生引起的性状差异外，在表达由原始品种基因型或者基因型组合产生的基本性状方面与原始品种相同。\n（十一）已知品种是指已受理申请或者已通过品种审定、品种登记、新品种保护，或者已经销售、推广的植物品种。\n（十二）标签是指印制、粘贴、固定或者附着在种子、种子包装物表面的特定图案及文字说明。").literalModel
    "完整列明第90条第3款两项视为丧失新颖性情形及第（七）至（十二）项法定用语定义。"
    "对应第90条第3款及后续第（七）至（十二）项完整官方正文。"
    [.deemedLossDiffused, .deemedLossOverTwoYears, .distinctness, .uniformity,
     .stability, .essentiallyDerivedVariety, .knownVariety, .label]

@[legal_model] def art90p3FullItemsMapping : LegalModel.EnumerationMapping art90p3FullItemsScope :=
  art90p3FullItemsScope.mapAtoms
    [("1.品种经省、自治区、直辖市人民政府农业农村、林业草原主管部门依据播种面积确认已经形成事实扩散的", .deemedLossDiffused),
     ("2.农作物品种已审定或者登记两年以上未申请植物新品种权的", .deemedLossOverTwoYears),
     ("特异性是指一个植物品种有一个以上性状明显区别于已知品种", .distinctness),
     ("一致性是指一个植物品种的特性除可预期的自然变异外，群体内个体间相关的特征或者特性表现一致", .uniformity),
     ("稳定性是指一个植物品种经过反复繁殖后或者在特定繁殖周期结束时，其主要性状保持不变", .stability),
     ("实质性派生品种是指由原始品种实质性派生，或者由该原始品种的实质性派生品种派生出来的品种，与原始品种有明显区别，并且除派生引起的性状差异外，在表达由原始品种基因型或者基因型组合产生的基本性状方面与原始品种相同", .essentiallyDerivedVariety),
     ("已知品种是指已受理申请或者已通过品种审定、品种登记、新品种保护，或者已经销售、推广的植物品种", .knownVariety),
     ("标签是指印制、粘贴、固定或者附着在种子、种子包装物表面的特定图案及文字说明", .label)]

end CnLaw.Semantics.Economic.SeedLaw.Varieties
