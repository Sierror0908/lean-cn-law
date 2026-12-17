import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 农村集体的成员确认、有限赋权与离开后的权益

《中华人民共和国农村集体经济组织法》2024-06-28 通过，2025-05-01 施行。
https://zcggs.moa.gov.cn/tzgg/202407/t20240702_6458184.htm

第11、12条的居民条件与增员指令分别核验。第15条转引第13条的三个项，
不赋予成员资格。第16至18条区分自愿退出、法定丧失和不得取消。
不对第66条的改革存量成员重新确认。任一未核事实保留三值。
-/

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership
open CnLaw CnLaw.Organization

@[legal_auxiliary "在本专题的三值析取证明中拆分已证成的备选事实"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "把本专题中已证成的否定条件还原为有证据支持的否定事实"]
private theorem not_yes (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_source] def residentText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 11, "1"⟩
  quotation := "户籍在或者曾经在农村集体经济组织并与农村集体经济组织形成稳定的权利义务关系，以农村集体经济组织成员集体所有的土地等财产为基本生活保障的居民，为农村集体经济组织成员。"

@[legal_source] def assemblyText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 12, "1"⟩
  quotation := "农村集体经济组织通过成员大会，依据前条规定确认农村集体经济组织成员。"

/-- 限居民。户籍联系、稳定关系和基本生活保障都针对同一组织。
此处只核成员大会确认所依据的第11条条件。 -/
@[legal_model] def residentBasis :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := residentText
     methods := [.literal, .systematic]
     supporting := [⟨assemblyText, .relatedProvision, "第12条第1款指定确认机关和所依条件。"⟩]
     conclusion := "现有或曾有户籍，且有稳定权利义务关系和法定财产保障，构成第11条居民条件。"
     scopeNote := "未把查明条件当成已经举行成员大会、确认或备案。"
     externalFacts := ["现在和过去的户籍", "稳定权利义务关系", "成员集体所有的土地等财产构成基本生活保障"] },
   fun current former stable support => (current.or former).and (stable.and support)⟩

theorem resident_basis_iff (c f s p : FactStatus) :
    residentBasis.expected c f s p = .established ↔
      (c = .established ∨ f = .established) ∧ s = .established ∧ p = .established := by
  simp only [residentBasis, FactStatus.and_eq_established_iff, or_yes]

theorem former_registration_boundary :
    residentBasis.expected .negated .established .established .established = .established ∧
    residentBasis.expected .negated .established .established .undetermined = .undetermined ∧
    residentBasis.expected .established .undetermined .negated .established = .negated := by
  decide

@[legal_source] def additionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 12, "2"⟩
  quotation := "对因成员生育而增加的人员，农村集体经济组织应当确认为农村集体经济组织成员。对因成员结婚、收养或者因政策性移民而增加的人员，农村集体经济组织一般应当确认为农村集体经济组织成员。"

/-- 各项均要求因该原因而增员。按原文分别输出“应当”和“一般应当”的依据。
原因可能重叠，事实不明不被归入任一确定类别。 -/
@[legal_model] def addition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := additionText
     methods := [.literal]
     conclusion := "生育触发应当确认，结婚、收养或政策性移民触发一般应当确认。"
     scopeNote := "只比较第2款两句的原因和规范强度，保留第1、3、5款及地方规则的适用审查。"
     externalFacts := ["成员生育、结婚、收养及政策性移民分别是否导致增员"] },
   fun birth marriage adoption migration =>
     (birth, marriage.or (adoption.or migration))⟩

theorem general_addition_iff (b m a p : FactStatus) :
    (addition.expected b m a p).2 = .established ↔
      m = .established ∨ a = .established ∨ p = .established := by
  simp only [addition, or_yes]

theorem birth_and_marriage_differ :
    addition.expected .established .negated .negated .negated = (.established, .negated) ∧
    addition.expected .negated .established .negated .negated = (.negated, .established) := by
  decide

@[legal_source] def extensionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 15, "1"⟩
  quotation := "非农村集体经济组织成员长期在农村集体经济组织工作，对集体做出贡献的，经农村集体经济组织成员大会全体成员四分之三以上同意，可以享有本法第十三条第七项、第九项、第十项规定的权利。"

@[legal_source] def rightsText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 13, "1"⟩
  quotation := "农村集体经济组织成员享有下列权利： （一）依照法律法规和农村集体经济组织章程选举和被选举为成员代表、理事会成员、监事会成员或者监事； （二）依照法律法规和农村集体经济组织章程参加成员大会、成员代表大会，参与表决决定农村集体经济组织重大事项和重要事务； （三）查阅、复制农村集体经济组织财务会计报告、会议记录等资料，了解有关情况； （四）监督农村集体经济组织的生产经营管理活动和集体收益的分配、使用，并提出意见和建议； （五）依法承包农村集体经济组织发包的农村土地； （六）依法申请取得宅基地使用权； （七）参与分配集体收益； （八）集体土地被征收征用时参与分配土地补偿费等； （九）享受农村集体经济组织提供的服务和福利； （十）法律法规和农村集体经济组织章程规定的其他权利。"

@[legal_source] def compositionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 26, "1"⟩
  quotation := "农村集体经济组织成员大会由具有完全民事行为能力的全体成员组成，是本农村集体经济组织的权力机构，依法行使下列职权： （一）制定、修改农村集体经济组织章程； （二）制定、修改农村集体经济组织内部管理制度； （三）确认农村集体经济组织成员； （四）选举、罢免农村集体经济组织理事会成员、监事会成员或者监事； （五）审议农村集体经济组织理事会、监事会或者监事的工作报告； （六）决定农村集体经济组织理事会成员、监事会成员或者监事的报酬及主要经营管理人员的聘任、解聘和报酬； （七）批准农村集体经济组织的集体经济发展规划、业务经营计划、年度财务预决算、收益分配方案； （八）对农村土地承包、宅基地使用和集体经营性财产收益权份额量化方案等事项作出决定； （九）对集体经营性建设用地使用、出让、出租方案等事项作出决定； （十）决定土地补偿费等的分配、使用办法； （十一）决定投资等重大事项； （十二）决定农村集体经济组织合并、分立等重大事项； （十三）法律法规和农村集体经济组织章程规定的其他职权。"

@[legal_source] def voteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 27, "3"⟩
  quotation := "成员大会实行一人一票的表决方式。成员大会作出决定，应当经本农村集体经济组织成员大会全体成员三分之二以上同意，本法或者其他法律法规、农村集体经济组织章程有更严格规定的，从其规定。"

/-- 一项第13条权利的赋予提案。以成员大会全体成员为分母。
未提供合计、分母为零、赞成票超总数时，票数条件均待核。 -/
@[legal_model] structure Proposal where
  nonMember : FactStatus
  longServiceHere : FactStatus
  contribution : FactStatus
  stricterRulesMet : FactStatus
  tally : Option (Nat × Nat)
  item : Nat

/-- 仅限法条列举的权利。第十项的具体权利内容由法律法规和章程另定。 -/
@[legal_model] def extension : LegalModel (Proposal → FactStatus) :=
  ⟨{ source := extensionText
     methods := [.literal, .systematic]
     supporting := [⟨rightsText, .relatedProvision, "所引三项分别为收益、服务福利及其他规定的权利。"⟩,
       ⟨compositionText, .relatedProvision, "有完全民事行为能力的全体成员组成成员大会。"⟩,
       ⟨voteText, .relatedProvision, "一般三分之二门槛不能替代特别门槛，另核更严规定。"⟩]
     conclusion := "第15条所列非成员的指定权利提案须获全体成员大会成员至少四分之三同意。"
     scopeNote := "并查其他适用的更严规定，无此类规定时该项成立。只核授权范围与票数，不推定取得身份或具体给付。"
     externalFacts := ["非成员身份", "在该组织长期工作及对集体的贡献", "更严规则满足情况", "合资格总人数和有效同意票数", "第13条项号"] },
   fun f => FactStatus.all [f.nonMember, f.longServiceHere, f.contribution, f.stricterRulesMet,
     FactStatus.ofBool (decide (f.item = 7 ∨ f.item = 9 ∨ f.item = 10)),
     match f.tally with
     | none => .undetermined
     | some (n, y) => if n = 0 ∨ n < y then .undetermined
         else FactStatus.ofBool (decide (3 * n ≤ 4 * y))]⟩

@[legal_auxiliary "将已核票数和项号上的布尔判定转回其精确命题"]
private theorem tested (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [h, FactStatus.ofBool]

theorem extension_iff (u l c s : FactStatus) (i n y : Nat) :
    extension.expected ⟨u, l, c, s, some (n, y), i⟩ = .established ↔
      u = .established ∧ l = .established ∧ c = .established ∧ s = .established ∧
      (i = 7 ∨ i = 9 ∨ i = 10) ∧ 0 < n ∧ y ≤ n ∧ 3 * n ≤ 4 * y := by
  simp only [extension, FactStatus.all, FactStatus.and_eq_established_iff, tested, and_true]
  by_cases h : n = 0 ∨ n < y
  · simp [h]
    omega
  · rw [ite_eq_right h, tested]
    have hn : 0 < n := by omega
    have hy : y ≤ n := by omega
    simp [hn, hy]

/-- 全体为4k人时，普通门槛不能代替特别门槛。 -/
theorem exact_three_quarters (k : Nat) (hk : 0 < k) :
    extension.expected ⟨.established, .established, .established, .established,
      some (4*k, 3*k), 7⟩ = .established ∧
    extension.expected ⟨.established, .established, .established, .established,
      some (4*k, 3*k-1), 7⟩ ≠ .established := by
  simp [extension_iff] <;> omega

theorem two_thirds_and_unlisted_right :
    extension.expected ⟨.established, .established, .established, .established,
      some (12, 8), 9⟩ = .negated ∧
    extension.expected ⟨.established, .established, .established, .established,
      some (12, 12), 8⟩ = .negated := by decide

theorem defective_ballots (n y : Nat) (h : n = 0 ∨ n < y) :
    extension.expected ⟨.established, .established, .established, .established,
      some (n, y), 10⟩ = .undetermined := by
  simp [extension, h, FactStatus.ofBool, FactStatus.all, FactStatus.and]

@[legal_source] def withdrawalText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 16, "1"⟩
  quotation := "农村集体经济组织成员提出书面申请并经农村集体经济组织同意的，可以自愿退出农村集体经济组织。"

@[legal_source] def afterExitText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 16, "2"⟩
  quotation := "农村集体经济组织成员自愿退出的，可以与农村集体经济组织协商获得适当补偿或者在一定期限内保留其已经享有的财产权益，但是不得要求分割集体财产。"

/-- 对成员分别输出退出许可、退出后协商适当补偿或限期保留既有财产权益的路径、
禁止要求分割集体财产。实际自愿退出须另核。 -/
@[legal_model] def withdrawal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := withdrawalText
     methods := [.literal, .systematic]
     supporting := [⟨afterExitText, .relatedProvision, "第2款的协商路径与禁止分割以已经自愿退出为前提。"⟩]
     conclusion := "书面申请和组织同意缺一不可，获许可与实际自愿退出区分。"
     scopeNote := "第2款直接取已核定的自愿退出事实，不推定获得补偿或无限期保留。"
     externalFacts := ["成员书面申请", "组织同意", "已自愿退出"] },
   fun written consent exited => (written.and consent, exited, exited)⟩

theorem permission_iff (w c e : FactStatus) :
    (withdrawal.expected w c e).1 = .established ↔ w = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff w c

theorem permission_before_exit :
    withdrawal.expected .established .established .negated =
      (.established, .negated, .negated) ∧
    withdrawal.expected .established .established .established =
      (.established, .established, .established) := by decide

@[legal_source] def lossText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 17, "1"⟩
  quotation := "有下列情形之一的，丧失农村集体经济组织成员身份： （一）死亡； （二）丧失中华人民共和国国籍； （三）已经取得其他农村集体经济组织成员身份； （四）已经成为公务员，但是聘任制公务员除外； （五）法律法规和农村集体经济组织章程规定的其他情形。"

@[legal_source] def retentionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 17, "2"⟩
  quotation := "因前款第三项、第四项情形而丧失农村集体经济组织成员身份的，依照法律法规、国家有关规定和农村集体经济组织章程，经与农村集体经济组织协商，可以在一定期限内保留其已经享有的相关权益。"

/-- 限原成员。otherGround 须为有法律法规或章程根据的独立事由，
不得把第18条所保护的原因本身填入。 -/
@[legal_model] structure LossFacts where
  death : FactStatus
  nationalityLost : FactStatus
  otherMembership : FactStatus
  civilServant : FactStatus
  appointmentSystem : FactStatus
  otherGround : FactStatus

/-- 第一项输出全部丧失事由的并集，第二项仅标记可能适用第2款的事由。 -/
@[legal_model] def loss : LegalModel (LossFacts → FactStatus × FactStatus) :=
  ⟨{ source := lossText
     methods := [.literal, .systematic]
     supporting := [⟨retentionText, .relatedProvision, "第2款只转引第1款第三、四项。"⟩]
     conclusion := "另取成员身份或成为非聘任制公务员是两项特殊丧失事由，聘任制例外仅修饰公务员。"
     scopeNote := "标记相应事由不判定实际丧失的原因及协商结果。"
     externalFacts := ["死亡", "丧失中国国籍", "取得其他组织成员身份", "成为公务员及聘任制认定", "其他法定或章程事由"] },
   fun f =>
     let special := f.otherMembership.or (f.civilServant.and f.appointmentSystem.not)
     (f.death.or (f.nationalityLost.or (special.or f.otherGround)), special)⟩

theorem loss_iff (f : LossFacts) :
    (loss.expected f).1 = .established ↔
      f.death = .established ∨ f.nationalityLost = .established ∨
      (f.otherMembership = .established ∨
        (f.civilServant = .established ∧ f.appointmentSystem = .negated)) ∨
      f.otherGround = .established := by
  simp only [loss, or_yes, FactStatus.and_eq_established_iff, not_yes]

theorem appointment_limits :
    loss.expected ⟨.negated, .negated, .negated, .established, .established, .negated⟩ =
      (.negated, .negated) ∧
    loss.expected ⟨.negated, .negated, .established, .established, .established, .negated⟩ =
      (.established, .established) ∧
    loss.expected ⟨.negated, .negated, .negated, .established, .undetermined, .negated⟩ =
      (.undetermined, .undetermined) := by decide

/-- 另核实际因第三、四项之一丧失身份，以及保留对象和期限。 -/
@[legal_model] def retention : LegalModel
    (LossFacts → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := retentionText
     methods := [.literal, .systematic]
     supporting := [⟨lossText, .relatedProvision, "沿用公务员例外及另取身份条件。"⟩]
     conclusion := "只有因第三、四项之一丧失身份且依规经协商，才能据第17条第2款限期保留既有相关权益。"
     scopeNote := "核验该路径的许可，不审定期限、数额、协商结果及其他法律依据。"
     externalFacts := ["实际丧失及原因", "法律法规、国家有关规定与章程的符合性", "已经协商", "限于一定期限及既有相关权益"] },
   fun f causal compliant consulted bounded => FactStatus.all
     [(loss.expected f).2, causal, compliant, consulted, bounded]⟩

theorem retention_iff (f : LossFacts) (a b c d : FactStatus) :
    retention.expected f a b c d = .established ↔
      (f.otherMembership = .established ∨
        (f.civilServant = .established ∧ f.appointmentSystem = .negated)) ∧
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp only [retention, loss, FactStatus.all, or_yes, FactStatus.and_eq_established_iff,
    not_yes, and_true]

theorem loss_alone_insufficient :
    let f : LossFacts := ⟨.negated, .established, .negated, .negated, .negated, .negated⟩
    (loss.expected f).1 = .established ∧
    retention.expected f .negated .established .established .established = .negated := by
  decide

@[legal_source] def protectedText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 18, "1"⟩
  quotation := "农村集体经济组织成员不因就学、服役、务工、经商、离婚、丧偶、服刑等原因而丧失农村集体经济组织成员身份。"

@[legal_source] def marriageText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_024", "2025-05-01", 18, "2"⟩
  quotation := "农村集体经济组织成员结婚，未取得其他农村集体经济组织成员身份的，原农村集体经济组织不得取消其成员身份。"

/-- 原成员因受保护的原因本身不得丧失身份，另核原组织因结婚不得取消的条件。
两项仅对所指原因成立，不排除独立的其他丧失事由。 -/
@[legal_model] def protection : LegalModel
    (LossFacts → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := marriageText
     methods := [.literal, .systematic]
     supporting := [⟨protectedText, .relatedProvision, "就学等原因受独立保护。"⟩,
       ⟨lossText, .relatedProvision, "第二款与第17条第三项使用同一另取成员身份事实。"⟩]
     conclusion := "第1款保护所列及经认定的同类原因，第2款核成员结婚且未取得其他成员身份。"
     scopeNote := "不把迁户、结婚或取得资格的可能性视为已经取得其他成员身份。"
     externalFacts := ["就学、服役、务工、经商、离婚、丧偶、服刑等保护事由", "成员结婚", "是否取得其他成员身份"] },
   fun f protectedReason married => (protectedReason, married.and f.otherMembership.not)⟩

theorem marriage_shield_iff (f : LossFacts) (p m : FactStatus) :
    (protection.expected f p m).2 = .established ↔
      m = .established ∧ f.otherMembership = .negated := by
  simp only [protection, FactStatus.and_eq_established_iff, not_yes]

theorem acquired_elsewhere (f : LossFacts) (h : f.otherMembership = .established)
    (p : FactStatus) :
    (loss.expected f).1 = .established ∧
    protection.expected f p .established = (p, .negated) := by
  constructor
  · exact (loss_iff f).mpr (.inr (.inr (.inl (.inl h))))
  · simp only [protection, h]
    rfl

theorem marriage_needs_evidence :
    let f : LossFacts := ⟨.negated, .negated, .undetermined, .negated, .negated, .negated⟩
    (loss.expected f).1 = .undetermined ∧
    protection.expected f .established .established = (.established, .undetermined) := by
  decide

end CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership
