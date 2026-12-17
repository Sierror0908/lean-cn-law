import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国公益事业捐赠法》受赠、履约与用途监督
1999-06-28 通过，1999-09-01 施行。第4、10、11、12、14、15、21、28条选段。
https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3510220.html

一次核同一笔捐赠。先看行为与受赠资格，再查协议、工程、入境及事后处理。
事实未查清或证据冲突用未定。否定只针对所问条件，不能推出免责。
-/

namespace CnLaw.Semantics.PublicWelfareDonation
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans

@[legal_auxiliary "展开三值析取的成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 分开报告自愿无偿、摊派和假借捐赠营利。即使形式上声明自愿，仍查摊派。 -/
@[legal_model] def conduct :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-09-01", 4, "1"⟩,
        "捐赠应当是自愿和无偿的，禁止强行摊派或者变相摊派，不得以捐赠为名从事营利活动。"⟩
     methods := [.literal]
     conclusion := "自愿和无偿须兼具。两种摊派任一成立均属禁止，营利禁令独立。"
     scopeNote := "只列各项事实判断，不合成捐赠效力。"
     externalFacts := ["真实意愿、无偿性、强行与变相摊派、以捐赠为名营利。"] },
   fun willing free forced disguised profit =>
     (willing.and free, forced.or disguised, profit)⟩

theorem clean_iff (w f a b p : FactStatus) :
    conduct.expected w f a b p = (.established, .negated, .negated) ↔
      (w = .established ∧ f = .established) ∧
      (a = .negated ∧ b = .negated) ∧ p = .negated := by
  simp only [conduct, Prod.mk.injEq, FactStatus.and_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 依第10条第2、3款核定完整资格，不能仅凭机构名称认定。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | publicGroup
  | nonprofitInstitution
  deriving DecidableEq

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := conduct.reading.source.atPosition 10 "1"
        "公益性社会团体和公益性非营利的事业单位可以依照本法接受捐赠。"
     methods := [.literal]
     conclusion := "两类各自可以受赠。公益性社会团体须依法成立且以发展公益事业为宗旨，事业单位须依法成立、从事公益事业且非营利。"
     scopeNote := "由外部依第2、3款核定类别，例示机构不作为封闭名单。"
     supporting := [
       ⟨conduct.reading.source.atPosition 10 "2"
        "本法所称公益性社会团体是指依法成立的，以发展公益事业为宗旨的基金会、慈善组织等社会团体。", .relatedProvision, "公益性社会团体的资格。"⟩,
       ⟨conduct.reading.source.atPosition 10 "3"
        "本法所称公益性非营利的事业单位是指依法成立的，从事公益事业的不以营利为目的的教育机构、科学研究机构、医疗卫生机构、社会公共文化机构、社会公共体育机构和社会福利机构等。", .relatedProvision, "公益性非营利的事业单位的资格。"⟩] },
   [.publicGroup, .nonprofitInstitution]⟩

@[legal_model] def recipientTerms : LegalModel.EnumerationMapping recipients :=
  { entries := [("公益性社会团体", [.publicGroup]), ("公益性非营利的事业单位", [.nonprofitInstitution])] }

@[legal_model, legal_organization_use] def groupRef : OrganizationReferences recipientTerms :=
  ⟨fun
    | .publicGroup => some (.organizationType Constitution.IndependentPowers.socialGroupType)
    | .nonprofitInstitution => none⟩

/-- 两项资格分别取证。第28条按同一名单选择接管人。 -/
@[legal_model] def ordinary : LegalModel ((Recipient → FactStatus) → FactStatus) :=
  ⟨recipients.reading, fun qualification =>
    recipients.expected.foldr (fun r rest => (qualification r).or rest) .negated⟩

theorem ordinary_iff (q : Recipient → FactStatus) :
    ordinary.expected q = .established ↔
      q .publicGroup = .established ∨ q .nonprofitInstitution = .established := by
  simp [ordinary, recipients, either]

/-- 地方政府、中央政府及政府部门。层级按所属政府核定。 -/
@[legal_model, legal_non_action] inductive Authority where
  | localGov | centralGov | department
  deriving DecidableEq

@[legal_model] def publicBodies : LegalModel (List (Authority × Level)) :=
  ⟨{ source := conduct.reading.source.atPosition 11 "1" "县级以上人民政府及其部门可以接受捐赠"
     methods := [.literal]
     conclusion := "以上包含县级。政府与所属部门均在列，中央人民政府归入高于县级。"
     scopeNote := "只列主体范围，实际身份、隶属及触发条件另核。" },
   [(.localGov, .county), (.localGov, .aboveCounty), (.centralGov, .aboveCounty),
    (.department, .county), (.department, .aboveCounty)]⟩

@[legal_model] def bodyTerms : LegalModel.EnumerationMapping publicBodies :=
  { entries := [("县级以上人民政府", [(.localGov, .county), (.localGov, .aboveCounty),
      (.centralGov, .aboveCounty)]), ("其部门", [(.department, .county), (.department, .aboveCounty)])] }

@[legal_model, legal_organization_use] def bodyRefs : OrganizationReferences bodyTerms :=
  ⟨fun
    | (.localGov, _) => some (.organizationType localGovernmentType)
    | (.centralGov, _) => some (.organization OrganizationAuthority.stateCouncilOrgId)
    | (.department, _) => none⟩

/-- 先给出事件是否满足，再给出机关受赠依据。身份不明、层级矛盾或主体不在列时不作授权判断。 -/
@[legal_model] def acceptance :
    LegalModel (Option Authority → Option Level → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 11 "1"
        "在发生自然灾害时或者境外捐赠人要求县级以上人民政府及其部门作为受赠人时，县级以上人民政府及其部门可以接受捐赠，并依照本法的有关规定对捐赠财产进行管理。"
     methods := [.literal]
     conclusion := "自然灾害独立触发。另一途径须境外捐赠人要求该机关受赠。"
     scopeNote := "只问本款接受捐赠的依据，不判后续管理是否合法。"
     externalFacts := ["候选机关及层级、发生自然灾害、境外身份、指定该机关为受赠人的要求。"] },
   fun actor level disaster overseas request =>
     let trigger := disaster.or (overseas.and request)
     (trigger, match actor, level with
       | some a, some l =>
         if (a, l) ∈ publicBodies.expected then trigger else .undetermined
       | _, _ => .undetermined)⟩

theorem event_iff (a l) (d o r : FactStatus) :
    (acceptance.expected a l d o r).1 = .established ↔
      d = .established ∨ (o = .established ∧ r = .established) := by
  simp only [acceptance, either, FactStatus.and_eq_established_iff]

theorem county_boundary (d o r : FactStatus) :
    let event := d.or (o.and r)
    (acceptance.expected (some .localGov) (some .belowCounty) d o r).2 = .undetermined ∧
    (acceptance.expected (some .localGov) (some .county) d o r).2 = event ∧
    (acceptance.expected (some .department) (some .county) d o r).2 = event ∧
    (acceptance.expected (some .localGov) (some .aboveCounty) d o r).2 = event ∧
    (acceptance.expected (some .department) (some .aboveCounty) d o r).2 = event ∧
    (acceptance.expected (some .centralGov) (some .aboveCounty) d o r).2 = event := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem uncertain_body (a l) (d o r : FactStatus) :
    (acceptance.expected a none d o r).2 = .undetermined ∧
    (acceptance.expected none l d o r).2 = .undetermined ∧
    (acceptance.expected (some .centralGov) (some .county) d o r).2 = .undetermined := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- 已受赠机关拟转交给候选人，或拟按捐赠人意愿分发、兴办公益事业。
并列核对两条路径，任一路径均不得使本机关受益。 -/
@[legal_model] def disposition :
    LegalModel (FactStatus → (Recipient → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 11 "2"
        "县级以上人民政府及其部门可以将受赠财产转交公益性社会团体或者公益性非营利的事业单位；也可以按照捐赠人的意愿分发或者兴办公益事业，但是不得以本机关为受益对象。"
     methods := [.literal, .systematic]
     conclusion := "转交核对接收主体，分发或兴办公益事业核对捐赠人意愿。末句禁止本机关受益。"
     scopeNote := "比较两种拟议安排，未确认属于本款受赠机关时不判。"
     supporting := [⟨recipients.reading.source, .relatedProvision, "转交对象限同法两类机构。"⟩]
     externalFacts := ["本款受赠机关身份、候选人资格、分发或兴办是否符合捐赠人意愿、本机关受益。"] },
   fun agency q wishes selfBenefit =>
     if agency = .established then
       ((ordinary.expected q).and selfBenefit.not, wishes.and selfBenefit.not)
     else (.undetermined, .undetermined)⟩

theorem no_self_benefit (q : Recipient → FactStatus) (w : FactStatus) :
    disposition.expected .established q w .established = (.negated, .negated) ∧
    disposition.expected .established q w .negated = (ordinary.expected q, w) := by
  simp only [disposition, ite_true, FactStatus.not]
  cases ordinary.expected q <;> cases w <;> decide

/-- 对有约定截止时点的转移，差值为实际转移时点减截止时点，按约定精度计。
未转移时不填差值。尚未转移不等于逾期。 -/
@[legal_model] def performance :
    LegalModel (FactStatus → FactStatus → Option Int → FactStatus → FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 12 "2"
        "捐赠人应当依法履行捐赠协议，按照捐赠协议约定的期限和方式将捐赠财产转移给受赠人。"
     methods := [.literal]
     conclusion := "在协议约束下，交给受赠人、未超过约定截止时点、符合约定方式须同时满足。"
     scopeNote := "核对是否已按约完成转移。无适用协议或事实矛盾时未定，不判违约、撤销与强制履行。"
     assumptions := ["按有最迟时点且允许提前履行的约定计算，零表示恰到期。"]
     externalFacts := ["协议适用、转移给受赠人、时间差、方式符合约定。"] },
   fun applies delivered offset manner =>
     match applies, delivered, offset with
     | .established, .established, some delta => (FactStatus.ofBool (decide (delta ≤ 0))).and manner
     | .established, .negated, none => .negated
     | _, _, _ => .undetermined⟩

theorem performance_iff (a t : FactStatus) (d : Option Int) (m : FactStatus) :
    performance.expected a t d m = .established ↔
      a = .established ∧ t = .established ∧ (∃ n : Int, d = some n ∧ n ≤ 0) ∧
      m = .established := by
  cases a <;> cases t <;> cases d <;> simp [performance, FactStatus.and_eq_established_iff]
  rename_i n
  by_cases h : n ≤ 0 <;> simp [h, FactStatus.ofBool]

theorem deadline (m : FactStatus) :
    performance.expected .established .established (some (-1)) m = m ∧
    performance.expected .established .established (some 0) m = m ∧
    performance.expected .established .established (some 1) m = .negated := by
  cases m <;> decide

theorem missing_or_inconsistent (a t m : FactStatus) (n : Int) :
    performance.expected a t none m =
      (if a = .established ∧ t = .negated then .negated else .undetermined) ∧
    performance.expected a .negated (some n) m = .undetermined := by
  cases a <;> cases t <;> exact ⟨rfl, rfl⟩

/-- 本工程捐赠人身份、单独捐赠、主要出资、所提名称已报县级以上人民政府批准并获准。
依次回答留名、提名、提名且获准三问。 -/
@[legal_model] def naming :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 14 "1"
        "捐赠人对于捐赠的公益事业工程项目可以留名纪念；捐赠人单独捐赠的工程项目或者主要由捐赠人出资兴建的工程项目，可以由捐赠人提出工程项目的名称，报县级以上人民政府批准。"
     methods := [.literal]
     conclusion := "留名不受出资主次限制。单独捐赠或主要出资可提名，提名不代替政府批准。"
     scopeNote := "不设主要出资比例，不推定政府应批准。"
     externalFacts := ["工程捐赠人身份、单独捐赠、主要出资及法定政府批准事实。"] },
   fun donor sole main approval =>
     if donor = .established then
       let proposal := sole.or main
       (.established, proposal, proposal.and approval)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem approved_iff (d s m a : FactStatus) :
    (naming.expected d s m a).2.2 = .established ↔
      d = .established ∧ (s = .established ∨ m = .established) ∧ a = .established := by
  cases d <;> simp [naming, FactStatus.and_eq_established_iff, either]

theorem inscription_only (a : FactStatus) :
    naming.expected .established .negated .negated a = (.established, .negated, .negated) := by
  rfl

example : naming.expected .established .negated .established .undetermined =
    (.established, .established, .undetermined) := by decide

/-- 境外捐赠入境场景。分别核对受赠人入境手续义务、申领义务、海关凭证条件。
最后一项只问是否有证可凭，不预测验放决定。 -/
@[legal_model] def entry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 15 "1"
        "境外捐赠人捐赠的财产，由受赠人按照国家有关规定办理入境手续；捐赠实行许可证管理的物品，由受赠人按照国家有关规定办理许可证申领手续，海关凭许可证验放、监管。"
     methods := [.literal]
     conclusion := "境外财产须办理入境手续。受许可证管理时另办申领，申请本身不能代替许可证。"
     scopeNote := "限境外捐赠入境。未确认境外身份时不判其他情形的手续。"
     externalFacts := ["境外捐赠人、物品受许可证管理、已具备相应有效许可证。"] },
   fun overseas controlled permit =>
     if overseas = .established then
       (.established, controlled, controlled.and permit)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem permit_iff (o c p : FactStatus) :
    (entry.expected o c p).2.2 = .established ↔
      o = .established ∧ c = .established ∧ p = .established := by
  cases o <;> simp [entry, FactStatus.and_eq_established_iff]

theorem entry_without_license_duty (p : FactStatus) :
    entry.expected .established .negated p = (.established, .negated, .negated) ∧
    entry.expected .established .established .undetermined =
      (.established, .established, .undetermined) := by
  exact ⟨rfl, rfl⟩

/-- 对捐赠人关于受赠财产使用或管理的查询，区分答复义务和已查明的未如实答复。 -/
@[legal_model] def inquiry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 21 "1"
        "捐赠人有权向受赠人查询捐赠财产的使用、管理情况，并提出意见和建议。对于捐赠人的查询，受赠人应当如实答复。"
     methods := [.literal]
     conclusion := "捐赠人就使用或管理任一事项查询即须如实答复，无须先证明擅改用途。"
     scopeNote := "只查答复，不从查询权推出投诉权。"
     externalFacts := ["查询者为捐赠人、查询使用、查询管理、受赠人已如实答复。"] },
   fun donor use management truthful =>
     if donor = .established then
       let duty := use.or management
       (duty, duty.and truthful.not)
     else (.undetermined, .undetermined)⟩

theorem reply_failure_iff (d u m t : FactStatus) :
    (inquiry.expected d u m t).2 = .established ↔
      d = .established ∧ (u = .established ∨ m = .established) ∧ t = .negated := by
  cases d <;> cases t <;> simp [inquiry, FactStatus.and_eq_established_iff, either, FactStatus.not]

example : inquiry.expected .established .negated .established .undetermined =
    (.established, .undetermined) := by decide

/-- 同一次擅改的处置。两项改变指擅改事实。若同一行为既有许可又认定擅改，证据冲突。
拒绝指经有权部门责令后拒不改正，征求意见指拒绝之后、移交之前的程序。
候选管理人的宗旨比对由外部核实。 -/
@[legal_model] structure Change where
  recipient : FactStatus
  permission : FactStatus
  nature : FactStatus
  purpose : FactStatus
  refusedAfterOrder : FactStatus
  consultedAfterRefusal : FactStatus
  candidate : Recipient → FactStatus
  sameOrSimilarAim : FactStatus

/-- 依次为有关部门责令改正并警告的事由，以及政府交给该候选人管理的条件。
未核实受赠人身份时不对其作处置判断。 -/
@[legal_model] def response : LegalModel (Change → FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 28 "1"
        "受赠人未征得捐赠人的许可，擅自改变捐赠财产的性质、用途的，由县级以上人民政府有关部门责令改正，给予警告。拒不改正的，经征求捐赠人的意见，由县级以上人民政府将捐赠财产交由与其宗旨相同或者相似的公益性社会团体或者公益性非营利的事业单位管理。"
     methods := [.literal, .systematic]
     conclusion := "未获许可擅改性质或用途触发县级以上人民政府有关部门责令改正并警告。拒不改正后须征求捐赠人意见，由县级以上人民政府交给适格且宗旨相同或相似者管理。"
     scopeNote := "许可与征求意见分属不同阶段。不判断处罚裁量、实际管辖或宗旨比较对象。"
     supporting := [⟨recipients.reading.source, .relatedProvision, "接管者的两类主体资格沿用本法第10条。"⟩]
     externalFacts := ["受赠人身份、许可、擅改事实、拒改及征求意见的先后、接管资格与宗旨。"] },
   fun c =>
     if c.recipient = .established ∧
        ¬(c.permission = .established ∧ (c.nature.or c.purpose) = .established) then
       let cause := c.permission.not.and (c.nature.or c.purpose)
       (cause, cause.and (c.refusedAfterOrder.and (c.consultedAfterRefusal.and
         ((ordinary.expected c.candidate).and c.sameOrSimilarAim))))
     else (.undetermined, .undetermined)⟩

theorem correction_iff (c : Change) :
    (response.expected c).1 = .established ↔
      c.recipient = .established ∧ c.permission = .negated ∧
      (c.nature = .established ∨ c.purpose = .established) := by
  cases h : c.recipient <;> cases k : c.permission <;>
    simp [response, h, k, FactStatus.not, FactStatus.and_eq_established_iff, either]
  split <;> simp [FactStatus.and]

theorem transfer_iff (c : Change) :
    (response.expected c).2 = .established ↔
      (response.expected c).1 = .established ∧ c.refusedAfterOrder = .established ∧
      c.consultedAfterRefusal = .established ∧
      (c.candidate .publicGroup = .established ∨ c.candidate .nonprofitInstitution = .established) ∧
      c.sameOrSimilarAim = .established := by
  simp only [response]
  split <;> simp [FactStatus.and_eq_established_iff, ordinary_iff]

/-- 仅擅改用途、已拒改且候选人适格时，缺少征求意见的证据仍不能确认移交条件。 -/
theorem consultation_matters (heard : FactStatus) :
    response.expected ⟨.established, .negated, .negated, .established, .established, heard,
      (fun | .publicGroup => .negated | .nonprofitInstitution => .established), .established⟩ =
      (.established, heard) := by
  cases heard <;> decide

example (c : Change) : response.expected { c with recipient := .negated } =
    (.undetermined, .undetermined) := by rfl

example (c : Change) : response.expected
    { c with recipient := .established, permission := .established, nature := .established } =
    (.undetermined, .undetermined) := by rfl

-- 防止资格、机关引用及程序条款在重排时错位。
example :
    groupRef.referent .publicGroup = some (.organizationType Constitution.IndependentPowers.socialGroupType) ∧
    bodyRefs.referent (.localGov, .county) = some (.organizationType localGovernmentType) ∧
    bodyRefs.referent (.centralGov, .aboveCounty) = some (.organization OrganizationAuthority.stateCouncilOrgId) := by
  decide

example :
    ([conduct.reading, recipients.reading, publicBodies.reading, acceptance.reading,
      disposition.reading, performance.reading, naming.reading, entry.reading, inquiry.reading,
      response.reading].map fun r => (r.source.provision.article, r.source.provision.paragraph)) =
      [(4,"1"), (10,"1"), (11,"1"), (11,"1"), (11,"2"), (12,"2"), (14,"1"), (15,"1"),
       (21,"1"), (28,"1")] ∧
    (recipients.reading.supporting.map fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(10,"2"), (10,"3")] := by decide

end CnLaw.Semantics.PublicWelfareDonation
