import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国监察官法》任职、回避与退出
2021-08-20 通过，2022-01-01 施行。https://jjw.bjmtg.gov.cn/jjw/c101692/202603/496ccfc1032c40b58db32f2b5e358717.shtml
第12、13条核候选人，第24条核两人的同时任职，第21、34、53、54条区分免职、
辞职程序、暂时停职和追责。未核实的事实保留未定。每项否定只针对所查条件。
-/

namespace CnLaw.Semantics.Supervisors.Office
open CnLaw CnLaw.Organization

/-- 按第12条第1款逐项核实。复合项须核全项，学历按本科及以上判断。 -/
@[legal_model] structure Qualifications where
  nationality : FactStatus
  allegiance : FactStatus
  integrity : FactStatus
  competence : FactStatus
  fitness : FactStatus
  bachelorOrHigher : FactStatus
  otherStatutory : FactStatus

@[legal_model] def qualified : LegalModel (Qualifications → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1"⟩, "担任监察官应当具备下列条件："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1.1"⟩, "（一）具有中华人民共和国国籍；"⟩, .relatedProvision, "国籍"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1.2"⟩, "（二）忠于宪法，坚持中国共产党领导和社会主义制度；"⟩, .relatedProvision, "政治要求"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1.3"⟩, "（三）具有良好的政治素质、道德品行和廉洁作风；"⟩, .relatedProvision, "品行与作风"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1.4"⟩, "（四）熟悉法律、法规、政策，具有履行监督、调查、处置等职责的专业知识和能力；"⟩, .relatedProvision, "专业能力"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1.5"⟩, "（五）具有正常履行职责的身体条件和心理素质；"⟩, .relatedProvision, "身心条件"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1.6"⟩, "（六）具备高等学校本科及以上学历；"⟩, .relatedProvision, "学历"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1.7"⟩, "（七）法律规定的其他条件。"⟩, .relatedProvision, "其他法定条件"⟩]
     conclusion := "应当具备要求各项同时满足，本科本身达到学历下限。"
     scopeNote := "仅核第一款，不推定选用，也不把工作年限加作本条门槛。"
     externalFacts := ["候选人七项事实，其他条件须有法律依据。"] },
   fun q => FactStatus.all [q.nationality, q.allegiance, q.integrity, q.competence,
     q.fitness, q.bachelorOrHigher, q.otherStatutory]⟩

@[legal_model] def transition : LegalModel (Qualifications → FactStatus → FactStatus × FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 12, "2"⟩, "本法施行前的监察人员不具备前款第六项规定的学历条件的，应当接受培训和考核，具体办法由国家监察委员会制定。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 12, "1.6"⟩, "（六）具备高等学校本科及以上学历；"⟩, .relatedProvision, "前款第六项指本科及以上学历。"⟩]
     conclusion := "施行前监察人员学历不足即有培训和考核义务，两项均已接受才算履行完毕。"
     scopeNote := "依次返回义务触发和仍欠履行。不推定取得学历或当然可以任职。"
     externalFacts := ["施行前身份及培训、考核是否分别接受。"] },
   fun q prior done =>
     let duty := prior.and q.bachelorOrHigher.not
     (duty, duty.and (done.1.and done.2).not)⟩

theorem requirements (q : Qualifications) :
    qualified.expected q = .established ↔
      q.nationality = .established ∧ q.allegiance = .established ∧
      q.integrity = .established ∧ q.competence = .established ∧
      q.fitness = .established ∧ q.bachelorOrHigher = .established ∧
      q.otherStatutory = .established := by
  simp [qualified, FactStatus.all, FactStatus.and_eq_established_iff]

theorem training_pending (q : Qualifications) (p t a : FactStatus) :
    (transition.expected q p (t,a)).2 = .established ↔
      (p = .established ∧ q.bachelorOrHigher = .negated) ∧
      (t = .negated ∨ a = .negated) := by
  simp only [transition, FactStatus.and_eq_established_iff]
  cases q.bachelorOrHigher <;> cases t <;> cases a <;> simp [FactStatus.not, FactStatus.and]

theorem training_does_not_supply_degree (q : Qualifications) (h : q.bachelorOrHigher = .negated) :
    transition.expected q .established (.established, .established) = (.established, .negated) ∧
    qualified.expected q = .negated := by
  have absorb (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  constructor
  · simp only [transition, h]; rfl
  · simp only [qualified, h, FactStatus.all]
    change q.nationality.and (q.allegiance.and (q.integrity.and
      (q.competence.and (q.fitness.and .negated)))) = .negated
    simp only [absorb]

/-- 每项指曾有相应法定情形。轻微犯罪两种处理均须核实具体理由和机关。 -/
@[legal_model] structure Bars where
  criminalPenalty : FactStatus
  minorCrimeNonProsecution : FactStatus
  minorCrimeExemption : FactStatus
  partySanctionInItemTwo : FactStatus
  removedFromPost : FactStatus
  expelledFromService : FactStatus
  jointDiscreditSanction : FactStatus
  hasSpouse : FactStatus
  spouseMoved : FactStatus
  allChildrenMoved : FactStatus
  otherStatutory : FactStatus

@[legal_model] def barred : LegalModel (Bars → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 13, "1"⟩, "有下列情形之一的，不得担任监察官："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 13, "1.1"⟩, "（一）因犯罪受过刑事处罚，以及因犯罪情节轻微被人民检察院依法作出不起诉决定或者被人民法院依法免予刑事处罚的；"⟩, .relatedProvision, "刑事处理"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 13, "1.2"⟩, "（二）被撤销中国共产党党内职务、留党察看、开除党籍的；"⟩, .relatedProvision, "列举的党纪处分"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 13, "1.3"⟩, "（三）被撤职或者开除公职的；"⟩, .relatedProvision, "撤职或开除公职"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 13, "1.4"⟩, "（四）被依法列为失信联合惩戒对象的；"⟩, .relatedProvision, "失信联合惩戒"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 13, "1.5"⟩, "（五）配偶已移居国（境）外，或者没有配偶但是子女均已移居国（境）外的；"⟩, .relatedProvision, "家庭移居"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 13, "1.6"⟩, "（六）法律规定的其他情形。"⟩, .relatedProvision, "其他法定禁止"⟩]
     conclusion := "任一项成立即禁止。子女均移居的分支只适用于无配偶者。"
     scopeNote := "无子女时全体移居输入待核，不能由空集合推出。无配偶却报配偶已移居，整项审查待核。"
     externalFacts := ["逐项核定法定事由和当前配偶状态。无配偶时配偶移居可填未定。"] },
   fun b =>
     let family := (b.hasSpouse.and b.spouseMoved).or
       (b.hasSpouse.not.and b.allChildrenMoved)
     let result := b.criminalPenalty.or (b.minorCrimeNonProsecution.or (b.minorCrimeExemption.or
       (b.partySanctionInItemTwo.or (b.removedFromPost.or (b.expelledFromService.or
         (b.jointDiscreditSanction.or (family.or b.otherStatutory)))))))
     if b.hasSpouse = .negated ∧ b.spouseMoved = .established then .undetermined else result⟩

theorem family_switch (m : FactStatus) :
    let b : Bars := ⟨.negated,.negated,.negated,.negated,.negated,.negated,.negated,
      .established,.negated,m,.negated⟩
    barred.expected b = .negated ∧
    barred.expected { b with hasSpouse := .negated } = m ∧
    barred.expected { b with hasSpouse := .negated, spouseMoved := .established } =
      .undetermined := by
  cases m <;> decide

theorem minor_crime_bar (b : Bars)
    (valid : ¬ (b.hasSpouse = .negated ∧ b.spouseMoved = .established))
    (h : b.minorCrimeNonProsecution = .established ∨ b.minorCrimeExemption = .established) :
    barred.expected { b with criminalPenalty := .negated } = .established := by
  simp only [barred, ite_eq_right valid]
  rcases h with h | h
  · rw [h]; rfl
  · rw [h]; cases b.minorCrimeNonProsecution <;> rfl

/-- 第24条的亲属类别，近姻亲由外部核定。 -/
@[legal_model, legal_non_action] inductive Kin where
  | spouse | lineal | collateralWithinThree | closeAffinity
  deriving DecidableEq, Repr

@[legal_model] def kinTypes : LegalModel (List Kin) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1"⟩, "夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系"⟩
     methods := [.literal]
     conclusion := "四类关系满足任一即可，三代上限仅修饰旁系血亲。"
     scopeNote := "限任职回避，不作案件回避的近亲属定义。"
     externalFacts := ["关系认定及代数。"] },
   [.spouse, .lineal, .collateralWithinThree, .closeAffinity]⟩

@[legal_model] def kinMapping : LegalModel.EnumerationMapping kinTypes where
  entries := [("夫妻关系", [.spouse]), ("直系血亲关系", [.lineal]),
    ("三代以内旁系血亲", [.collateralWithinThree]), ("近姻亲关系", [.closeAffinity])]

@[legal_model] def collateral : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1"⟩, "三代以内旁系血亲"⟩
     methods := [.literal]
     conclusion := "三代以内含第三代。旁系已否定且未报代数时排除此路径。"
     scopeNote := "代数按共同祖先口径外核。低于二代或已否认旁系却报代数，资料不相容，待核。"
     externalFacts := ["是否旁系及核定代数，未报用 none。"] },
   fun related degree =>
     match degree with
     | none => if related = .negated then .negated else .undetermined
     | some n =>
       if related ≠ .established ∨ n < 2 then .undetermined
       else .ofBool (decide (n ≤ 3))⟩

theorem generation_limit (n : Nat) :
    collateral.expected .established (some n) =
      if n < 2 then .undetermined else if 4 ≤ n then .negated else .established := by
  by_cases h : n < 2
  · simp [collateral, h]
  · by_cases k : 4 ≤ n
    · have g : ¬ n ≤ 3 := by omega
      simp [collateral, h, k, g, FactStatus.ofBool]
    · have g : n ≤ 3 := by omega
      simp [collateral, h, k, g, FactStatus.ofBool]

theorem missing_generation (r : FactStatus) (n : Nat) :
    (collateral.expected r none = .negated ↔ r = .negated) ∧
    (collateral.expected r none = .undetermined ↔ r ≠ .negated) ∧
    collateral.expected .negated (some n) = .undetermined := by
  cases r <;> simp [collateral]

/-- 每人按所查职务归类。other 也是监察官，身份未核不填此值。 -/
@[legal_model, legal_non_action] inductive Post where
  | director | deputy | member | other
  deriving DecidableEq, Repr

@[legal_model] def samePosts : LegalModel (List (Post × Post)) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1.1"⟩, "主任、副主任、委员，上述人员和其他监察官"⟩
     methods := [.literal]
     conclusion := "同委前三职之间或前三职与其他监察官配对。混合组合先列前三职。"
     scopeNote := "列出职类组合，不判断具体职位数。"
     externalFacts := ["是否同一委员会。"] },
   [(.director,.director), (.director,.deputy), (.director,.member),
    (.deputy,.director), (.deputy,.deputy), (.deputy,.member),
    (.member,.director), (.member,.deputy), (.member,.member),
    (.director,.other), (.deputy,.other), (.member,.other)]⟩

@[legal_model] def sameMapping : LegalModel.EnumerationMapping samePosts where
  entries := [("主任、副主任、委员",
    [(.director,.director), (.director,.deputy), (.director,.member),
     (.deputy,.director), (.deputy,.deputy), (.deputy,.member),
     (.member,.director), (.member,.deputy), (.member,.member)]),
    ("上述人员和其他监察官", [(.director,.other), (.deputy,.other), (.member,.other)])]

@[legal_model] def adjacentPosts : LegalModel (List Post) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1.4"⟩, "主任、副主任、委员"⟩
     methods := [.literal]
     conclusion := "上下相邻两级均限三类职务。"
     scopeNote := "不包括隔级。"
     externalFacts := ["实际上下级关系。"] },
   [.director, .deputy, .member]⟩

@[legal_model] def adjacentMapping : LegalModel.EnumerationMapping adjacentPosts where
  entries := [("主任", [.director]), ("副主任", [.deputy]), ("委员", [.member])]

/-- 只比较同一对具体职务。两人是否均属监察官与任期是否重叠分别核定。 -/
@[legal_model] structure Pair where
  bothSupervisors : FactStatus
  simultaneous : FactStatus
  left : Option Post
  right : Option Post
  sameCommission : FactStatus
  adjacent : FactStatus
  sameDepartment : FactStatus
  sameAgency : FactStatus

@[legal_model] def incompatibility : LegalModel (Pair → (Kin → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1"⟩, "监察官之间有夫妻关系、直系血亲关系、三代以内旁系血亲以及近姻亲关系的，不得同时担任下列职务："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1.1"⟩, "（一）同一监察委员会的主任、副主任、委员，上述人员和其他监察官；"⟩, .relatedProvision, "同委组合"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1.2"⟩, "（二）监察委员会机关同一部门的监察官；"⟩, .relatedProvision, "同部门"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1.3"⟩, "（三）同一派驻机构、派出机构或者其他监察机构的监察官；"⟩, .relatedProvision, "同一机构"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 24, "1.4"⟩, "（四）上下相邻两级监察委员会的主任、副主任、委员。"⟩, .relatedProvision, "上下相邻组合"⟩]
     conclusion := "同委至少一人属前三职，上下相邻两级须两人均属前三职。同部门、同一监察机构单独判断。"
     scopeNote := "仅查两人同时任职。身份未立或同委与相邻等资料冲突时待核。"
     externalFacts := ["逐类亲属事实，旁系以代数判断值输入。两职是否同委、上下相邻、同一机关部门、同一派驻或派出或其他监察机构。"] },
   fun p evidence =>
     let kin := kinTypes.expected.foldr (fun k rest => (evidence k).or rest) .negated
     let principal := fun (x : Option Post) => match x with
       | none => FactStatus.undetermined
       | some post => FactStatus.ofBool (adjacentPosts.expected.contains post)
     let withinCommission := match p.left, p.right with
       | some x, some y => FactStatus.ofBool
           (samePosts.expected.contains (x,y) || samePosts.expected.contains (y,x))
       | _, _ => (principal p.left).or (principal p.right)
     if p.bothSupervisors ≠ .established ∨
        (p.adjacent = .established ∧
          (p.sameCommission = .established ∨ p.sameDepartment = .established)) ∨
        (p.sameDepartment = .established ∧ p.sameCommission = .negated) then .undetermined
     else
       let same := p.sameCommission.and withinCommission
       let levels := p.adjacent.and ((principal p.left).and (principal p.right))
       p.simultaneous.and (kin.and (same.or (levels.or (p.sameDepartment.or p.sameAgency))))⟩

theorem mixed_posts (k : Kin) (t : FactStatus) :
    let e := fun x => FactStatus.ofBool (decide (x = k))
    let p : Pair := ⟨.established,t,some .member,some .other,.established,
      .negated,.negated,.negated⟩
    incompatibility.expected p e = t ∧
    incompatibility.expected { p with sameCommission := .negated, adjacent := .established } e =
      .negated ∧
    incompatibility.expected { p with sameCommission := .negated, adjacent := .established, right := some .deputy } e = t := by
  cases k <;> cases t <;> decide

theorem unknown_post (e : Kin → FactStatus) (h : e .lineal = .established)
    (x : Option Post) :
    let p : Pair := ⟨.established,.established,x,none,.established,.negated,.negated,.negated⟩
    incompatibility.expected { p with sameDepartment := .established } e = .established ∧
    incompatibility.expected { p with left := some .other } e = .undetermined ∧
    incompatibility.expected { p with adjacent := .established } e = .undetermined := by
  simp only [incompatibility, kinTypes, List.foldr, h]
  cases e .spouse <;> cases x <;> try (rename_i y; cases y)
  all_goals exact ⟨rfl,rfl,rfl⟩

/-- 仅旁系关系待查时，同一机构两名普通监察官的判断随代数证据变化。 -/
theorem agency_collateral (r : FactStatus) (n : Option Nat) :
    let p : Pair := ⟨.established,.established,some .other,some .other,
      .undetermined,.negated,.negated,.established⟩
    let e := fun k => if k = Kin.collateralWithinThree then collateral.expected r n
      else FactStatus.negated
    incompatibility.expected p e = collateral.expected r n := by
  dsimp only
  generalize collateral.expected r n = v
  cases v <;> decide

example (e : Kin → FactStatus) (x y : Option Post) :
    incompatibility.expected ⟨.negated,.established,x,y,.established,.negated,
      .established,.negated⟩ e = .undetermined := by rfl

/-- 仅核第21条第四、五项。辞职已经成立和提出申请分别取证。 -/
@[legal_model] def removal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 21, "1"⟩, "监察官有下列情形之一的，应当免去其监察官职务："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 21, "1.4"⟩, "（四）辞职或者依法应当予以辞退的；"⟩, .relatedProvision, "辞职与辞退"⟩,
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 21, "1.5"⟩, "（五）因违纪违法被调离或者开除的；"⟩, .relatedProvision, "因违纪违法调离或开除"⟩]
     conclusion := "辞职、依法应予辞退各自足够。调离或开除须与违纪违法有因果联系。"
     scopeNote := "依次核监察官身份、辞职、应辞退、所查人事变动因违纪违法、调离、开除。仅核同一次变动。"
     externalFacts := ["身份、退出事由及其原因。"] },
   fun officer resigned discharge cause transfer expulsion =>
     if officer = .established then
       resigned.or (discharge.or (cause.and (transfer.or expulsion)))
     else .undetermined⟩

theorem disciplinary_removal (c t e : FactStatus) :
    removal.expected .established .negated .negated c t e = .established ↔
      c = .established ∧ (t = .established ∨ e = .established) := by
  cases c <;> cases t <;> cases e <;> decide

@[legal_model] def resignation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 34, "1"⟩, "监察官申请辞职，应当由本人书面提出，按照管理权限批准后，依照规定的程序免去其职务。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_049", "2022-01-01", 21, "1.4"⟩, "（四）辞职或者依法应当予以辞退的；"⟩, .relatedProvision, "申请尚不能证明辞职已成立。"⟩]
     conclusion := "对已申请辞职的监察官，先核本人书面提出和依权限批准，再核批准后按程序免职。"
     scopeNote := "第一项为申请与批准环节合规，第二项为整条路径合规。程序不合规不推断行为当然无效。"
     externalFacts := ["申请者身份、本人书面、按权限批准、免职在该批准之后、免职程序。"] },
   fun officer personalWriting approval afterApproval procedure =>
     if officer ≠ .established ∨ (approval = .negated ∧ afterApproval = .established)
     then (.undetermined, .undetermined)
     else
       let ready := personalWriting.and approval
       (ready, ready.and (afterApproval.and procedure))⟩

theorem resignation_order (w a later proc : FactStatus) :
    (resignation.expected .established w a later proc).2 = .established ↔
      (w = .established ∧ a = .established) ∧
      (later = .established ∧ proc = .established) := by
  cases a <;> cases later <;> simp [resignation, FactStatus.and_eq_established_iff]

theorem contradictory_sequence (w p : FactStatus) :
    resignation.expected .established w .negated .established p =
      (.undetermined, .undetermined) := by rfl

/-- 分别核立案状态、继续履职适宜性和实际停职手续。 -/
@[legal_model] def suspension : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 53, "1"⟩, "监察官涉嫌违纪违法，已经被立案审查、调查、侦查，不宜继续履行职责的，按照管理权限和规定的程序暂时停止其履行职务。"⟩
     methods := [.literal]
     conclusion := "涉嫌违纪违法、三类立案至少一类成立且不宜继续履职才触发暂时停职。另核执行权限和程序。"
     scopeNote := "第二项表示触发且停职实施合规。既不认定违法成立，也不推定免职。"
     externalFacts := ["监察官身份、涉嫌事实、立案审查、调查、侦查、不宜履职、依权限实施、依程序实施。"] },
   fun officer suspected review investigation criminal unsuitable authority procedure =>
     if officer = .established then
       let filed := review.or (investigation.or criminal)
       let duty := suspected.and (filed.and unsuitable)
       (duty, duty.and (authority.and procedure))
     else (.undetermined, .undetermined)⟩

theorem suspension_trigger (s r i c u a p : FactStatus) :
    (suspension.expected .established s r i c u a p).1 = .established ↔
      s = .established ∧
      ((r = .established ∨ i = .established ∨ c = .established) ∧ u = .established) := by
  simp only [suspension, ite_true, FactStatus.and_eq_established_iff]
  cases r <;> cases i <;> cases c <;> simp [FactStatus.or]

theorem suspension_process (a p : FactStatus) :
    (suspension.expected .established .established .negated .established .negated
      .established a p).2 = .established ↔ a = .established ∧ p = .established := by
  cases a <;> cases p <;> decide

/-- 立案且不宜履职与因违纪违法实际调离之间还隔着独立事实。 -/
theorem suspension_without_removal (a p : FactStatus) (cause : FactStatus) :
    (suspension.expected .established .established .established .negated .negated
      .established a p).1 = .established ∧
    removal.expected .established .negated .negated cause .negated .negated = .negated := by
  cases cause <;> exact ⟨rfl,rfl⟩

@[legal_model] def accountability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_049", "2022-01-01", 54, "2"⟩, "监察官涉嫌严重职务违法、职务犯罪或者对案件处置出现重大失误的，应当追究负有责任的领导人员和直接责任人员的责任。"⟩
     methods := [.literal]
     conclusion := "涉嫌严重职务违法、涉嫌职务犯罪或案件处置重大失误任一路径均触发责任审查。分别核领导和直接责任。"
     scopeNote := "按所查领导人员和直接责任人员分别输出追责条件。未核定责任不因职务自动追责。"
     externalFacts := ["涉事者监察官身份、两项涉嫌事实、重大失误、领导责任和直接责任。"] },
   fun officer serious crime mistake leader direct =>
     if officer = .established then
       let trigger := serious.or (crime.or mistake)
       (trigger.and leader, trigger.and direct)
     else (.undetermined, .undetermined)⟩

theorem handling_error (l d : FactStatus) :
    accountability.expected .established .negated .negated .established l d = (l,d) := by
  cases l <;> cases d <;> rfl

theorem responsibility_required (s c m : FactStatus) :
    accountability.expected .established s c m .negated .established =
      (.negated, .established) ↔
      s = .established ∨ c = .established ∨ m = .established := by
  cases s <;> cases c <;> cases m <;> decide

theorem unverified_officer (o : FactStatus) (h : o ≠ .established)
    (s r i c u a p : FactStatus) :
    suspension.expected o s r i c u a p = (.undetermined, .undetermined) ∧
    accountability.expected o s r i a p = (.undetermined, .undetermined) ∧
    removal.expected o s r i a p = .undetermined ∧
    resignation.expected o s r a p = (.undetermined, .undetermined) := by
  simp [suspension, accountability, removal, resignation, h]

-- 回归检查主引的条号，防止将相邻条文的计算与法源错配。
example :
    [qualified.reading.source, transition.reading.source, barred.reading.source,
     kinTypes.reading.source, collateral.reading.source, samePosts.reading.source,
     adjacentPosts.reading.source, incompatibility.reading.source, removal.reading.source,
     resignation.reading.source, suspension.reading.source, accountability.reading.source].map
       (fun s => s.provision.article) = [12,12,13,24,24,24,24,24,21,34,53,54] := by decide

end CnLaw.Semantics.Supervisors.Office
