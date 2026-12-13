import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 形式化范围：宪法第67条第14至17项（2018年；2004年对应13至16项正文核对）。代表任免、条约协定、衔级及勋章荣誉称号。

## 对象与动作不能互相替代
2018年第14项决定驻外全权代表任免，第15项决定外国条约和重要协定的批准与废除，
第16项规定衔级制度，第17项规定和决定授予勋章、荣誉称号。第14、15项的“决定”不能泛化为任意规定动作。
全权代表身份、外国缔结事实、协定重要性、其他专门衔级性质均非程序可从名称直接推出的事实。
模型用三态证据承担这些前提；例如仅证明与外国缔结而未证协定重要性，仍不能自动确认该项权限。
2004正文项号比2018少一项；相同措辞不表示相同的版本和项号。
-/
namespace CnLaw.Semantics.Constitution.CommitteeDistinctions

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第14至17项共用类型与条件模型 -/

/-- 第67条明列的规定或决定以及对应任免、批准废除行为，类型差异具有法律意义。 -/
@[legal_model, legal_action] inductive Action where
  | decideAppointment | decideRemoval | decideRatification | decideAbrogation
  | prescribeSystem | prescribeAward | decideAward
  deriving DecidableEq, Repr

/-- 第67条第14—17项法定对象，条约及重要协定须另有性质认定。 -/
@[legal_model, legal_non_action] inductive Subject where
  | representativeAbroad | treaty | agreement | militaryRanks | diplomaticRanks | otherSpecialRanks
  | nationalMedal | nationalHonor
  deriving DecidableEq, Repr

/-- 各事实须指向同一拟议行为；仅核验该行为所需条件。协定是否重要由外部认定。
记录全权身份、外国缔结、协定重要性与衔级性质等外部判断，未提供的字段保留未知，而非默认为满足。 -/
@[legal_model] structure Evidence where
  plenipotentiary : FactStatus := .undetermined
  concludedWithForeignState : FactStatus := .undetermined
  importantAgreement : FactStatus := .undetermined
  specialRankSystem : FactStatus := .undetermined

/-- 只识别常委会及相符动作、事项，外部资格或性质未核定时保留待定。
对 actor、action、subject 三者联合匹配；相应性质证据只在特定分支适用。不同事项不能因相同行为词而互相替代。 -/
@[legal_model] def authority (actor : OrgId) (action : Action) (subject : Subject) (e : Evidence) : FactStatus :=
  if actor != npcscOrgId then .negated else
  match subject, action with
  | .representativeAbroad, .decideAppointment | .representativeAbroad, .decideRemoval => e.plenipotentiary
  | .treaty, .decideRatification | .treaty, .decideAbrogation => e.concludedWithForeignState
  | .agreement, .decideRatification | .agreement, .decideAbrogation =>
    e.concludedWithForeignState.and e.importantAgreement
  | .militaryRanks, .prescribeSystem | .diplomaticRanks, .prescribeSystem => .established
  | .otherSpecialRanks, .prescribeSystem => e.specialRankSystem
  | .nationalMedal, .prescribeAward | .nationalMedal, .decideAward
  | .nationalHonor, .prescribeAward | .nationalHonor, .decideAward => .established
  | _, _ => .negated

/-! ## 第14项：驻外全权代表任免 -/

@[legal_source] def representativeBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十四）决定驻外全权代表的任免；"

@[legal_model] def representativeBinding : LegalModel (OrgId → Action → Subject → Evidence → FactStatus) :=
  ⟨{ source := representativeBindingSource, methods := [.literal]
     conclusion := "决定驻外全权代表任免须核定全权代表身份。"
     scopeNote := "仅第14项，不能代替具体任命手续；共用模型的其他分支由其他条款支持。"
     externalFacts := ["具体驻外代表是否具备全权身份。"] }, authority⟩

-- 驻外代表任免的身份未经查明，虽机关与动作匹配，仍不确认具体决定权限。
example : authority npcscOrgId .decideRemoval .representativeAbroad {} = .undetermined := by decide

/-! ## 第15至17项：批准废除、衔级制度及国家荣誉 -/


@[legal_source] def source2018Art67p1Item15 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十五）决定同外国缔结的条约和重要协定的批准和废除；"

@[legal_source] def source2018Art67p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十六）规定军人和外交人员的衔级制度和其他专门衔级制度；"

@[legal_source] def source2018Art67p1Item17 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十七）规定和决定授予国家的勋章和荣誉称号；"

@[legal_model] def otherCommitteeDistinctionsModelBinding : LegalModel (OrgId → Action → Subject → Evidence → FactStatus) :=
  ⟨{ source := source2018Art67p1Item15, methods := [.literal]
     conclusion := "第15项决定对外条约及重要协定的批准废除；第16项规定衔级制度；第17项规定和决定授予勋章和荣誉称号。"
     scopeNote := "三项明列动作与对象分别匹配；不把规定制度当具体授予。"
     supporting := [⟨source2018Art67p1Item16,.relatedProvision,"衔级制度。"⟩,⟨source2018Art67p1Item17,.relatedProvision,"国家勋章、荣誉称号。"⟩]
     externalFacts := ["协定的重要性、对外缔结、是否属专门衔级制度。"] }, authority⟩

-- 仅有与外国缔结的事实，不足以证明协定属于第15项重要协定。
example : authority npcscOrgId .decideRatification .agreement {concludedWithForeignState := .established} = .undetermined := by decide

/-! ## 动作与对象的完整对应表
以已核实身份、性质的抽象情境过滤已有 authority，配对保留适用关系；不确认个案证据。 -/

@[legal_auxiliary "穷尽表示类型中的候选动作，不是每项法定权限全集"]
def actionUniverse : List Action :=
  [.decideAppointment,.decideRemoval,.decideRatification,.decideAbrogation,
   .prescribeSystem,.prescribeAward,.decideAward]

@[legal_auxiliary "有限动作表示的穷尽性，不是法律判断"]
theorem actionUniverse_complete (a : Action) : a ∈ actionUniverse := by cases a <;> decide

@[legal_model] def authorizedPairs (subjects : List Subject) : List (Action × Subject) :=
  subjects.flatMap (fun subject => (actionUniverse.filter (fun action =>
    authority npcscOrgId action subject ⟨.established,.established,.established,.established⟩ == .established)).map
      (fun action => (action,subject)))

@[legal_model] def representativePairs : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := representativeBindingSource, methods := [.literal]
     conclusion := "本项的明列行为及相对应的对象。"
     scopeNote := "仅在外部资格和性质事实已核实的抽象情境核对表示，不推定个案事实。" }, (authorizedPairs [.representativeAbroad])⟩

@[legal_model] def representativePairsMapping : CnLaw.LegalModel.EnumerationMapping representativePairs :=
  { entries := [("驻外全权代表的任免",[(.decideAppointment,.representativeAbroad),(.decideRemoval,.representativeAbroad)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def treatyPairs : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art67p1Item15, methods := [.literal]
     conclusion := "本项的明列行为及相对应的对象。"
     scopeNote := "仅在外部资格和性质事实已核实的抽象情境核对表示，不推定个案事实。" }, (authorizedPairs [.treaty,.agreement])⟩

@[legal_model] def treatyPairsMapping : CnLaw.LegalModel.EnumerationMapping treatyPairs :=
  { entries := [("条约和重要协定的批准和废除",[(.decideRatification,.treaty),(.decideAbrogation,.treaty),(.decideRatification,.agreement),(.decideAbrogation,.agreement)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def rankPairs : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art67p1Item16, methods := [.literal]
     conclusion := "本项的明列行为及相对应的对象。"
     scopeNote := "仅在外部资格和性质事实已核实的抽象情境核对表示，不推定个案事实。" }, (authorizedPairs [.militaryRanks,.diplomaticRanks,.otherSpecialRanks])⟩

@[legal_model] def rankPairsMapping : CnLaw.LegalModel.EnumerationMapping rankPairs :=
  { entries := [("军人和外交人员的衔级制度",[(.prescribeSystem,.militaryRanks),(.prescribeSystem,.diplomaticRanks)]), ("其他专门衔级制度",[(.prescribeSystem,.otherSpecialRanks)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def awardPairs : CnLaw.LegalModel (List (Action × Subject)) :=
  ⟨{ source := source2018Art67p1Item17, methods := [.literal]
     conclusion := "本项的明列行为及相对应的对象。"
     scopeNote := "仅在外部资格和性质事实已核实的抽象情境核对表示，不推定个案事实。" }, (authorizedPairs [.nationalMedal,.nationalHonor])⟩

@[legal_model] def awardPairsMapping : CnLaw.LegalModel.EnumerationMapping awardPairs :=
  { entries := [("规定和决定授予国家的勋章和荣誉称号",[(.prescribeAward,.nationalMedal),(.decideAward,.nationalMedal),(.prescribeAward,.nationalHonor),(.decideAward,.nationalHonor)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def committeeDistinctionConcepts : CnLaw.LegalModel (Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { representativeBinding.reading with supporting := [⟨source2018Art67p1Item15,.relatedProvision,"批准与废除。"⟩,⟨source2018Art67p1Item16,.relatedProvision,"衔级制度。"⟩,⟨source2018Art67p1Item17,.relatedProvision,"规定与决定授予。"⟩] }
    (fun
      | .decideAppointment => [.decide,.appoint]
      | .decideRemoval => [.decide,.remove]
      | .decideRatification => [.decide,.approve]
      | .decideAbrogation => [.decide,.abrogate]
      | .prescribeSystem => [.prescribe]
      | .prescribeAward => [.prescribe,.award]
      | .decideAward => [.decide,.award])


/-! ## 共享动作词项的本条解释
“决定批准”按词义层次保留决定和批准两个成分，不将决定机关与实施批准机关混同。 -/
@[legal_model] def committeeVerbTerms : CnLaw.LegalModel (List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk committeeDistinctionConcepts.reading
    ((actionUniverse.flatMap committeeDistinctionConcepts.expected).eraseDups)

@[legal_model] def committeeVerbMapping : CnLaw.LegalModel.EnumerationMapping committeeVerbTerms :=
  { entries := [("决定",[.decide]), ("任免",[.appoint,.remove]), ("批准",[.approve]),
      ("废除",[.abrogate]), ("规定",[.prescribe]), ("授予",[.award])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第15项仅解释已核对的决定—批准或废除句式；未知其他语句不作法律推断。 -/
@[legal_model] def treatySentencePairs (text : String) : Option (List (Action × Subject)) := do
  let (outerWords, rest) ← CnLaw.Semantics.Shared.ActionVocabulary.leadingWords
    [("决定",["决定"])] text
  let rest ← rest.dropPrefix? "同外国缔结的条约和重要协定的"
  let (suffix, leftover) ← CnLaw.Semantics.Shared.ActionVocabulary.leadingWords
    [("批准和废除",["批准","废除"]), ("批准",["批准"]), ("废除",["废除"])] rest.toString
  guard leftover.isEmpty
  let outer ← outerWords.mapM committeeVerbMapping.decode
  let inner ← suffix.mapM committeeVerbMapping.decode
  let acts ← inner.flatten.mapM (fun verb => actionUniverse.find? (fun a =>
    committeeDistinctionConcepts.expected a == outer.flatten ++ [verb]))
  return ([Subject.treaty,.agreement].flatMap (fun subject => acts.map (fun action => (action,subject))))

@[legal_model] def treatySentenceModel :=
  CnLaw.LegalModel.mk treatyPairs.reading treatySentencePairs

@[norm_projection] def treatyActionProjection : CnLaw.LegalModel.EnumerationProjection treatyPairs :=
  { relation := .authority, paragraphRelations := [.authority], actor := "全国人民代表大会常务委员会"
    prerequisites := [], decode := treatySentencePairs
    variants := [(fun s => s.replace "批准和废除" "批准", some false),
      (fun s => s.replace "决定同外国" "同外国", none)] }

end CnLaw.Semantics.Constitution.CommitteeDistinctions
