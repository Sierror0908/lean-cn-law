import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 任职审查与离任后的诉讼代理、辩护
《中华人民共和国法官法》第12、13、36条和《中华人民共和国检察官法》第12、13、37条。
均为2019年4月23日修订、2019年10月1日施行文本。法源链接见双语映射。
先列两法同文部分的计算，再按法绑定各项、审核机关与原任职机关。
每次审查同一人、同一职位或同一次拟代理或辩护。个案版本适用另核。
-/
namespace CnLaw.Semantics.JudicialOffice
open CnLaw CnLaw.Organization

/-- 两种审查记录不能互换。首字段核实审查职位与材料一致性，次字段仅核有权机关审核确定。 -/
@[legal_model] structure JudgeReview where
  judgeApplication : FactStatus
  supremeCourtConfirmation : FactStatus

@[legal_model] structure ProsecutorReview where
  prosecutorApplication : FactStatus
  supremeProcuratorateConfirmation : FactStatus

/-- 第12条第1款第5项的备选路径，可同时满足多条。 -/
@[legal_model, legal_non_action] inductive Route where
  | lawUndergraduate | advancedLaw | otherWithKnowledge
  deriving DecidableEq

/-- 同一人的学历可有多份。相应学位须与所查路径匹配。 -/
@[legal_model] structure Study where
  regularLawBachelorEducation : FactStatus
  bachelorOrHigher : FactStatus
  regularNonLawUndergraduateOrHigher : FactStatus
  legalMaster : FactStatus
  jurisprudenceMaster : FactStatus
  lawDoctor : FactStatus
  otherCorrespondingDegree : FactStatus
  professionalKnowledge : FactStatus

@[legal_model] def masters (s : Study) := s.legalMaster.or s.jurisprudenceMaster

@[legal_model] def routeMet (s : Study) : Route → FactStatus
  | .lawUndergraduate => s.regularLawBachelorEducation.and s.bachelorOrHigher
  | .advancedLaw => s.regularNonLawUndergraduateOrHigher.and ((masters s).or s.lawDoctor)
  | .otherWithKnowledge => s.regularNonLawUndergraduateOrHigher.and
      (s.otherCorrespondingDegree.and s.professionalKnowledge)

@[legal_auxiliary "对有限备选证据作三值析取，空表无成立项"]
def anyEvidence {α : Type} (xs : List α) (f : α → FactStatus) :=
  (xs.map f).foldr FactStatus.or .negated

/-- 第2款。是否实际实施放宽与有权机关审核确定分开。 -/
@[legal_model] structure LocalPolicy where
  difficulty : FactStatus
  inPeriod : FactStatus
  applied : FactStatus
  undergraduateGraduate : FactStatus

@[legal_model] def localRoute (p : LocalPolicy) (confirmed : FactStatus) :=
  p.difficulty.and (confirmed.and (p.inPeriod.and (p.applied.and p.undergraduateGraduate)))

/-- 已满的法律工作年数。分别核实是否采用硕士和博士放宽，持有学位本身不启动放宽。 -/
@[legal_model] def experience (s : Study) (four three : FactStatus) : Option Nat → FactStatus
  | none => .undetermined
  | some y =>
    (FactStatus.ofBool (decide (5 ≤ y))).or
      ((((masters s).and four).and (FactStatus.ofBool (decide (4 ≤ y)))).or
        ((s.lawDoctor.and three).and (FactStatus.ofBool (decide (3 ≤ y)))))

/-- 第13条第3项的三种记录。 -/
@[legal_model, legal_non_action] inductive ProfessionalBar where
  | lawyerRevocation | notaryRevocation | arbitrationRemoval
  deriving DecidableEq

@[legal_model] structure History where
  criminalPunishment : FactStatus
  expelledFromPublicOffice : FactStatus
  professional : ProfessionalBar → FactStatus
  otherByLaw : FactStatus

@[legal_model] def barred (grounds : List ProfessionalBar) (h : History) :=
  h.criminalPunishment.or (h.expelledFromPublicOffice.or
    ((anyEvidence grounds h.professional).or h.otherByLaw))

@[legal_model] structure Application (R : Type) where
  review : R
  nationality : FactStatus
  constitutionalAndPoliticalSupport : FactStatus
  qualitiesAndConduct : FactStatus
  physicalCapacity : FactStatus
  study : Study
  localPolicy : LocalPolicy
  fourYearApplied : FactStatus
  threeYearApplied : FactStatus
  years : Option Nat
  firstAppointment : FactStatus
  unifiedExamQualification : FactStatus
  history : History

/-- 第12条条件与第13条排除事由合查。只对本法、本职位的一致记录给出结论。 -/
@[legal_model] def assess {R : Type} (scope confirmation : R → FactStatus)
    (routes : List Route) (exclusion : History → FactStatus)
    (a : Application R) : FactStatus :=
  let education := (anyEvidence routes (routeMet a.study)).or
    (localRoute a.localPolicy (confirmation a.review))
  let service := experience a.study a.fourYearApplied a.threeYearApplied a.years
  let exam := a.firstAppointment.not.or a.unifiedExamQualification
  let basic := a.nationality.and (a.constitutionalAndPoliticalSupport.and
    (a.qualitiesAndConduct.and a.physicalCapacity))
  if scope a.review = .established then
    basic.and (education.and (service.and (exam.and (exclusion a.history).not)))
  else .undetermined

/-- 离任及拟任诉讼代理人或辩护人的事实按机关分别核实。 -/
@[legal_model] structure CourtDeparture where
  formerJudge : FactStatus
  formerCourtHandles : FactStatus

@[legal_model] structure ProcuratorateDeparture where
  formerProsecutor : FactStatus
  formerProcuratorateHandles : FactStatus

/-- 限本次以该身份代理或辩护，单有亲属关系不够。 -/
@[legal_model, legal_non_action] inductive Capacity where
  | guardian | closeRelative
  deriving DecidableEq

@[legal_model] structure Engagement (D : Type) where
  departure : D
  agentOrDefender : FactStatus
  lawyerCapacity : FactStatus
  familyCapacity : Capacity → FactStatus
  expelled : FactStatus
  /-- 行为日减本次离任两年期间最后一日，单位为日。未能核定末日则不给差值。 -/
  dayFromEnd : Option Int

@[legal_model] def lawyerBar (lawyer : FactStatus) : Option Int → FactStatus
  | none => lawyer.and .undetermined
  | some d => lawyer.and (.ofBool (decide (d ≤ 0)))

/-- 第二、三款各用自己的例外表。 -/
@[legal_model] def continuing (exceptions : List Capacity) (trigger : FactStatus)
    (role : Capacity → FactStatus) :=
  trigger.and (anyEvidence exceptions role).not

/-- 分款的触发条件可单查。综合判断另核主体和行为，一次代理身份的相互矛盾记录待核。 -/
@[legal_model] def restricted {D : Type} (former original : D → FactStatus)
    (caseRoles dismissalRoles : List Capacity) (e : Engagement D) : FactStatus :=
  let family := anyEvidence caseRoles e.familyCapacity
  let first := lawyerBar e.lawyerCapacity e.dayFromEnd
  let second := continuing caseRoles (original e.departure) e.familyCapacity
  let third := continuing dismissalRoles e.expelled e.familyCapacity
  if (former e.departure).and e.agentOrDefender ≠ .established then .undetermined
  else if e.lawyerCapacity.and family = .established then .undetermined
  else first.or (second.or third)

namespace Judge

@[legal_model] def routes : LegalModel (List Route) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "1.5"
        "具备普通高等学校法学类本科学历并获得学士及以上学位；或者普通高等学校非法学类本科及以上学历并获得法律硕士、法学硕士及以上学位；或者普通高等学校非法学类本科及以上学历，获得其他相应学位，并具有法律专业知识"
     methods := [.literal]
     conclusion := "三路择一，非普通高等学校学历不能单走这些路径。"
     scopeNote := "只核法官通常学历条件，法学博士计入法学硕士以上。" },
   [.lawUndergraduate, .advancedLaw, .otherWithKnowledge]⟩

@[legal_model] def routesMapping : LegalModel.EnumerationMapping routes where
  entries := [("具备普通高等学校法学类本科学历并获得学士及以上学位", [.lawUndergraduate]),
              ("普通高等学校非法学类本科及以上学历并获得法律硕士、法学硕士及以上学位", [.advancedLaw]),
              ("普通高等学校非法学类本科及以上学历，获得其他相应学位，并具有法律专业知识", [.otherWithKnowledge])]

@[legal_model] def professionalBars : LegalModel (List ProfessionalBar) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 13 "1.3"
        "被吊销律师、公证员执业证书或者被仲裁委员会除名的"
     methods := [.literal]
     conclusion := "吊销及执业证书共同修饰律师和公证员，仲裁委员会除名独立。"
     scopeNote := "限法官任职禁止第三项。" },
   [.lawyerRevocation, .notaryRevocation, .arbitrationRemoval]⟩

@[legal_model] def professionalBarsMapping : LegalModel.EnumerationMapping professionalBars where
  entries := [("被吊销律师", [.lawyerRevocation]),
              ("公证员执业证书", [.notaryRevocation]),
              ("被仲裁委员会除名的", [.arbitrationRemoval])]

@[legal_model] def exclusion : LegalModel (History → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 13 "1"
        "下列人员不得担任法官："
     methods := [.literal]
     supporting := [
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 13 "1.1"
        "（一）因犯罪受过刑事处罚的；", .relatedProvision, "犯罪受刑事处罚。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 13 "1.2"
        "（二）被开除公职的；", .relatedProvision, "开除公职。"⟩,
       ⟨professionalBars.reading.source, .relatedProvision, "三种职业记录。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 13 "1.4"
        "（四）有法律规定的其他情形的。", .relatedProvision, "其他情形须有法律规定。"⟩]
     conclusion := "四项独立阻却，排除全部须逐项查否。"
     scopeNote := "只判断第13条对拟任法官的阻却。"
     externalFacts := ["各项记录及其他法律依据。"] },
   barred professionalBars.expected⟩

@[legal_model] def entry : LegalModel (Application JudgeReview → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "1"
        "担任法官必须具备下列条件："
     methods := [.literal, .systematic]
     supporting := [
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "1.1"
        "（一）具有中华人民共和国国籍；", .relatedProvision, "国籍。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "1.2"
        "（二）拥护中华人民共和国宪法，拥护中国共产党领导和社会主义制度；", .relatedProvision, "拥护要求。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "1.3"
        "（三）具有良好的政治、业务素质和道德品行；", .relatedProvision, "素质和品行。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "1.4"
        "（四）具有正常履行职责的身体条件；", .relatedProvision, "身体条件。"⟩,
       ⟨routes.reading.source, .relatedProvision, "一般学历。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "1.6"
        "（六）从事法律工作满五年。其中获得法律硕士、法学硕士学位，或者获得法学博士学位的，从事法律工作的年限可以分别放宽至四年、三年；", .relatedProvision, "年限与分别放宽。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "1.7"
        "（七）初任法官应当通过国家统一法律职业资格考试取得法律职业资格。", .relatedProvision, "初任资格。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 12 "2"
        "适用前款第五项规定的学历条件确有困难的地方，经最高人民法院审核确定，在一定期限内，可以将担任法官的学历条件放宽为高等学校本科毕业。", .relatedProvision, "地区学历放宽。"⟩,
       ⟨exclusion.reading.source, .relatedProvision, "禁止任职。"⟩]
     conclusion := "第1款各项并查，初任才要求统考取得资格。最高人民法院审核确定的限时学历放宽不减年限。"
     scopeNote := "仅核法官任职必要条件，不推断获任命。"
     externalFacts := ["各项事实、同一地区适用期、放宽是否实施及完整法律工作年数。"] },
   assess JudgeReview.judgeApplication
     JudgeReview.supremeCourtConfirmation routes.expected exclusion.expected⟩

@[legal_model] def caseRoles : LegalModel (List Capacity) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 36 "2"
        "监护人或者近亲属"
     methods := [.literal]
     conclusion := "任一身份实际用于本次代理或辩护即可。"
     scopeNote := "限原任职法院办理的案件。" },
   [.guardian, .closeRelative]⟩

@[legal_model] def caseRolesMapping : LegalModel.EnumerationMapping caseRoles where
  entries := [("监护人", [.guardian]),
              ("近亲属", [.closeRelative])]

@[legal_model] def dismissalRoles : LegalModel (List Capacity) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 36 "3"
        "监护人或者近亲属"
     methods := [.literal]
     conclusion := "任一身份实际用于本次代理或辩护即可。"
     scopeNote := "限法官被开除后的第三款判断。" },
   [.guardian, .closeRelative]⟩

@[legal_model] def dismissalRolesMapping : LegalModel.EnumerationMapping dismissalRoles where
  entries := [("监护人", [.guardian]),
              ("近亲属", [.closeRelative])]

@[legal_model] def restriction : LegalModel (Engagement CourtDeparture → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 36 "1"
        "法官从人民法院离任后两年内，不得以律师身份担任诉讼代理人或者辩护人。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 36 "2"
        "法官从人民法院离任后，不得担任原任职法院办理案件的诉讼代理人或者辩护人，但是作为当事人的监护人或者近亲属代理诉讼或者进行辩护的除外。", .relatedProvision, "原任职法院办理的案件。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_026", "2019-10-01"⟩ 36 "3"
        "法官被开除后，不得担任诉讼代理人或者辩护人，但是作为当事人的监护人或者近亲属代理诉讼或者进行辩护的除外。", .relatedProvision, "开除后不限案件。"⟩]
     conclusion := "第一款限律师身份，后两款无两年上限，各自适用身份例外。"
     scopeNote := "仅核离任法官的本条禁止，不判断律师执业许可或处罚。"
     assumptions := ["两年内含已核定的期间末日。对同一次代理或辩护，身份记录互相冲突时综合判断待核。"]
     externalFacts := ["离任、案件归属、开除、实际代理或辩护身份及相对末日的日差。"] },
   restricted CourtDeparture.formerJudge
     CourtDeparture.formerCourtHandles caseRoles.expected dismissalRoles.expected⟩

end Judge

namespace Prosecutor

@[legal_model] def routes : LegalModel (List Route) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "1.5"
        "具备普通高等学校法学类本科学历并获得学士及以上学位；或者普通高等学校非法学类本科及以上学历并获得法律硕士、法学硕士及以上学位；或者普通高等学校非法学类本科及以上学历，获得其他相应学位，并具有法律专业知识"
     methods := [.literal]
     conclusion := "三路择一，非普通高等学校学历不能单走这些路径。"
     scopeNote := "只核检察官通常学历条件，法学博士计入法学硕士以上。" },
   [.lawUndergraduate, .advancedLaw, .otherWithKnowledge]⟩

@[legal_model] def routesMapping : LegalModel.EnumerationMapping routes where
  entries := [("具备普通高等学校法学类本科学历并获得学士及以上学位", [.lawUndergraduate]),
              ("普通高等学校非法学类本科及以上学历并获得法律硕士、法学硕士及以上学位", [.advancedLaw]),
              ("普通高等学校非法学类本科及以上学历，获得其他相应学位，并具有法律专业知识", [.otherWithKnowledge])]

@[legal_model] def professionalBars : LegalModel (List ProfessionalBar) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 13 "1.3"
        "被吊销律师、公证员执业证书或者被仲裁委员会除名的"
     methods := [.literal]
     conclusion := "吊销及执业证书共同修饰律师和公证员，仲裁委员会除名独立。"
     scopeNote := "限检察官任职禁止第三项。" },
   [.lawyerRevocation, .notaryRevocation, .arbitrationRemoval]⟩

@[legal_model] def professionalBarsMapping : LegalModel.EnumerationMapping professionalBars where
  entries := [("被吊销律师", [.lawyerRevocation]),
              ("公证员执业证书", [.notaryRevocation]),
              ("被仲裁委员会除名的", [.arbitrationRemoval])]

@[legal_model] def exclusion : LegalModel (History → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 13 "1"
        "下列人员不得担任检察官："
     methods := [.literal]
     supporting := [
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 13 "1.1"
        "（一）因犯罪受过刑事处罚的；", .relatedProvision, "犯罪受刑事处罚。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 13 "1.2"
        "（二）被开除公职的；", .relatedProvision, "开除公职。"⟩,
       ⟨professionalBars.reading.source, .relatedProvision, "三种职业记录。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 13 "1.4"
        "（四）有法律规定的其他情形的。", .relatedProvision, "其他情形须有法律规定。"⟩]
     conclusion := "四项独立阻却，排除全部须逐项查否。"
     scopeNote := "只判断第13条对拟任检察官的阻却。"
     externalFacts := ["各项记录及其他法律依据。"] },
   barred professionalBars.expected⟩

@[legal_model] def entry : LegalModel (Application ProsecutorReview → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "1"
        "担任检察官必须具备下列条件："
     methods := [.literal, .systematic]
     supporting := [
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "1.1"
        "（一）具有中华人民共和国国籍；", .relatedProvision, "国籍。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "1.2"
        "（二）拥护中华人民共和国宪法，拥护中国共产党领导和社会主义制度；", .relatedProvision, "拥护要求。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "1.3"
        "（三）具有良好的政治、业务素质和道德品行；", .relatedProvision, "素质和品行。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "1.4"
        "（四）具有正常履行职责的身体条件；", .relatedProvision, "身体条件。"⟩,
       ⟨routes.reading.source, .relatedProvision, "一般学历。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "1.6"
        "（六）从事法律工作满五年。其中获得法律硕士、法学硕士学位，或者获得法学博士学位的，从事法律工作的年限可以分别放宽至四年、三年；", .relatedProvision, "年限与分别放宽。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "1.7"
        "（七）初任检察官应当通过国家统一法律职业资格考试取得法律职业资格。", .relatedProvision, "初任资格。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 12 "2"
        "适用前款第五项规定的学历条件确有困难的地方，经最高人民检察院审核确定，在一定期限内，可以将担任检察官的学历条件放宽为高等学校本科毕业。", .relatedProvision, "地区学历放宽。"⟩,
       ⟨exclusion.reading.source, .relatedProvision, "禁止任职。"⟩]
     conclusion := "第1款各项并查，初任才要求统考取得资格。最高人民检察院审核确定的限时学历放宽不减年限。"
     scopeNote := "仅核检察官任职必要条件，不推断获任命。"
     externalFacts := ["各项事实、同一地区适用期、放宽是否实施及完整法律工作年数。"] },
   assess ProsecutorReview.prosecutorApplication
     ProsecutorReview.supremeProcuratorateConfirmation routes.expected exclusion.expected⟩

@[legal_model] def caseRoles : LegalModel (List Capacity) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 37 "2"
        "监护人或者近亲属"
     methods := [.literal]
     conclusion := "任一身份实际用于本次代理或辩护即可。"
     scopeNote := "限原任职检察院办理的案件。" },
   [.guardian, .closeRelative]⟩

@[legal_model] def caseRolesMapping : LegalModel.EnumerationMapping caseRoles where
  entries := [("监护人", [.guardian]),
              ("近亲属", [.closeRelative])]

@[legal_model] def dismissalRoles : LegalModel (List Capacity) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 37 "3"
        "监护人或者近亲属"
     methods := [.literal]
     conclusion := "任一身份实际用于本次代理或辩护即可。"
     scopeNote := "限检察官被开除后的第三款判断。" },
   [.guardian, .closeRelative]⟩

@[legal_model] def dismissalRolesMapping : LegalModel.EnumerationMapping dismissalRoles where
  entries := [("监护人", [.guardian]),
              ("近亲属", [.closeRelative])]

@[legal_model] def restriction : LegalModel (Engagement ProcuratorateDeparture → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 37 "1"
        "检察官从人民检察院离任后两年内，不得以律师身份担任诉讼代理人或者辩护人。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 37 "2"
        "检察官从人民检察院离任后，不得担任原任职检察院办理案件的诉讼代理人或者辩护人，但是作为当事人的监护人或者近亲属代理诉讼或者进行辩护的除外。", .relatedProvision, "原任职检察院办理的案件。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_02_027", "2019-10-01"⟩ 37 "3"
        "检察官被开除后，不得担任诉讼代理人或者辩护人，但是作为当事人的监护人或者近亲属代理诉讼或者进行辩护的除外。", .relatedProvision, "开除后不限案件。"⟩]
     conclusion := "第一款限律师身份，后两款无两年上限，各自适用身份例外。"
     scopeNote := "仅核离任检察官的本条禁止，不判断律师执业许可或处罚。"
     assumptions := ["两年内含已核定的期间末日。对同一次代理或辩护，身份记录互相冲突时综合判断待核。"]
     externalFacts := ["离任、案件归属、开除、实际代理或辩护身份及相对末日的日差。"] },
   restricted ProcuratorateDeparture.formerProsecutor
     ProcuratorateDeparture.formerProcuratorateHandles caseRoles.expected dismissalRoles.expected⟩

end Prosecutor

@[legal_auxiliary "三值析取成立的逻辑展开"]
private theorem orYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的逻辑展开"]
private theorem notYes (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取的零元"]
private theorem andNo (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl

@[legal_auxiliary "三值析取的左单位元"]
private theorem noOr (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl

/-- 三条常规路径。其他相应学位不能省去法律专业知识。 -/
theorem ordinary_routes (s : Study) :
    anyEvidence Judge.routes.expected (routeMet s) = .established ↔
      (s.regularLawBachelorEducation = .established ∧ s.bachelorOrHigher = .established) ∨
      (s.regularNonLawUndergraduateOrHigher = .established ∧
        ((s.legalMaster = .established ∨ s.jurisprudenceMaster = .established) ∨
          s.lawDoctor = .established)) ∨
      (s.regularNonLawUndergraduateOrHigher = .established ∧
        s.otherCorrespondingDegree = .established ∧ s.professionalKnowledge = .established) := by
  simp [anyEvidence, Judge.routes, routeMet, masters, orYes, FactStatus.and_eq_established_iff]

/-- 所有完整年数的分段，包括2、3、4、5、6年。4年时仍可走已采用的博士路径。 -/
theorem experience_bands (s : Study) (four three : FactStatus) (y : Nat) :
    experience s four three (some y) =
      if y < 3 then .negated
      else if y = 3 then s.lawDoctor.and three
      else if y = 4 then ((masters s).and four).or (s.lawDoctor.and three)
      else .established := by
  by_cases h : y < 3
  · have a : ¬ 5 ≤ y := by omega
    have b : ¬ 4 ≤ y := by omega
    simp [experience, h, a, b, Nat.not_le.mpr h, FactStatus.ofBool, andNo, noOr]
  by_cases h3 : y = 3
  · subst y
    simp [experience, FactStatus.ofBool, FactStatus.and_established, andNo, noOr]
  by_cases h4 : y = 4
  · subst y
    simp [experience, FactStatus.ofBool, FactStatus.and_established, noOr]
  have h5 : 5 ≤ y := by omega
  simp [experience, h, h3, h4, h5, FactStatus.ofBool, FactStatus.or]

theorem unknown_years (s : Study) (four three : FactStatus) :
    experience s four three none = .undetermined := by rfl

/-- 一项职业记录未核、其余均否时，不推定能任职。 -/
theorem pending_record (x : FactStatus) :
    Prosecutor.exclusion.expected
      ⟨.negated, .negated, fun g => if g = .notaryRevocation then x else .negated, .negated⟩ = x := by
  cases x <;> decide

namespace Judge

/-- 四类均须排除，吊销两种证书与仲裁委员会除名分别审查。 -/
theorem clear_history (h : History) :
    exclusion.expected h = .negated ↔
      h.criminalPunishment = .negated ∧ h.expelledFromPublicOffice = .negated ∧
      (h.professional .lawyerRevocation = .negated ∧
       h.professional .notaryRevocation = .negated ∧
       h.professional .arbitrationRemoval = .negated) ∧ h.otherByLaw = .negated := by
  simp [exclusion, barred, professionalBars, anyEvidence, FactStatus.or_eq_negated_iff]

/-- 把学历和年限放宽放回全部必要条件中核验。 -/
theorem entry_iff (a : Application JudgeReview) :
    entry.expected a = .established ↔
      a.review.judgeApplication = .established ∧
      a.nationality = .established ∧ a.constitutionalAndPoliticalSupport = .established ∧
      a.qualitiesAndConduct = .established ∧ a.physicalCapacity = .established ∧
      (anyEvidence routes.expected (routeMet a.study) = .established ∨
        (a.localPolicy.difficulty = .established ∧
         a.review.supremeCourtConfirmation = .established ∧
         a.localPolicy.inPeriod = .established ∧ a.localPolicy.applied = .established ∧
         a.localPolicy.undergraduateGraduate = .established)) ∧
      experience a.study a.fourYearApplied a.threeYearApplied a.years = .established ∧
      (a.firstAppointment = .negated ∨ a.unifiedExamQualification = .established) ∧
      exclusion.expected a.history = .negated := by
  by_cases hs : a.review.judgeApplication = .established <;>
    simp [entry, assess, hs, localRoute, and_assoc, FactStatus.and_eq_established_iff, orYes, notYes]

/-- 主体或行为未确认时，不从其他条件推出准许或禁止。 -/
theorem scope_required (e : Engagement CourtDeparture)
    (h : e.departure.formerJudge ≠ .established ∨ e.agentOrDefender ≠ .established) :
    restriction.expected e = .undetermined := by
  have hn : ¬ (e.departure.formerJudge = .established ∧ e.agentOrDefender = .established) := by
    exact fun p => h.elim (· p.1) (· p.2)
  simp [restriction, restricted, FactStatus.and_eq_established_iff, hn]

/-- 非律师身份时与经过多久无关，只看案件、开除和本次实际身份。 -/
theorem continuing_iff (e : Engagement CourtDeparture)
    (hf : e.departure.formerJudge = .established) (ha : e.agentOrDefender = .established)
    (hl : e.lawyerCapacity = .negated) :
    restriction.expected e = .established ↔
      (e.departure.formerCourtHandles = .established ∨ e.expelled = .established) ∧
      e.familyCapacity .guardian = .negated ∧ e.familyCapacity .closeRelative = .negated := by
  cases hd : e.dayFromEnd <;>
    simp [restriction, restricted, hf, ha, hl, hd, lawyerBar, continuing, caseRoles,
      dismissalRoles, anyEvidence, orYes, notYes, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_negated_iff, ← or_and_right]

-- 同文条款容易串法。独立检查主引、逐项依据及两处身份例外的位置。
example :
    let readings := [entry.reading, exclusion.reading, restriction.reading,
      caseRoles.reading, dismissalRoles.reading]
    let positions := readings.flatMap fun r =>
      (r.source :: r.supporting.map (·.source)).map (·.provision)
    positions = ([(12, "1"), (12, "1.1"), (12, "1.2"), (12, "1.3"), (12, "1.4"),
      (12, "1.5"), (12, "1.6"), (12, "1.7"), (12, "2"), (13, "1"), (13, "1"),
      (13, "1.1"), (13, "1.2"), (13, "1.3"), (13, "1.4"),
      (36, "1"), (36, "2"), (36, "3"), (36, "2"), (36, "3")] : List (ArticleId × String)).map
        (fun p => ⟨.registered "cn_02_026", "2019-10-01", p.1, p.2⟩) := by rfl

end Judge

namespace Prosecutor

/-- 四类均须排除，吊销两种证书与仲裁委员会除名分别审查。 -/
theorem clear_history (h : History) :
    exclusion.expected h = .negated ↔
      h.criminalPunishment = .negated ∧ h.expelledFromPublicOffice = .negated ∧
      (h.professional .lawyerRevocation = .negated ∧
       h.professional .notaryRevocation = .negated ∧
       h.professional .arbitrationRemoval = .negated) ∧ h.otherByLaw = .negated := by
  simp [exclusion, barred, professionalBars, anyEvidence, FactStatus.or_eq_negated_iff]

/-- 把学历和年限放宽放回全部必要条件中核验。 -/
theorem entry_iff (a : Application ProsecutorReview) :
    entry.expected a = .established ↔
      a.review.prosecutorApplication = .established ∧
      a.nationality = .established ∧ a.constitutionalAndPoliticalSupport = .established ∧
      a.qualitiesAndConduct = .established ∧ a.physicalCapacity = .established ∧
      (anyEvidence routes.expected (routeMet a.study) = .established ∨
        (a.localPolicy.difficulty = .established ∧
         a.review.supremeProcuratorateConfirmation = .established ∧
         a.localPolicy.inPeriod = .established ∧ a.localPolicy.applied = .established ∧
         a.localPolicy.undergraduateGraduate = .established)) ∧
      experience a.study a.fourYearApplied a.threeYearApplied a.years = .established ∧
      (a.firstAppointment = .negated ∨ a.unifiedExamQualification = .established) ∧
      exclusion.expected a.history = .negated := by
  by_cases hs : a.review.prosecutorApplication = .established <;>
    simp [entry, assess, hs, localRoute, and_assoc, FactStatus.and_eq_established_iff, orYes, notYes]

/-- 主体或行为未确认时，不从其他条件推出准许或禁止。 -/
theorem scope_required (e : Engagement ProcuratorateDeparture)
    (h : e.departure.formerProsecutor ≠ .established ∨ e.agentOrDefender ≠ .established) :
    restriction.expected e = .undetermined := by
  have hn : ¬ (e.departure.formerProsecutor = .established ∧ e.agentOrDefender = .established) := by
    exact fun p => h.elim (· p.1) (· p.2)
  simp [restriction, restricted, FactStatus.and_eq_established_iff, hn]

/-- 非律师身份时与经过多久无关，只看案件、开除和本次实际身份。 -/
theorem continuing_iff (e : Engagement ProcuratorateDeparture)
    (hf : e.departure.formerProsecutor = .established) (ha : e.agentOrDefender = .established)
    (hl : e.lawyerCapacity = .negated) :
    restriction.expected e = .established ↔
      (e.departure.formerProcuratorateHandles = .established ∨ e.expelled = .established) ∧
      e.familyCapacity .guardian = .negated ∧ e.familyCapacity .closeRelative = .negated := by
  cases hd : e.dayFromEnd <;>
    simp [restriction, restricted, hf, ha, hl, hd, lawyerBar, continuing, caseRoles,
      dismissalRoles, anyEvidence, orYes, notYes, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_negated_iff, ← or_and_right]

-- 同文条款容易串法。独立检查主引、逐项依据及两处身份例外的位置。
example :
    let readings := [entry.reading, exclusion.reading, restriction.reading,
      caseRoles.reading, dismissalRoles.reading]
    let positions := readings.flatMap fun r =>
      (r.source :: r.supporting.map (·.source)).map (·.provision)
    positions = ([(12, "1"), (12, "1.1"), (12, "1.2"), (12, "1.3"), (12, "1.4"),
      (12, "1.5"), (12, "1.6"), (12, "1.7"), (12, "2"), (13, "1"), (13, "1"),
      (13, "1.1"), (13, "1.2"), (13, "1.3"), (13, "1.4"),
      (37, "1"), (37, "2"), (37, "3"), (37, "2"), (37, "3")] : List (ArticleId × String)).map
        (fun p => ⟨.registered "cn_02_027", "2019-10-01", p.1, p.2⟩) := by rfl

end Prosecutor

/-- 只有原机关案件和开除两款明列例外。第一款单查，末日前一日和末日均在内。 -/
theorem window_edges (l : FactStatus) :
    lawyerBar l (some (-1)) = l ∧ lawyerBar l (some 0) = l ∧
    lawyerBar l (some 1) = .negated ∧ lawyerBar l none = l.and .undetermined := by
  cases l <;> decide

/-- 第一款按全部日差刻画，未核末日不当成届满。 -/
theorem window_iff (l : FactStatus) (d : Int) :
    lawyerBar l (some d) = .established ↔ l = .established ∧ d ≤ 0 := by
  by_cases h : d ≤ 0 <;> simp [lawyerBar, h, FactStatus.ofBool, FactStatus.and_eq_established_iff]

/-- 原法院案件已确认、例外身份待核时，即使两年已过也不能径行排除限制。 -/
theorem judge_pending_exception (d : Int) (x : FactStatus) :
    Judge.restriction.expected
      ⟨⟨.established, .established⟩, .established, .negated,
        fun c => if c = .guardian then .undetermined else .negated, x, some d⟩ =
      .undetermined := by
  cases x <;> rfl

/-- 离任检察官以监护人或近亲属身份代理，第二、三款均排除，末日无需查清。 -/
theorem prosecutor_family (d : Option Int) (c x : FactStatus) (role : Capacity) :
    Prosecutor.restriction.expected
      ⟨⟨.established, c⟩, .established, .negated,
        fun k => if k = role then .established else .negated, x, d⟩ = .negated := by
  cases d <;> cases role <;> simp [Prosecutor.restriction, restricted, continuing,
    Prosecutor.caseRoles, Prosecutor.dismissalRoles, anyEvidence, lawyerBar, andNo,
    FactStatus.not, FactStatus.or] <;> rfl

/-- 无后两款事由时，律师代理的两年末日未核，综合判断也未定。 -/
theorem pending_end (c : Capacity → FactStatus) :
    Judge.restriction.expected
      ⟨⟨.established, .negated⟩, .established, .established, c, .negated, none⟩ =
      .undetermined := by
  simp [Judge.restriction, restricted]
  intro _ _
  rfl

/-- 同一次代理的身份材料相互矛盾时，第一款的条件判断与综合判断须区分。 -/
theorem conflicting_capacity (d : Int) (hd : d ≤ 0) (x : FactStatus) :
    lawyerBar .established (some d) = .established ∧
    Prosecutor.restriction.expected
      ⟨⟨.established, x⟩, .established, .established, fun _ => .established, x, some d⟩ =
      .undetermined := by
  exact ⟨(window_iff _ _).mpr ⟨rfl, hd⟩, rfl⟩

-- 同一申请只改变有权机关审核证据、是否采用四年放宽和初任资格。
example :
    let a : Application ProsecutorReview :=
      ⟨⟨.established, .established⟩, .established, .established, .established, .established,
       ⟨.negated, .established, .negated, .established, .negated, .negated, .negated, .negated⟩,
       ⟨.established, .established, .established, .established⟩,
       .established, .negated, some 4, .established, .established,
       ⟨.negated, .negated, fun _ => .negated, .negated⟩⟩
    Prosecutor.entry.expected a = .established ∧
    Prosecutor.entry.expected {a with review := ⟨.established, .undetermined⟩} = .undetermined ∧
    Prosecutor.entry.expected {a with fourYearApplied := .negated} = .negated ∧
    Prosecutor.entry.expected {a with unifiedExamQualification := .negated} = .negated := by decide

-- 末日后原检察院案件仍受限，即使没有被开除。
example :
    let e : Engagement ProcuratorateDeparture :=
      ⟨⟨.established, .negated⟩, .established, .established, fun _ => .negated, .negated, some 0⟩
    Prosecutor.restriction.expected e = .established ∧
    Prosecutor.restriction.expected {e with dayFromEnd := some 1} = .negated ∧
    Prosecutor.restriction.expected {e with departure := ⟨.established, .established⟩, dayFromEnd := some 1} = .established := by decide

end CnLaw.Semantics.JudicialOffice
