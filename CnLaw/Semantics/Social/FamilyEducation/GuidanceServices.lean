import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第22、23、27、28、30、32、33、35条 · 家庭教育实施、指导队伍机构与登记福利指导

2021年10月23日通过，2022年1月1日起施行文本（版本键
2022-01-01），全法共55条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Social.S028）。
主干既有登记第19至21、29、31、34、36、42、43、
48至52条不触碰；本专题接续其未覆盖的第22、23、
27、28、30、32、33、35条。第55条施行条款按仓库
统一效力事件机制处理，本专题不另写本地日期比较，
待共享效力事件登记覆盖 cn_06_028 后绑定，故不在
本专题范围内。

本专题只核上述八条：第22条合理安排时间、避免
加重学习负担与预防沉迷网络；第23条禁止歧视、
家庭暴力与胁迫引诱教唆纵容利用未成年人从事
违法违规或者违反社会公德活动；第27条指导服务
专业队伍、专业人员培养与鼓励社会工作者、志愿者
参与；第28条确定家庭教育指导机构许可与指导
机构职责；第30条留守与困境未成年人家庭建档
立卡、关爱服务与针对性服务；第32条婚姻登记和
收养登记机构宣传知识与提供指导；第33条儿童
福利机构、未成年人救助保护机构提供指导；第35条
妇女联合会宣传普及、实践活动与指导服务。每项
均以主体类别为独立入参门控，并列主体、行为与
处置逐项独立入参；合取与析取为强克莱尼语义，
任一析取分支确立时析取即确立，未定只在可能
影响结果时传播、不塌陷为否定、也不污染无关
结论。或者关系不建模为同时必然发生，可以系
裁量许可、不建模为必然；第28条第1款只核该
许可的行使记录、不核权限本身，未确定机构或者
条件未齐不能反推县级以上地方人民政府无权
确定。各款 characterization 为完整四元组等式，
gates 为整向量混合对照。结论字段依次为第一至
第四项义务、许可、禁止或者触发状态；否定只
表示本条该项未触发，不表示其他条文无相应义务
或者许可，见各模型范围说明。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.GuidanceServices
open CnLaw CnLaw.Organization

/-- 家庭教育实施、指导队伍机构与登记福利指导结论：第一至第四项义务、许可、禁止或者触发状态。 -/
@[legal_model] structure FamilyEducationGuidanceOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article22 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 22, "1"⟩, "未成年人的父母或者其他监护人应当合理安排未成年人学习、休息、娱乐和体育锻炼的时间，避免加重未成年人学习负担，预防未成年人沉迷网络。"⟩
     methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人应当合理安排未成年人学习、休息、娱乐和体育锻炼的时间，避免加重未成年人学习负担，预防未成年人沉迷网络。"
     scopeNote := "只核第22条：第一项为主体与合理安排时间、避免加重学习负担、预防沉迷网络的合取，第二项为主体与合理安排时间的合取，第三项为主体与避免加重学习负担的合取，第四项为主体与预防沉迷网络的合取；学习、休息、娱乐和体育锻炼四类时间安排的合理性认定为外部事实，不逐类虚构配比。"
     externalFacts := ["主体是否为未成年人的父母或者其他监护人", "是否合理安排未成年人学习、休息、娱乐和体育锻炼的时间", "是否避免加重未成年人学习负担", "是否预防未成年人沉迷网络"] },
   fun subject arrangeTime avoidBurden preventAddiction => ⟨(((subject.and arrangeTime).and avoidBurden).and preventAddiction), (subject.and arrangeTime), (subject.and avoidBurden), (subject.and preventAddiction)⟩⟩


theorem article22_established :
    article22.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article22.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article22.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article22_gates :
    article22.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article22.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article22.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article22.expected .established .established .negated .established = ⟨.negated, .established, .negated, .established⟩ ∧
    article22.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article22.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article22.expected .established .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article22.expected .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article22_characterization (subject : FactStatus) (arrangeTime : FactStatus) (avoidBurden : FactStatus) (preventAddiction : FactStatus) :
    article22.expected subject arrangeTime avoidBurden preventAddiction = ⟨(((subject.and arrangeTime).and avoidBurden).and preventAddiction), (subject.and arrangeTime), (subject.and avoidBurden), (subject.and preventAddiction)⟩ :=
  rfl

@[legal_model] def article23 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 23, "1"⟩, "未成年人的父母或者其他监护人不得因性别、身体状况、智力等歧视未成年人，不得实施家庭暴力，不得胁迫、引诱、教唆、纵容、利用未成年人从事违反法律法规和社会公德的活动。"⟩
     methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人不得因性别、身体状况、智力等歧视未成年人，不得实施家庭暴力，不得胁迫、引诱、教唆、纵容、利用未成年人从事违反法律法规和社会公德的活动。"
     scopeNote := "只核第23条禁止触发：第一项为主体与歧视、家庭暴力、或者胁迫引诱教唆纵容利用未成年人从事违反法律法规和社会公德活动任一情形的合取，第二项为主体与歧视的合取，第三项为主体与家庭暴力的合取，第四项为主体与五种不当利用方式任一及活动违法违规或者违反社会公德的合取；歧视事由等字开放列举不穷尽，五种方式并列独立入参。"
     externalFacts := ["主体是否为未成年人的父母或者其他监护人", "是否因性别、身体状况、智力等歧视未成年人", "是否实施家庭暴力", "是否胁迫未成年人", "是否引诱未成年人", "是否教唆未成年人", "是否纵容未成年人", "是否利用未成年人", "相关活动是否违反法律法规或者社会公德"] },
   fun subject discrimination domesticViolence coerce induce abet connive exploit unlawfulActivity => ⟨(subject.and ((discrimination.or domesticViolence).or (((((coerce.or induce).or abet).or connive).or exploit).and unlawfulActivity))), (subject.and discrimination), (subject.and domesticViolence), (subject.and (((((coerce.or induce).or abet).or connive).or exploit).and unlawfulActivity))⟩⟩


theorem article23_established :
    article23.expected .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article23.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article23.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article23_gates :
    article23.expected .negated .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article23.expected .undetermined .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article23.expected .established .negated .established .established .established .established .established .established .established = ⟨.established, .negated, .established, .established⟩ ∧
    article23.expected .established .established .established .established .negated .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article23.expected .established .established .established .established .established .established .established .established .negated = ⟨.established, .established, .established, .negated⟩ ∧
    article23.expected .established .established .established .established .established .established .established .established .undetermined = ⟨.established, .established, .established, .undetermined⟩ ∧
    article23.expected .established .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article23.expected .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article23.expected .established .negated .established .negated .negated .negated .negated .negated .undetermined = ⟨.established, .negated, .established, .negated⟩ ∧
    article23.expected .established .negated .negated .negated .negated .established .negated .negated .undetermined = ⟨.undetermined, .negated, .negated, .undetermined⟩ := by
  decide

theorem article23_characterization (subject : FactStatus) (discrimination : FactStatus) (domesticViolence : FactStatus) (coerce : FactStatus) (induce : FactStatus) (abet : FactStatus) (connive : FactStatus) (exploit : FactStatus) (unlawfulActivity : FactStatus) :
    article23.expected subject discrimination domesticViolence coerce induce abet connive exploit unlawfulActivity = ⟨(subject.and ((discrimination.or domesticViolence).or (((((coerce.or induce).or abet).or connive).or exploit).and unlawfulActivity))), (subject.and discrimination), (subject.and domesticViolence), (subject.and (((((coerce.or induce).or abet).or connive).or exploit).and unlawfulActivity))⟩ :=
  rfl

@[legal_model] def article27 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 27, "1"⟩, "县级以上地方人民政府及有关部门组织建立家庭教育指导服务专业队伍，加强对专业人员的培养，鼓励社会工作者、志愿者参与家庭教育指导服务工作。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府及有关部门组织建立家庭教育指导服务专业队伍，加强对专业人员的培养，鼓励社会工作者、志愿者参与家庭教育指导服务工作。"
     scopeNote := "只核第27条：第一项为主体与组织建立专业队伍、加强专业人员培养、鼓励社会工作者参与、鼓励志愿者参与的合取，第二项为主体与组织建立专业队伍的合取，第三项为主体与加强培养的合取，第四项为主体与鼓励社会工作者或者志愿者参与的合取；社会工作者与志愿者并列独立入参。"
     externalFacts := ["主体是否为县级以上地方人民政府或者有关部门", "是否组织建立家庭教育指导服务专业队伍", "是否加强对专业人员的培养", "是否鼓励社会工作者参与家庭教育指导服务工作", "是否鼓励志愿者参与家庭教育指导服务工作"] },
   fun subject organizeTeam trainProfessionals encourageSocialWorkers encourageVolunteers => ⟨((((subject.and organizeTeam).and trainProfessionals).and encourageSocialWorkers).and encourageVolunteers), (subject.and organizeTeam), (subject.and trainProfessionals), (subject.and (encourageSocialWorkers.or encourageVolunteers))⟩⟩


theorem article27_established :
    article27.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article27.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article27.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article27_gates :
    article27.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article27.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article27.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article27.expected .established .established .negated .established .established = ⟨.negated, .established, .negated, .established⟩ ∧
    article27.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .established⟩ ∧
    article27.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .established⟩ ∧
    article27.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article27.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article27_characterization (subject : FactStatus) (organizeTeam : FactStatus) (trainProfessionals : FactStatus) (encourageSocialWorkers : FactStatus) (encourageVolunteers : FactStatus) :
    article27.expected subject organizeTeam trainProfessionals encourageSocialWorkers encourageVolunteers = ⟨((((subject.and organizeTeam).and trainProfessionals).and encourageSocialWorkers).and encourageVolunteers), (subject.and organizeTeam), (subject.and trainProfessionals), (subject.and (encourageSocialWorkers.or encourageVolunteers))⟩ :=
  rfl

@[legal_model] def article28Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 28, "1"⟩, "县级以上地方人民政府可以结合当地实际情况和需要，通过多种途径和方式确定家庭教育指导机构。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府可以结合当地实际情况和需要，通过多种途径和方式确定家庭教育指导机构。"
     scopeNote := "只核第28条第1款裁量许可的行使记录、不核权限本身：第一项为主体与结合当地实际情况、结合当地需要、通过多种途径和方式确定指导机构的合取，第二项为主体与结合实际情况和需要的合取，第三项为主体与通过多种途径和方式确定指导机构的合取，第四项为主体本身；可以系裁量许可，不建模为必然确定机构，权限由本条直接授予适格县级以上地方人民政府，任一行动未实施或者未定致合取否定或者未定只说明行使未齐或者未定，不能反推无权确定机构。"
     externalFacts := ["主体是否为县级以上地方人民政府", "是否结合当地实际情况", "是否结合当地需要", "是否通过多种途径和方式确定家庭教育指导机构"] },
   fun subject localConditions localNeeds determineInstitution => ⟨(((subject.and localConditions).and localNeeds).and determineInstitution), ((subject.and localConditions).and localNeeds), (subject.and determineInstitution), subject⟩⟩


theorem article28Paragraph1_established :
    article28Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article28Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article28Paragraph1_gates :
    article28Paragraph1.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article28Paragraph1.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph1.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article28Paragraph1.expected .established .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article28Paragraph1.expected .established .established .established .negated = ⟨.negated, .established, .negated, .established⟩ ∧
    article28Paragraph1.expected .established .established .established .undetermined = ⟨.undetermined, .established, .undetermined, .established⟩ ∧
    article28Paragraph1.expected .established .negated .negated .negated = ⟨.negated, .negated, .negated, .established⟩ ∧
    article28Paragraph1.expected .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article28Paragraph1_characterization (subject : FactStatus) (localConditions : FactStatus) (localNeeds : FactStatus) (determineInstitution : FactStatus) :
    article28Paragraph1.expected subject localConditions localNeeds determineInstitution = ⟨(((subject.and localConditions).and localNeeds).and determineInstitution), ((subject.and localConditions).and localNeeds), (subject.and determineInstitution), subject⟩ :=
  rfl

@[legal_model] def article28Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 28, "2"⟩, "家庭教育指导机构对辖区内社区家长学校、学校家长学校及其他家庭教育指导服务站点进行指导，同时开展家庭教育研究、服务人员队伍建设和培训、公共服务产品研发。"⟩
     methods := [.literal]
     conclusion := "家庭教育指导机构对辖区内社区家长学校、学校家长学校及其他家庭教育指导服务站点进行指导，同时开展家庭教育研究、服务人员队伍建设和培训、公共服务产品研发。"
     scopeNote := "只核第28条第2款：第一项为主体与对辖区内站点进行指导、开展家庭教育研究、服务人员队伍建设、服务人员培训、公共服务产品研发的合取，第二项为主体与进行指导的合取，第三项为主体与开展研究的合取，第四项为主体与队伍建设、培训、产品研发的合取；社区家长学校、学校家长学校及其他站点的指导覆盖认定为外部事实。"
     externalFacts := ["主体是否为家庭教育指导机构", "是否对辖区内社区家长学校、学校家长学校及其他家庭教育指导服务站点进行指导", "是否开展家庭教育研究", "是否开展服务人员队伍建设", "是否开展服务人员培训", "是否开展公共服务产品研发"] },
   fun subject guideStations research teamBuilding staffTraining productDevelopment => ⟨(((((subject.and guideStations).and research).and teamBuilding).and staffTraining).and productDevelopment), (subject.and guideStations), (subject.and research), (((subject.and teamBuilding).and staffTraining).and productDevelopment)⟩⟩


theorem article28Paragraph2_established :
    article28Paragraph2.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article28Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph2.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article28Paragraph2_gates :
    article28Paragraph2.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article28Paragraph2.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article28Paragraph2.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article28Paragraph2.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph2.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article28Paragraph2.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article28Paragraph2.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article28Paragraph2.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article28Paragraph2_characterization (subject : FactStatus) (guideStations : FactStatus) (research : FactStatus) (teamBuilding : FactStatus) (staffTraining : FactStatus) (productDevelopment : FactStatus) :
    article28Paragraph2.expected subject guideStations research teamBuilding staffTraining productDevelopment = ⟨(((((subject.and guideStations).and research).and teamBuilding).and staffTraining).and productDevelopment), (subject.and guideStations), (subject.and research), (((subject.and teamBuilding).and staffTraining).and productDevelopment)⟩ :=
  rfl

@[legal_model] def article30Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 30, "1"⟩, "设区的市、县、乡级人民政府应当结合当地实际采取措施，对留守未成年人和困境未成年人家庭建档立卡，提供生活帮扶、创业就业支持等关爱服务，为留守未成年人和困境未成年人的父母或者其他监护人实施家庭教育创造条件。"⟩
     methods := [.literal]
     conclusion := "设区的市、县、乡级人民政府应当结合当地实际采取措施，对留守未成年人和困境未成年人家庭建档立卡，提供生活帮扶、创业就业支持等关爱服务，为留守未成年人和困境未成年人的父母或者其他监护人实施家庭教育创造条件。"
     scopeNote := "只核第30条第1款：第一项为主体与结合当地实际采取措施、建档立卡、提供生活帮扶、提供创业就业支持、为实施家庭教育创造条件的合取，第二项为主体与建档立卡的合取，第三项为主体与生活帮扶或者创业就业支持的合取，第四项为主体与创造条件的合取；关爱服务等字开放列举不穷尽，生活帮扶与创业就业支持并列独立入参。"
     externalFacts := ["主体是否为设区的市、县或者乡级人民政府", "是否结合当地实际采取措施", "是否对留守未成年人和困境未成年人家庭建档立卡", "是否提供生活帮扶", "是否提供创业就业支持", "是否为留守未成年人和困境未成年人的父母或者其他监护人实施家庭教育创造条件"] },
   fun subject takeMeasures filing lifeSupport employmentSupport createConditions => ⟨(((((subject.and takeMeasures).and filing).and lifeSupport).and employmentSupport).and createConditions), (subject.and filing), (subject.and (lifeSupport.or employmentSupport)), (subject.and createConditions)⟩⟩


theorem article30Paragraph1_established :
    article30Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article30Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article30Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article30Paragraph1_gates :
    article30Paragraph1.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article30Paragraph1.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article30Paragraph1.expected .established .negated .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article30Paragraph1.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article30Paragraph1.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article30Paragraph1.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article30Paragraph1.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article30Paragraph1.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article30Paragraph1_characterization (subject : FactStatus) (takeMeasures : FactStatus) (filing : FactStatus) (lifeSupport : FactStatus) (employmentSupport : FactStatus) (createConditions : FactStatus) :
    article30Paragraph1.expected subject takeMeasures filing lifeSupport employmentSupport createConditions = ⟨(((((subject.and takeMeasures).and filing).and lifeSupport).and employmentSupport).and createConditions), (subject.and filing), (subject.and (lifeSupport.or employmentSupport)), (subject.and createConditions)⟩ :=
  rfl

@[legal_model] def article30Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 30, "2"⟩, "教育行政部门、妇女联合会应当采取有针对性的措施，为留守未成年人和困境未成年人的父母或者其他监护人实施家庭教育提供服务，引导其积极关注未成年人身心健康状况、加强亲情关爱。"⟩
     methods := [.literal]
     conclusion := "教育行政部门、妇女联合会应当采取有针对性的措施，为留守未成年人和困境未成年人的父母或者其他监护人实施家庭教育提供服务，引导其积极关注未成年人身心健康状况、加强亲情关爱。"
     scopeNote := "只核第30条第2款：第一项为主体与采取有针对性的措施、提供服务、引导积极关注身心健康状况、引导加强亲情关爱的合取，第二项为主体与采取有针对性的措施的合取，第三项为主体与提供服务的合取，第四项为主体与引导关注和加强亲情关爱的合取；教育行政部门与妇女联合会的主体认定为外部事实。"
     externalFacts := ["主体是否为教育行政部门或者妇女联合会", "是否采取有针对性的措施", "是否为留守未成年人和困境未成年人的父母或者其他监护人实施家庭教育提供服务", "是否引导其积极关注未成年人身心健康状况", "是否引导其加强亲情关爱"] },
   fun subject targetedMeasures provideService guideAttention strengthenAffection => ⟨((((subject.and targetedMeasures).and provideService).and guideAttention).and strengthenAffection), (subject.and targetedMeasures), (subject.and provideService), ((subject.and guideAttention).and strengthenAffection)⟩⟩


theorem article30Paragraph2_established :
    article30Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article30Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article30Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article30Paragraph2_gates :
    article30Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article30Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article30Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article30Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .established, .negated, .established⟩ ∧
    article30Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article30Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article30Paragraph2.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article30Paragraph2.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article30Paragraph2_characterization (subject : FactStatus) (targetedMeasures : FactStatus) (provideService : FactStatus) (guideAttention : FactStatus) (strengthenAffection : FactStatus) :
    article30Paragraph2.expected subject targetedMeasures provideService guideAttention strengthenAffection = ⟨((((subject.and targetedMeasures).and provideService).and guideAttention).and strengthenAffection), (subject.and targetedMeasures), (subject.and provideService), ((subject.and guideAttention).and strengthenAffection)⟩ :=
  rfl

@[legal_model] def article32 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 32, "1"⟩, "婚姻登记机构和收养登记机构应当通过现场咨询辅导、播放宣传教育片等形式，向办理婚姻登记、收养登记的当事人宣传家庭教育知识，提供家庭教育指导。"⟩
     methods := [.literal]
     conclusion := "婚姻登记机构和收养登记机构应当通过现场咨询辅导、播放宣传教育片等形式，向办理婚姻登记、收养登记的当事人宣传家庭教育知识，提供家庭教育指导。"
     scopeNote := "只核第32条：第一项为主体与采用现场咨询辅导、播放宣传教育片或者其他形式任一、宣传家庭教育知识、提供家庭教育指导的合取，第二项为主体与宣传知识的合取，第三项为主体与提供指导的合取，第四项为主体与采用任一形式的合取；等形式开放列举不穷尽，其他形式认定为外部事实。"
     externalFacts := ["主体是否为婚姻登记机构或者收养登记机构", "是否通过现场咨询辅导形式", "是否通过播放宣传教育片形式", "是否通过其他形式", "是否向办理婚姻登记、收养登记的当事人宣传家庭教育知识", "是否提供家庭教育指导"] },
   fun subject onSiteCounseling playVideo otherForm publicizeKnowledge provideGuidance => ⟨(subject.and (((onSiteCounseling.or playVideo).or otherForm).and (publicizeKnowledge.and provideGuidance))), (subject.and publicizeKnowledge), (subject.and provideGuidance), (subject.and ((onSiteCounseling.or playVideo).or otherForm))⟩⟩


theorem article32_established :
    article32.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article32.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article32.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article32_gates :
    article32.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article32.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article32.expected .established .negated .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article32.expected .established .established .established .negated .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article32.expected .established .established .established .established .established .negated = ⟨.negated, .established, .negated, .established⟩ ∧
    article32.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .undetermined, .established⟩ ∧
    article32.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article32.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article32.expected .established .negated .negated .established .established .established = ⟨.established, .established, .established, .established⟩ := by
  decide

theorem article32_characterization (subject : FactStatus) (onSiteCounseling : FactStatus) (playVideo : FactStatus) (otherForm : FactStatus) (publicizeKnowledge : FactStatus) (provideGuidance : FactStatus) :
    article32.expected subject onSiteCounseling playVideo otherForm publicizeKnowledge provideGuidance = ⟨(subject.and (((onSiteCounseling.or playVideo).or otherForm).and (publicizeKnowledge.and provideGuidance))), (subject.and publicizeKnowledge), (subject.and provideGuidance), (subject.and ((onSiteCounseling.or playVideo).or otherForm))⟩ :=
  rfl

@[legal_model] def article33 :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 33, "1"⟩, "儿童福利机构、未成年人救助保护机构应当对本机构安排的寄养家庭、接受救助保护的未成年人的父母或者其他监护人提供家庭教育指导。"⟩
     methods := [.literal]
     conclusion := "儿童福利机构、未成年人救助保护机构应当对本机构安排的寄养家庭、接受救助保护的未成年人的父母或者其他监护人提供家庭教育指导。"
     scopeNote := "只核第33条：第一项为主体与对寄养家庭或者接受救助保护未成年人的父母或者其他监护人任一对象提供指导的合取，第二项为主体与对寄养家庭提供指导的合取，第三项为主体与对接受救助保护未成年人的父母或者其他监护人提供指导的合取，第四项为主体本身；两类对象并列独立入参，一类对象未定不污染另一类已确立的指导触发。"
     externalFacts := ["主体是否为儿童福利机构或者未成年人救助保护机构", "是否对本机构安排的寄养家庭提供家庭教育指导", "是否对接受救助保护的未成年人的父母或者其他监护人提供家庭教育指导"] },
   fun subject fosterFamilyGuidance rescuedGuardianGuidance => ⟨(subject.and (fosterFamilyGuidance.or rescuedGuardianGuidance)), (subject.and fosterFamilyGuidance), (subject.and rescuedGuardianGuidance), subject⟩⟩


theorem article33_established :
    article33.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article33.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article33.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article33_gates :
    article33.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article33.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article33.expected .established .negated .established = ⟨.established, .negated, .established, .established⟩ ∧
    article33.expected .established .established .negated = ⟨.established, .established, .negated, .established⟩ ∧
    article33.expected .established .established .undetermined = ⟨.established, .established, .undetermined, .established⟩ ∧
    article33.expected .established .negated .negated = ⟨.negated, .negated, .negated, .established⟩ ∧
    article33.expected .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article33_characterization (subject : FactStatus) (fosterFamilyGuidance : FactStatus) (rescuedGuardianGuidance : FactStatus) :
    article33.expected subject fosterFamilyGuidance rescuedGuardianGuidance = ⟨(subject.and (fosterFamilyGuidance.or rescuedGuardianGuidance)), (subject.and fosterFamilyGuidance), (subject.and rescuedGuardianGuidance), subject⟩ :=
  rfl

@[legal_model] def article35 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGuidanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 35, "1"⟩, "妇女联合会发挥妇女在弘扬中华民族家庭美德、树立良好家风等方面的独特作用，宣传普及家庭教育知识，通过家庭教育指导机构、社区家长学校、文明家庭建设等多种渠道组织开展家庭教育实践活动，提供家庭教育指导服务。"⟩
     methods := [.literal]
     conclusion := "妇女联合会发挥妇女在弘扬中华民族家庭美德、树立良好家风等方面的独特作用，宣传普及家庭教育知识，通过家庭教育指导机构、社区家长学校、文明家庭建设等多种渠道组织开展家庭教育实践活动，提供家庭教育指导服务。"
     scopeNote := "只核第35条：第一项为主体与发挥独特作用、宣传普及家庭教育知识、通过多种渠道组织开展实践活动、提供指导服务的合取，第二项为主体与宣传普及知识的合取，第三项为主体与组织开展实践活动的合取，第四项为主体与提供指导服务的合取；等方面的独特作用与等多种渠道开放列举不穷尽，渠道认定为外部事实。"
     externalFacts := ["主体是否为妇女联合会", "是否发挥妇女在弘扬中华民族家庭美德、树立良好家风等方面的独特作用", "是否宣传普及家庭教育知识", "是否通过家庭教育指导机构、社区家长学校、文明家庭建设等多种渠道组织开展家庭教育实践活动", "是否提供家庭教育指导服务"] },
   fun subject leverageRole publicizeKnowledge practiceActivities guidanceService => ⟨((((subject.and leverageRole).and publicizeKnowledge).and practiceActivities).and guidanceService), (subject.and publicizeKnowledge), (subject.and practiceActivities), (subject.and guidanceService)⟩⟩


theorem article35_established :
    article35.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article35.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article35.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article35_gates :
    article35.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article35.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article35.expected .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article35.expected .established .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article35.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article35.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article35.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article35.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article35_characterization (subject : FactStatus) (leverageRole : FactStatus) (publicizeKnowledge : FactStatus) (practiceActivities : FactStatus) (guidanceService : FactStatus) :
    article35.expected subject leverageRole publicizeKnowledge practiceActivities guidanceService = ⟨((((subject.and leverageRole).and publicizeKnowledge).and practiceActivities).and guidanceService), (subject.and publicizeKnowledge), (subject.and practiceActivities), (subject.and guidanceService)⟩ :=
  rfl


end CnLaw.Semantics.Social.FamilyEducation.GuidanceServices
