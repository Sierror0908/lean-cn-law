import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第24、25、26、37、39、40、41条 · 指导大纲平台双减支持与学校家风指导

2021年10月23日通过，2022年1月1日起施行文本（版本键
2022-01-01），全法共55条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Social.S028）。
主干既有登记第19至21、29、31、34、36、42、43、
48至52条不触碰，在审专题第22、23、27、28、30、
32、33、35条不重复；本专题接续其未覆盖的第24、
25、26、37、39、40、41条。第38条镜像引文含损坏
字符，本专题不引用、不建模，待语料修复后另行核验。
第55条施行条款按仓库统一效力事件机制处理，本专题
不另写本地日期比较，待共享效力事件登记覆盖
cn_06_028 后绑定，故不在本专题范围内。

本专题只核上述七条：第24条指导大纲与读本规范；
第25条信息化平台与线上指导；第26条监督管理、
双减负担与家校配合；第37条家风建设与创建活动；
第39条学校指导服务纳入计划与教师培训；第40条
学校定期组织公益性指导许可；第41条学校根据家长
需求组织指导。每项均以主体类别为独立入参门控，
并列主体、行为与处置逐项独立入参；合取与析取
为强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也
不污染无关结论。或者关系不建模为同时必然发生，
可以系裁量许可、不建模为必然；第40条只核该
许可的行使记录、不核权限本身，行动未齐致合取
否定或者未定不能反推适格中小学校、幼儿园无权
组织。第24条第1款第一项为跨阶段汇总，首次
制定并及时颁布、尚未修订时第二至第四项成立
而第一项未齐。各款 characterization 为完整
四元组等式，gates 为整向量混合对照。结论字段依次为
第一至第四项义务、许可或者触发状态；否定只表示
本条该项未触发，不表示其他条文无相应义务或者
许可，见各模型范围说明。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.SupportPromotion
open CnLaw CnLaw.Organization

/-- 指导大纲平台双减支持与学校家风指导结论：第一至第四项义务、许可或者触发状态。 -/
@[legal_model] structure FamilyEducationSupportOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article24Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 24, "1"⟩, "国务院应当组织有关部门制定、修订并及时颁布全国家庭教育指导大纲。"⟩
     methods := [.literal]
     conclusion := "国务院应当组织有关部门制定、修订并及时颁布全国家庭教育指导大纲。"
     scopeNote := "只核第24条第1款：第一项为主体与组织有关部门、制定、修订、及时颁布全国家庭教育指导大纲的合取，第二项为主体与组织有关部门的合取，第三项为主体与制定或者修订的合取，第四项为主体与及时颁布的合取；制定与修订并列独立入参、首次制定与以后修订有时序，第一项只能作跨观察期间的阶段汇总，首次制定并及时颁布、尚未修订时第二至第四项成立而第一项未齐，不表示首次制定阶段未履行；及时的认定为外部事实。"
     externalFacts := ["主体是否为国务院", "是否组织有关部门", "是否制定全国家庭教育指导大纲", "是否修订全国家庭教育指导大纲", "是否及时颁布全国家庭教育指导大纲"] },
   fun subject organizeDepartments formulate revise timelyPromulgate => ⟨(((((subject.and organizeDepartments).and formulate).and revise).and timelyPromulgate)), (subject.and organizeDepartments), (subject.and (formulate.or revise)), (subject.and timelyPromulgate)⟩⟩


theorem article24Paragraph1_established :
    article24Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article24Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article24Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article24Paragraph1_gates :
    article24Paragraph1.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article24Paragraph1.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article24Paragraph1.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article24Paragraph1.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article24Paragraph1.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article24Paragraph1.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article24Paragraph1.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article24Paragraph1.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article24Paragraph1.expected .established .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ := by
  decide

theorem article24Paragraph1_characterization (subject : FactStatus) (organizeDepartments : FactStatus) (formulate : FactStatus) (revise : FactStatus) (timelyPromulgate : FactStatus) :
    article24Paragraph1.expected subject organizeDepartments formulate revise timelyPromulgate = ⟨(((((subject.and organizeDepartments).and formulate).and revise).and timelyPromulgate)), (subject.and organizeDepartments), (subject.and (formulate.or revise)), (subject.and timelyPromulgate)⟩ :=
  rfl


@[legal_model] def article24Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 24, "2"⟩, "省级人民政府或者有条件的设区的市级人民政府应当组织有关部门编写或者采用适合当地实际的家庭教育指导读本，制定相应的家庭教育指导服务工作规范和评估规范。"⟩
     methods := [.literal]
     conclusion := "省级人民政府或者有条件的设区的市级人民政府应当组织有关部门编写或者采用适合当地实际的家庭教育指导读本，制定相应的家庭教育指导服务工作规范和评估规范。"
     scopeNote := "只核第24条第2款：第一项为主体与组织有关部门、编写或者采用适合当地实际的指导读本、制定工作规范、制定评估规范的合取，第二项为主体与组织有关部门的合取，第三项为主体与编写或者采用适合当地实际读本的合取，第四项为主体与制定工作规范和评估规范的合取；省级人民政府与有条件的设区的市级人民政府的主体认定、编写与采用并列独立入参。"
     externalFacts := ["主体是否为省级人民政府或者有条件的设区的市级人民政府", "是否组织有关部门", "是否编写家庭教育指导读本", "是否采用家庭教育指导读本", "读本是否适合当地实际", "是否制定相应的家庭教育指导服务工作规范", "是否制定相应的家庭教育指导服务评估规范"] },
   fun subject organizeDepartments compileReader adoptReader suitableLocal workNorms evaluationNorms => ⟨((((subject.and organizeDepartments).and ((compileReader.or adoptReader).and suitableLocal)).and workNorms).and evaluationNorms), (subject.and organizeDepartments), (subject.and ((compileReader.or adoptReader).and suitableLocal)), ((subject.and workNorms).and evaluationNorms)⟩⟩


theorem article24Paragraph2_established :
    article24Paragraph2.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article24Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article24Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article24Paragraph2_gates :
    article24Paragraph2.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article24Paragraph2.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article24Paragraph2.expected .established .negated .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article24Paragraph2.expected .established .established .established .negated .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article24Paragraph2.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article24Paragraph2.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article24Paragraph2.expected .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article24Paragraph2.expected .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article24Paragraph2.expected .established .established .negated .established .established .established .established = ⟨.established, .established, .established, .established⟩ := by
  decide

theorem article24Paragraph2_characterization (subject : FactStatus) (organizeDepartments : FactStatus) (compileReader : FactStatus) (adoptReader : FactStatus) (suitableLocal : FactStatus) (workNorms : FactStatus) (evaluationNorms : FactStatus) :
    article24Paragraph2.expected subject organizeDepartments compileReader adoptReader suitableLocal workNorms evaluationNorms = ⟨((((subject.and organizeDepartments).and ((compileReader.or adoptReader).and suitableLocal)).and workNorms).and evaluationNorms), (subject.and organizeDepartments), (subject.and ((compileReader.or adoptReader).and suitableLocal)), ((subject.and workNorms).and evaluationNorms)⟩ :=
  rfl


@[legal_model] def article25 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 25, "1"⟩, "省级以上人民政府应当组织有关部门统筹建设家庭教育信息化共享服务平台，开设公益性网上家长学校和网络课程，开通服务热线，提供线上家庭教育指导服务。"⟩
     methods := [.literal]
     conclusion := "省级以上人民政府应当组织有关部门统筹建设家庭教育信息化共享服务平台，开设公益性网上家长学校和网络课程，开通服务热线，提供线上家庭教育指导服务。"
     scopeNote := "只核第25条：第一项为主体与组织有关部门、统筹建设信息化共享服务平台、开设公益性网上家长学校、开设网络课程、开通服务热线、提供线上指导服务的合取，第二项为主体与统筹建设平台的合取，第三项为主体与开设网上家长学校或者网络课程的合取，第四项为主体与开通服务热线和提供线上指导服务的合取；网上家长学校与网络课程并列独立入参。"
     externalFacts := ["主体是否为省级以上人民政府", "是否组织有关部门", "是否统筹建设家庭教育信息化共享服务平台", "是否开设公益性网上家长学校", "是否开设网络课程", "是否开通服务热线", "是否提供线上家庭教育指导服务"] },
   fun subject organizeDepartments buildPlatform onlineSchool onlineCourses serviceHotline onlineGuidance => ⟨((((((subject.and organizeDepartments).and buildPlatform).and onlineSchool).and onlineCourses).and serviceHotline).and onlineGuidance), (subject.and buildPlatform), (subject.and (onlineSchool.or onlineCourses)), ((subject.and serviceHotline).and onlineGuidance)⟩⟩


theorem article25_established :
    article25.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article25.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article25.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article25_gates :
    article25.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article25.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article25.expected .established .negated .established .established .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article25.expected .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article25.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article25.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article25.expected .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article25.expected .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article25_characterization (subject : FactStatus) (organizeDepartments : FactStatus) (buildPlatform : FactStatus) (onlineSchool : FactStatus) (onlineCourses : FactStatus) (serviceHotline : FactStatus) (onlineGuidance : FactStatus) :
    article25.expected subject organizeDepartments buildPlatform onlineSchool onlineCourses serviceHotline onlineGuidance = ⟨((((((subject.and organizeDepartments).and buildPlatform).and onlineSchool).and onlineCourses).and serviceHotline).and onlineGuidance), (subject.and buildPlatform), (subject.and (onlineSchool.or onlineCourses)), ((subject.and serviceHotline).and onlineGuidance)⟩ :=
  rfl


@[legal_model] def article26 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 26, "1"⟩, "县级以上地方人民政府应当加强监督管理，减轻义务教育阶段学生作业负担和校外培训负担，畅通学校家庭沟通渠道，推进学校教育和家庭教育相互配合。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府应当加强监督管理，减轻义务教育阶段学生作业负担和校外培训负担，畅通学校家庭沟通渠道，推进学校教育和家庭教育相互配合。"
     scopeNote := "只核第26条：第一项为主体与加强监督管理、减轻作业负担、减轻校外培训负担、畅通学校家庭沟通渠道、推进学校教育和家庭教育相互配合的合取，第二项为主体与加强监督管理的合取，第三项为主体与减轻作业负担和校外培训负担的合取，第四项为主体与畅通沟通渠道和推进相互配合的合取；作业负担与校外培训负担并列独立入参。"
     externalFacts := ["主体是否为县级以上地方人民政府", "是否加强监督管理", "是否减轻义务教育阶段学生作业负担", "是否减轻义务教育阶段学生校外培训负担", "是否畅通学校家庭沟通渠道", "是否推进学校教育和家庭教育相互配合"] },
   fun subject strengthenSupervision reduceHomework reduceTraining smoothChannel promoteCooperation => ⟨(((((subject.and strengthenSupervision).and reduceHomework).and reduceTraining).and smoothChannel).and promoteCooperation), (subject.and strengthenSupervision), ((subject.and reduceHomework).and reduceTraining), ((subject.and smoothChannel).and promoteCooperation)⟩⟩


theorem article26_established :
    article26.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article26.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article26.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article26_gates :
    article26.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article26.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article26.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article26.expected .established .established .established .negated .established .established = ⟨.negated, .established, .negated, .established⟩ ∧
    article26.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article26.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article26.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article26.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article26_characterization (subject : FactStatus) (strengthenSupervision : FactStatus) (reduceHomework : FactStatus) (reduceTraining : FactStatus) (smoothChannel : FactStatus) (promoteCooperation : FactStatus) :
    article26.expected subject strengthenSupervision reduceHomework reduceTraining smoothChannel promoteCooperation = ⟨(((((subject.and strengthenSupervision).and reduceHomework).and reduceTraining).and smoothChannel).and promoteCooperation), (subject.and strengthenSupervision), ((subject.and reduceHomework).and reduceTraining), ((subject.and smoothChannel).and promoteCooperation)⟩ :=
  rfl


@[legal_model] def article37Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 37, "1"⟩, "国家机关、企业事业单位、群团组织、社会组织应当将家风建设纳入单位文化建设，支持职工参加相关的家庭教育服务活动。"⟩
     methods := [.literal]
     conclusion := "国家机关、企业事业单位、群团组织、社会组织应当将家风建设纳入单位文化建设，支持职工参加相关的家庭教育服务活动。"
     scopeNote := "只核第37条第1款：第一项为主体与将家风建设纳入单位文化建设、支持职工参加相关家庭教育服务活动的合取，第二项为主体与纳入单位文化建设的合取，第三项为主体与支持职工参加的合取，第四项为主体本身；国家机关、企业事业单位、群团组织、社会组织四类主体的认定为外部事实，相关活动的范围认定为外部事实。"
     externalFacts := ["主体是否为国家机关、企业事业单位、群团组织或者社会组织", "是否将家风建设纳入单位文化建设", "是否支持职工参加相关的家庭教育服务活动"] },
   fun subject includeFamilyStyle supportParticipation => ⟨(((subject.and includeFamilyStyle).and supportParticipation)), (subject.and includeFamilyStyle), (subject.and supportParticipation), subject⟩⟩


theorem article37Paragraph1_established :
    article37Paragraph1.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article37Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article37Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article37Paragraph1_gates :
    article37Paragraph1.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article37Paragraph1.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article37Paragraph1.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article37Paragraph1.expected .established .established .negated = ⟨.negated, .established, .negated, .established⟩ ∧
    article37Paragraph1.expected .established .established .undetermined = ⟨.undetermined, .established, .undetermined, .established⟩ ∧
    article37Paragraph1.expected .established .negated .negated = ⟨.negated, .negated, .negated, .established⟩ ∧
    article37Paragraph1.expected .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article37Paragraph1_characterization (subject : FactStatus) (includeFamilyStyle : FactStatus) (supportParticipation : FactStatus) :
    article37Paragraph1.expected subject includeFamilyStyle supportParticipation = ⟨(((subject.and includeFamilyStyle).and supportParticipation)), (subject.and includeFamilyStyle), (subject.and supportParticipation), subject⟩ :=
  rfl


@[legal_model] def article37Paragraph2 :
    LegalModel (FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 37, "2"⟩, "文明城市、文明村镇、文明单位、文明社区、文明校园和文明家庭等创建活动，应当将家庭教育情况作为重要内容。"⟩
     methods := [.literal]
     conclusion := "文明城市、文明村镇、文明单位、文明社区、文明校园和文明家庭等创建活动，应当将家庭教育情况作为重要内容。"
     scopeNote := "只核第37条第2款：第一项为主体与将家庭教育情况作为重要内容的合取，第二项为主体本身，第三项为将家庭教育情况作为重要内容本身，第四项与第一项同为合取；文明城市、文明村镇、文明单位、文明社区、文明校园和文明家庭等创建活动的等字开放列举不穷尽，主体认定为外部事实。"
     externalFacts := ["主体是否为文明城市、文明村镇、文明单位、文明社区、文明校园、文明家庭等创建活动", "是否将家庭教育情况作为重要内容"] },
   fun subject importantContent => ⟨(subject.and importantContent), subject, importantContent, (subject.and importantContent)⟩⟩


theorem article37Paragraph2_established :
    article37Paragraph2.expected .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article37Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article37Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article37Paragraph2_gates :
    article37Paragraph2.expected .negated .established = ⟨.negated, .negated, .established, .negated⟩ ∧
    article37Paragraph2.expected .undetermined .established = ⟨.undetermined, .undetermined, .established, .undetermined⟩ ∧
    article37Paragraph2.expected .established .negated = ⟨.negated, .established, .negated, .negated⟩ ∧
    article37Paragraph2.expected .established .undetermined = ⟨.undetermined, .established, .undetermined, .undetermined⟩ ∧
    article37Paragraph2.expected .undetermined .negated = ⟨.negated, .undetermined, .negated, .negated⟩ ∧
    article37Paragraph2.expected .negated .undetermined = ⟨.negated, .negated, .undetermined, .negated⟩ := by
  decide

theorem article37Paragraph2_characterization (subject : FactStatus) (importantContent : FactStatus) :
    article37Paragraph2.expected subject importantContent = ⟨(subject.and importantContent), subject, importantContent, (subject.and importantContent)⟩ :=
  rfl


@[legal_model] def article39 :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 39, "1"⟩, "中小学校、幼儿园应当将家庭教育指导服务纳入工作计划，作为教师业务培训的内容。"⟩
     methods := [.literal]
     conclusion := "中小学校、幼儿园应当将家庭教育指导服务纳入工作计划，作为教师业务培训的内容。"
     scopeNote := "只核第39条：第一项为主体与将家庭教育指导服务纳入工作计划、作为教师业务培训内容的合取，第二项为主体与纳入工作计划的合取，第三项为主体与作为教师业务培训内容的合取，第四项为主体本身；中小学校与幼儿园的主体认定为外部事实。"
     externalFacts := ["主体是否为中小学校或者幼儿园", "是否将家庭教育指导服务纳入工作计划", "是否将家庭教育指导服务作为教师业务培训的内容"] },
   fun subject includeInPlan teacherTraining => ⟨(((subject.and includeInPlan).and teacherTraining)), (subject.and includeInPlan), (subject.and teacherTraining), subject⟩⟩


theorem article39_established :
    article39.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article39.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article39.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article39_gates :
    article39.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article39.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article39.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article39.expected .established .established .negated = ⟨.negated, .established, .negated, .established⟩ ∧
    article39.expected .established .established .undetermined = ⟨.undetermined, .established, .undetermined, .established⟩ ∧
    article39.expected .established .negated .negated = ⟨.negated, .negated, .negated, .established⟩ ∧
    article39.expected .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article39_characterization (subject : FactStatus) (includeInPlan : FactStatus) (teacherTraining : FactStatus) :
    article39.expected subject includeInPlan teacherTraining = ⟨(((subject.and includeInPlan).and teacherTraining)), (subject.and includeInPlan), (subject.and teacherTraining), subject⟩ :=
  rfl


@[legal_model] def article40 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 40, "1"⟩, "中小学校、幼儿园可以采取建立家长学校等方式，针对不同年龄段未成年人的特点，定期组织公益性家庭教育指导服务和实践活动，并及时联系、督促未成年人的父母或者其他监护人参加。"⟩
     methods := [.literal]
     conclusion := "中小学校、幼儿园可以采取建立家长学校等方式，针对不同年龄段未成年人的特点，定期组织公益性家庭教育指导服务和实践活动，并及时联系、督促未成年人的父母或者其他监护人参加。"
     scopeNote := "只核第40条裁量许可的行使记录、不核权限本身：第一项为主体与采取建立家长学校等方式、针对不同年龄段未成年人的特点、定期组织公益性指导服务、定期组织实践活动、及时联系、督促父母或者其他监护人参加的合取，第二项为主体与采取建立家长学校等方式的合取，第三项为主体与定期组织公益性指导服务或者实践活动的合取，第四项为主体与及时联系和督促参加的合取；可以系裁量许可、不建模为必然组织，权限由本条直接授予适格中小学校、幼儿园，任一行动未实施或者未定致合取否定或者未定只说明行使未齐或者未定，不能反推无权组织；等方式开放列举不穷尽，定期与及时的认定为外部事实。"
     externalFacts := ["主体是否为中小学校或者幼儿园", "是否采取建立家长学校等方式", "是否针对不同年龄段未成年人的特点", "是否定期组织公益性家庭教育指导服务", "是否定期组织公益性家庭教育实践活动", "是否及时联系未成年人的父母或者其他监护人", "是否督促未成年人的父母或者其他监护人参加"] },
   fun subject adoptWay ageCharacteristics regularGuidance regularPractice timelyContact urgeParticipation => ⟨((((((subject.and adoptWay).and ageCharacteristics).and regularGuidance).and regularPractice).and timelyContact).and urgeParticipation), (subject.and adoptWay), (subject.and (regularGuidance.or regularPractice)), ((subject.and timelyContact).and urgeParticipation)⟩⟩


theorem article40_established :
    article40.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article40.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article40.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article40_gates :
    article40.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article40.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article40.expected .established .negated .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article40.expected .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article40.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article40.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article40.expected .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article40.expected .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article40.expected .established .established .established .established .established .negated .established = ⟨.negated, .established, .established, .negated⟩ := by
  decide

theorem article40_characterization (subject : FactStatus) (adoptWay : FactStatus) (ageCharacteristics : FactStatus) (regularGuidance : FactStatus) (regularPractice : FactStatus) (timelyContact : FactStatus) (urgeParticipation : FactStatus) :
    article40.expected subject adoptWay ageCharacteristics regularGuidance regularPractice timelyContact urgeParticipation = ⟨((((((subject.and adoptWay).and ageCharacteristics).and regularGuidance).and regularPractice).and timelyContact).and urgeParticipation), (subject.and adoptWay), (subject.and (regularGuidance.or regularPractice)), ((subject.and timelyContact).and urgeParticipation)⟩ :=
  rfl


@[legal_model] def article41 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationSupportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 41, "1"⟩, "中小学校、幼儿园应当根据家长的需求，邀请有关人员传授家庭教育理念、知识和方法，组织开展家庭教育指导服务和实践活动，促进家庭与学校共同教育。"⟩
     methods := [.literal]
     conclusion := "中小学校、幼儿园应当根据家长的需求，邀请有关人员传授家庭教育理念、知识和方法，组织开展家庭教育指导服务和实践活动，促进家庭与学校共同教育。"
     scopeNote := "只核第41条：第一项为主体与根据家长的需求、邀请有关人员、传授家庭教育理念知识和方法、组织开展指导服务、组织开展实践活动、促进家庭与学校共同教育的合取，第二项为主体与根据家长的需求和邀请有关人员的合取，第三项为主体与组织开展指导服务或者实践活动的合取，第四项为主体与促进共同教育的合取；家长需求与有关人员的认定为外部事实，指导服务与实践活动并列独立入参。"
     externalFacts := ["主体是否为中小学校或者幼儿园", "是否根据家长的需求", "是否邀请有关人员", "是否传授家庭教育理念、知识和方法", "是否组织开展家庭教育指导服务", "是否组织开展家庭教育实践活动", "是否促进家庭与学校共同教育"] },
   fun subject parentNeeds invitePersonnel impart organizeGuidance organizePractice promoteJoint => ⟨((((((subject.and parentNeeds).and invitePersonnel).and impart).and organizeGuidance).and organizePractice).and promoteJoint), (((subject.and parentNeeds).and invitePersonnel)), (subject.and (organizeGuidance.or organizePractice)), (subject.and promoteJoint)⟩⟩


theorem article41_established :
    article41.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article41.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article41.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article41_gates :
    article41.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article41.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article41.expected .established .negated .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article41.expected .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article41.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article41.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article41.expected .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article41.expected .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article41_characterization (subject : FactStatus) (parentNeeds : FactStatus) (invitePersonnel : FactStatus) (impart : FactStatus) (organizeGuidance : FactStatus) (organizePractice : FactStatus) (promoteJoint : FactStatus) :
    article41.expected subject parentNeeds invitePersonnel impart organizeGuidance organizePractice promoteJoint = ⟨((((((subject.and parentNeeds).and invitePersonnel).and impart).and organizeGuidance).and organizePractice).and promoteJoint), (((subject.and parentNeeds).and invitePersonnel)), (subject.and (organizeGuidance.or organizePractice)), (subject.and promoteJoint)⟩ :=
  rfl


end CnLaw.Semantics.Social.FamilyEducation.SupportPromotion
