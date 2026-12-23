import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国统计法》第41、43、44、45、46、47、48条 ·
统计违法责任主体、罚款档次与处分建议程序

2024-09-13 修正，全法共53条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Economic.S003，锚点
lexifina/china-law@8cfb75cfc5）。

本专题只核七条的责任触发结构：第41条统计机构、有关部门
与统计人员的列举行为责任（统计人员只及于前款第三项至
第五项）；第43条泄露国家秘密、工作秘密的法律责任；
第44条统计调查对象列举行为的责令改正、警告与企业事业
单位或者其他组织、个体工商户两类罚款档次；第45条迟报
统计资料或者未设置原始记录、统计台账的责任，其中个体
工商户只及于迟报；第46条处分建议与移送监察机关两条
路径；第47条重大国情国力普查中个人的责任；第48条利用
虚假统计资料骗取荣誉称号、物质利益或者职务职级晋升的
取消、追缴、撤销。

既有登记第14、15、17、23、25、27、28、29、38、40、42条
不重证。第49条救济、第50条民事与刑事责任、第51条定义、
第52、53条不在本专题内；施行效力不另设本地日期比较。

金额约定：罚款区间界限以整数分给出；条文只写「以下」
而未写下限的档次，下限记为无（none），不虚构零下限。
「可以并处」「可以予以通报」属裁量事项，罚款区间只表示
依法可以处以的幅度，不建模为必然处以；「情节严重的，
并处」档次按条文幅度给出。处分的具体种类、通报与批评
教育的实施方式属裁量或者其他规范事项，不建模为必然
结论。事实未定时按强克莱尼三值语义传播：未定只在可能
影响结论时使结论未定或者罚款区间无结果，已有并列触发
确立或者已有合取项被否定时不污染结果。结论被否定只
表示本条触发未成立，不表示行为人不负其他条款的责任；
主体类别不符时罚款区间无结果，不编码为零罚款。
-/

namespace CnLaw.Semantics.Economic.Statistics.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限（条文未写下限时为 none）与上限，
均以整数分计。 -/
@[legal_model] structure FineRange where
  floorCents : Option Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-! ## 第41条：统计机构、有关部门与统计人员 -/

/-- 第41条第1款：县级以上人民政府统计机构或者有关部门
有列举行为之一的，责令改正、予以通报，负有责任的领导
人员和直接责任人员依法给予处分。主体类别与列举行为
分别入参。 -/
@[legal_model] def article41Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 41, "1"⟩,
        "县级以上人民政府统计机构或者有关部门有下列行为之一的，由本级人民政府、上级人民政府统计机构或者本级人民政府统计机构责令改正，予以通报；对负有责任的领导人员和直接责任人员，由任免机关或者监察机关依法给予处分"⟩
     methods := [.literal]
     conclusion := "主体为县级以上人民政府统计机构或者有关部门且有本条第1款列举行为之一时，责令改正与予以通报、责任人员处分两项结论同时成立。"
     scopeNote := "只核第41条第1款的触发结构；列举行为的具体认定与处分种类属外部事实或者其他规范事项；结论被否定只表示本款触发未成立。"
     externalFacts := ["行为主体是否为县级以上人民政府统计机构或者有关部门",
       "是否有本法第四十一条第一款列举行为之一"] },
   fun subject violation =>
     (subject.and violation, subject.and violation)⟩

theorem article41Paragraph1_iff (subject violation : FactStatus) :
    (article41Paragraph1.expected subject violation).1 = .established ↔
      subject = .established ∧ violation = .established := by
  simp only [article41Paragraph1, FactStatus.and_eq_established_iff]

theorem article41Paragraph1_both_consequences
    (subject violation : FactStatus) :
    (article41Paragraph1.expected subject violation).1 =
      (article41Paragraph1.expected subject violation).2 := rfl

theorem article41Paragraph1_undetermined :
    (article41Paragraph1.expected .established .undetermined).1 =
        .undetermined ∧
      (article41Paragraph1.expected .undetermined .established).1 =
        .undetermined ∧
      (article41Paragraph1.expected .negated .undetermined).1 =
        .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第41条第2款：统计人员有前款第三项至第五项所列行为
之一的，责令改正，依法给予处分。五项行为各自独立入参，
第一、二项单独成立不触发本款。 -/
@[legal_model] def article41Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 41, "2"⟩,
        "统计人员有前款第三项至第五项所列行为之一的，责令改正，依法给予处分"⟩
     methods := [.literal]
     conclusion := "统计人员有第41条第1款第三项至第五项所列行为之一时，责令改正与依法给予处分成立；第一、二项不在本款范围内。"
     scopeNote := "只核第41条第2款的项号范围与触发结构；各项行为的具体认定属外部事实；第一、二项是否触发其他条款不在本款结论内。"
     externalFacts := ["行为主体是否为统计人员",
       "是否有本法第四十一条第一款第一项所列行为",
       "是否有本法第四十一条第一款第二项所列行为",
       "是否有本法第四十一条第一款第三项所列行为",
       "是否有本法第四十一条第一款第四项所列行为",
       "是否有本法第四十一条第一款第五项所列行为"] },
   fun statistician _item1 _item2 item3 item4 item5 =>
     statistician.and ((item3.or item4).or item5)⟩

theorem article41Paragraph2_iff
    (statistician item1 item2 item3 item4 item5 : FactStatus) :
    article41Paragraph2.expected statistician item1 item2 item3 item4
        item5 = .established ↔
      statistician = .established ∧
        (item3 = .established ∨ item4 = .established ∨
          item5 = .established) := by
  cases statistician <;> cases item1 <;> cases item2 <;> cases item3 <;> cases item4 <;> cases item5 <;>
    decide

theorem article41Paragraph2_items1_2_excluded :
    article41Paragraph2.expected .established .established .established
        .negated .negated .negated = .negated ∧
      article41Paragraph2.expected .established .established .negated
        .undetermined .negated .negated = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem article41Paragraph2_each_item_independent :
    article41Paragraph2.expected .established .negated .negated
        .established .undetermined .undetermined = .established ∧
      article41Paragraph2.expected .established .negated .negated
        .undetermined .established .undetermined = .established ∧
      article41Paragraph2.expected .established .negated .negated
        .undetermined .undetermined .established = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第43条：泄露秘密 -/

/-- 第43条：统计机构、统计人员泄露国家秘密、工作秘密的，
依法追究法律责任。两类秘密并列独立入参。 -/
@[legal_model] def article43 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 43, "1"⟩,
        "统计机构、统计人员泄露国家秘密、工作秘密的，依法追究法律责任"⟩
     methods := [.literal]
     conclusion := "统计机构或者统计人员泄露国家秘密、工作秘密任一类时，依法追究法律责任的触发成立。"
     scopeNote := "只核第43条的触发结构；责任的具体形式由其他规范确定，不在本条结论内；秘密类别的认定属外部事实。"
     externalFacts := ["行为主体是否为统计机构或者统计人员",
       "是否泄露国家秘密",
       "是否泄露工作秘密"] },
   fun subject stateSecret workSecret =>
     subject.and (stateSecret.or workSecret)⟩

theorem article43_iff (subject stateSecret workSecret : FactStatus) :
    article43.expected subject stateSecret workSecret = .established ↔
      subject = .established ∧
        (stateSecret = .established ∨ workSecret = .established) := by
  cases subject <;> cases stateSecret <;> cases workSecret <;>
    decide

theorem article43_each_secret_independent :
    article43.expected .established .established .undetermined =
        .established ∧
      article43.expected .established .undetermined .established =
        .established ∧
      article43.expected .established .undetermined .negated =
        .undetermined ∧
      article43.expected .negated .established .established =
        .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第44条：统计调查对象列举行为 -/

/-- 第44条第1款结果：责令改正与警告、责任人员处分。 -/
@[legal_model] structure Article44Paragraph1Result where
  correctionAndWarning : FactStatus
  responsibleDiscipline : FactStatus
  deriving DecidableEq, Repr

/-- 第44条第1款：作为统计调查对象的国家机关、企业事业
单位或者其他组织有列举行为之一的，责令改正，给予警告；
负有责任的领导人员和直接责任人员属于公职人员的，依法
给予处分。「可以予以通报」属裁量，不建模为必然结论。 -/
@[legal_model] def article44Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      Article44Paragraph1Result) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 44, "1"⟩,
        "作为统计调查对象的国家机关、企业事业单位或者其他组织有下列行为之一的，由县级以上人民政府统计机构责令改正，给予警告，可以予以通报；其负有责任的领导人员和直接责任人员属于公职人员的，由任免机关、单位或者监察机关依法给予处分"⟩
     methods := [.literal]
     conclusion := "统计调查对象组织有第44条第1款列举行为之一时责令改正与警告成立；责任人员属于公职人员时另有处分结论。"
     scopeNote := "只核第44条第1款责令改正、警告与公职人员处分的触发；可以予以通报属裁量，不建模为必然结论；列举行为的具体认定属外部事实。"
     externalFacts := ["行为主体是否为作为统计调查对象的国家机关、企业事业单位或者其他组织",
       "是否有本法第四十四条第一款列举行为之一",
       "负有责任的领导人员和直接责任人员是否属于公职人员"] },
   fun subject violation publicOfficial =>
     ⟨subject.and violation,
      (subject.and violation).and publicOfficial⟩⟩

theorem article44Paragraph1_correction_iff
    (subject violation publicOfficial : FactStatus) :
    (article44Paragraph1.expected subject violation
        publicOfficial).correctionAndWarning = .established ↔
      subject = .established ∧ violation = .established := by
  simp only [article44Paragraph1, FactStatus.and_eq_established_iff]

theorem article44Paragraph1_discipline_iff
    (subject violation publicOfficial : FactStatus) :
    (article44Paragraph1.expected subject violation
        publicOfficial).responsibleDiscipline = .established ↔
      subject = .established ∧ violation = .established ∧
        publicOfficial = .established := by
  cases subject <;> cases violation <;> cases publicOfficial <;>
    decide

theorem article44Paragraph1_non_public_official :
    (article44Paragraph1.expected .established .established
        .negated).correctionAndWarning = .established ∧
      (article44Paragraph1.expected .established .established
        .negated).responsibleDiscipline = .negated ∧
      (article44Paragraph1.expected .established .established
        .undetermined).responsibleDiscipline = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第44条第2款：企业事业单位或者其他组织有前款所列行为
之一的，可以并处十万元以下的罚款；情节严重的，并处
十万元以上五十万元以下的罚款。主体类别、行为与情节
严重分别入参；情节严重未定时档次可能变化，区间无结果。 -/
@[legal_model] def article44Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 44, "2"⟩,
        "企业事业单位或者其他组织有前款所列行为之一的，可以并处十万元以下的罚款；情节严重的，并处十万元以上五十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "企业事业单位或者其他组织有第44条第1款所列行为之一时，罚款幅度为十万元以下，情节严重时为十万元以上五十万元以下。"
     scopeNote := "只核第44条第2款罚款幅度；基准档为可以并处，区间表示依法可以处以的幅度，不表示必然处以；主体为国家机关或者个体工商户时本款不适用，区间无结果而非零罚款。"
     externalFacts := ["行为主体是否为企业事业单位或者其他组织",
       "是否有本法第四十四条第一款所列行为之一",
       "情节是否严重"] },
   fun subject violation severe =>
     match subject.and violation with
     | .established =>
       match severe with
       | .negated => some ⟨none, 10000000⟩
       | .established => some ⟨some 10000000, 50000000⟩
       | .undetermined => none
     | _ => none⟩

theorem article44Paragraph2_tiers :
    article44Paragraph2.expected .established .established .negated =
        some ⟨none, 10000000⟩ ∧
      article44Paragraph2.expected .established .established
        .established = some ⟨some 10000000, 50000000⟩ ∧
      article44Paragraph2.expected .established .established
        .undetermined = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article44Paragraph2_subject_gate
    (violation severe : FactStatus) :
    article44Paragraph2.expected .negated violation severe = none ∧
      article44Paragraph2.expected .undetermined violation severe =
        none := by
  cases violation <;> cases severe <;> decide

theorem article44Paragraph2_tiers_meet :
    (article44Paragraph2.expected .established .established
        .negated).map FineRange.ceilingCents = some 10000000 ∧
      (article44Paragraph2.expected .established .established
        .established).map FineRange.floorCents =
        some (some 10000000) := by
  exact ⟨rfl, rfl⟩

/-- 第44条第3款：个体工商户有本条第一款所列行为之一的，
责令改正，给予警告，可以并处一万元以下的罚款。 -/
@[legal_model] def article44Paragraph3 :
    LegalModel (FactStatus → FactStatus →
      FactStatus × Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 44, "3"⟩,
        "个体工商户有本条第一款所列行为之一的，由县级以上人民政府统计机构责令改正，给予警告，可以并处一万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "个体工商户有第44条第1款所列行为之一时责令改正与警告成立，罚款幅度为一万元以下。"
     scopeNote := "只核第44条第3款；可以并处属裁量，区间表示依法可以处以的幅度；本款未设情节严重档次，不虚构更高幅度。"
     externalFacts := ["行为主体是否为个体工商户",
       "是否有本法第四十四条第一款所列行为之一"] },
   fun subject violation =>
     (subject.and violation,
      match subject.and violation with
      | .established => some ⟨none, 1000000⟩
      | _ => none)⟩

theorem article44Paragraph3_iff (subject violation : FactStatus) :
    (article44Paragraph3.expected subject violation).1 =
        .established ↔
      subject = .established ∧ violation = .established := by
  simp only [article44Paragraph3, FactStatus.and_eq_established_iff]

theorem article44Paragraph3_fine :
    (article44Paragraph3.expected .established .established).2 =
        some ⟨none, 1000000⟩ ∧
      (article44Paragraph3.expected .established .undetermined).2 =
        none ∧
      (article44Paragraph3.expected .negated .established).2 =
        none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article44_individual_ceiling_below_enterprise :
    (article44Paragraph3.expected .established .established).2.map
        FineRange.ceilingCents = some 1000000 ∧
      (article44Paragraph2.expected .established .established
        .negated).map FineRange.ceilingCents = some 10000000 ∧
      (1000000 : Nat) < 10000000 := by
  exact ⟨rfl, rfl, by decide⟩

/-! ## 第45条：迟报与未设置原始记录、统计台账 -/

/-- 第45条第1款结果：责令改正与警告、责任人员处分。 -/
@[legal_model] structure Article45Paragraph1Result where
  correctionAndWarning : FactStatus
  responsibleDiscipline : FactStatus
  deriving DecidableEq, Repr

/-- 第45条第1款：作为统计调查对象的国家机关、企业事业
单位或者其他组织迟报统计资料，或者未按照国家有关规定
设置原始记录、统计台账的，责令改正，给予警告；责任
人员属于公职人员的，依法给予处分。两项行为并列独立。 -/
@[legal_model] def article45Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Article45Paragraph1Result) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 45, "1"⟩,
        "作为统计调查对象的国家机关、企业事业单位或者其他组织迟报统计资料，或者未按照国家有关规定设置原始记录、统计台账的，由县级以上人民政府统计机构责令改正，给予警告，可以予以通报；其负有责任的领导人员和直接责任人员属于公职人员的，由任免机关、单位或者监察机关依法给予处分"⟩
     methods := [.literal]
     conclusion := "统计调查对象组织迟报统计资料或者未按照国家有关规定设置原始记录、统计台账任一成立时责令改正与警告成立；责任人员属于公职人员时另有处分结论。"
     scopeNote := "只核第45条第1款触发结构；可以予以通报属裁量，不建模为必然结论；迟报与设置义务的具体认定属外部事实。"
     externalFacts := ["行为主体是否为作为统计调查对象的国家机关、企业事业单位或者其他组织",
       "是否迟报统计资料",
       "是否未按照国家有关规定设置原始记录、统计台账",
       "负有责任的领导人员和直接责任人员是否属于公职人员"] },
   fun subject late noRecords publicOfficial =>
     ⟨subject.and (late.or noRecords),
      (subject.and (late.or noRecords)).and publicOfficial⟩⟩

theorem article45Paragraph1_correction_iff
    (subject late noRecords publicOfficial : FactStatus) :
    (article45Paragraph1.expected subject late noRecords
        publicOfficial).correctionAndWarning = .established ↔
      subject = .established ∧
        (late = .established ∨ noRecords = .established) := by
  cases subject <;> cases late <;> cases noRecords <;>
    cases publicOfficial <;> decide

theorem article45Paragraph1_each_trigger_independent :
    (article45Paragraph1.expected .established .established
        .undetermined .negated).correctionAndWarning = .established ∧
      (article45Paragraph1.expected .established .undetermined
        .established .negated).correctionAndWarning = .established ∧
      (article45Paragraph1.expected .established .undetermined
        .negated .negated).correctionAndWarning = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem article45Paragraph1_discipline_iff
    (subject late noRecords publicOfficial : FactStatus) :
    (article45Paragraph1.expected subject late noRecords
        publicOfficial).responsibleDiscipline = .established ↔
      subject = .established ∧
        (late = .established ∨ noRecords = .established) ∧
        publicOfficial = .established := by
  cases subject <;> cases late <;> cases noRecords <;>
    cases publicOfficial <;> decide

/-- 第45条第2款：企业事业单位或者其他组织有前款所列行为
之一的，可以并处五万元以下的罚款。 -/
@[legal_model] def article45Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 45, "2"⟩,
        "企业事业单位或者其他组织有前款所列行为之一的，可以并处五万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "企业事业单位或者其他组织迟报统计资料或者未设置原始记录、统计台账任一成立时，罚款幅度为五万元以下。"
     scopeNote := "只核第45条第2款罚款幅度；可以并处属裁量，区间表示依法可以处以的幅度；主体为国家机关或者个体工商户时本款不适用，区间无结果而非零罚款。"
     externalFacts := ["行为主体是否为企业事业单位或者其他组织",
       "是否迟报统计资料",
       "是否未按照国家有关规定设置原始记录、统计台账"] },
   fun subject late noRecords =>
     match subject.and (late.or noRecords) with
     | .established => some ⟨none, 5000000⟩
     | _ => none⟩

theorem article45Paragraph2_fine_iff
    (subject late noRecords : FactStatus) :
    article45Paragraph2.expected subject late noRecords =
        some ⟨none, 5000000⟩ ↔
      subject = .established ∧
        (late = .established ∨ noRecords = .established) := by
  cases subject <;> cases late <;> cases noRecords <;>
    decide

theorem article45Paragraph2_undetermined_none :
    article45Paragraph2.expected .established .undetermined .negated =
        none ∧
      article45Paragraph2.expected .negated .established .established =
        none := by
  exact ⟨rfl, rfl⟩

/-- 第45条第3款：个体工商户迟报统计资料的，责令改正，
给予警告，可以并处一千元以下的罚款。本款只及于迟报，
未设置原始记录、统计台账单独成立不触发本款。 -/
@[legal_model] def article45Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus × Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 45, "3"⟩,
        "个体工商户迟报统计资料的，由县级以上人民政府统计机构责令改正，给予警告，可以并处一千元以下的罚款"⟩
     methods := [.literal]
     conclusion := "个体工商户迟报统计资料时责令改正与警告成立，罚款幅度为一千元以下；未设置原始记录、统计台账不在本款范围内。"
     scopeNote := "只核第45条第3款；可以并处属裁量，区间表示依法可以处以的幅度；未设置原始记录、统计台账是否触发其他条款不在本款结论内。"
     externalFacts := ["行为主体是否为个体工商户",
       "是否迟报统计资料",
       "是否未按照国家有关规定设置原始记录、统计台账"] },
   fun subject late _noRecords =>
     (subject.and late,
      match subject.and late with
      | .established => some ⟨none, 100000⟩
      | _ => none)⟩

theorem article45Paragraph3_iff
    (subject late noRecords : FactStatus) :
    (article45Paragraph3.expected subject late noRecords).1 =
        .established ↔
      subject = .established ∧ late = .established := by
  simp only [article45Paragraph3, FactStatus.and_eq_established_iff]

theorem article45Paragraph3_no_records_alone_excluded :
    (article45Paragraph3.expected .established .negated
        .established).1 = .negated ∧
      (article45Paragraph3.expected .established .negated
        .established).2 = none ∧
      (article45Paragraph3.expected .established .established
        .undetermined).2 = some ⟨none, 100000⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article45_individual_asymmetry :
    article45Paragraph2.expected .established .negated .established =
        some ⟨none, 5000000⟩ ∧
      (article45Paragraph3.expected .established .negated
        .established).2 = none := by
  exact ⟨rfl, rfl⟩

/-! ## 第46条：处分建议与移送 -/

/-- 第46条结果：向任免机关、单位提出处分建议的义务、
任免机关、单位决定并书面通知的义务、移送监察机关路径、
以及两条路径必居其一的结论。 -/
@[legal_model] structure Article46Result where
  proposalDuty : FactStatus
  decisionAndNoticeDuty : FactStatus
  supervisoryPath : FactStatus
  someRouteDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第46条：县级以上人民政府统计机构查处统计违法行为时，
认为对有关公职人员依法应当给予处分的，应当向其任免
机关、单位提出给予处分的建议，任免机关、单位应当依法
及时作出决定并将结果书面通知统计机构；向监察机关
移送的，由监察机关按照有关规定办理。移送与否未定时，
具体路径未定，但两条路径必居其一。 -/
@[legal_model] def article46 :
    LegalModel (FactStatus → FactStatus → Article46Result) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 46, "1"⟩,
        "县级以上人民政府统计机构查处统计违法行为时，认为对有关公职人员依法应当给予处分的，应当向该公职人员的任免机关、单位提出给予处分的建议，该公职人员的任免机关、单位应当依法及时作出决定，并将结果书面通知县级以上人民政府统计机构；向监察机关移送的，由监察机关按照有关规定办理"⟩
     methods := [.literal]
     conclusion := "统计机构认为有关公职人员依法应当给予处分时，未移送监察机关则提出处分建议且任免机关、单位决定并书面通知，移送则由监察机关按照有关规定办理；移送与否未定时具体路径未定但必居其一。"
     scopeNote := "只核第46条两条路径的触发结构；是否应当给予处分的判断、及时的期限口径与监察机关办理规则属外部事实或者其他规范事项。"
     externalFacts := ["县级以上人民政府统计机构查处统计违法行为时是否认为对有关公职人员依法应当给予处分",
       "是否向监察机关移送"] },
   fun believes transferred =>
     ⟨believes.and transferred.not,
      believes.and transferred.not,
      believes.and transferred,
      believes⟩⟩

theorem article46_routes (believes : FactStatus) :
    (article46.expected believes .negated).proposalDuty = believes ∧
      (article46.expected believes .negated).decisionAndNoticeDuty =
        believes ∧
      (article46.expected believes .negated).supervisoryPath =
        believes.and .negated ∧
      (article46.expected believes .established).supervisoryPath =
        believes ∧
      (article46.expected believes .established).proposalDuty =
        believes.and .negated ∧
      (article46.expected believes .established).decisionAndNoticeDuty =
        believes.and .negated ∧
      (article46.expected .established .established).decisionAndNoticeDuty =
        .negated ∧
      (article46.expected .established .established).proposalDuty =
        .negated ∧
      (article46.expected .established .established).supervisoryPath =
        .established := by
  cases believes <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem article46_undetermined_route_some_route :
    (article46.expected .established .undetermined).proposalDuty =
        .undetermined ∧
      (article46.expected .established .undetermined).supervisoryPath =
        .undetermined ∧
      (article46.expected .established .undetermined).decisionAndNoticeDuty =
        .undetermined ∧
      (article46.expected .established .undetermined).someRouteDuty =
        .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article46_some_route_iff
    (believes transferred : FactStatus) :
    (article46.expected believes transferred).someRouteDuty =
        .established ↔ believes = .established := by
  simp only [article46]

theorem article46_not_believed_no_route
    (transferred : FactStatus) :
    (article46.expected .negated transferred).someRouteDuty =
        .negated ∧
      (article46.expected .negated transferred).proposalDuty =
        .negated ∧
      (article46.expected .negated transferred).supervisoryPath =
        .negated := by
  cases transferred <;> exact ⟨rfl, rfl, rfl⟩

/-- 第46条决定并书面通知分量的三态全称刻画：已移送时该
分量被否定，不因认为应当给予处分而多报；未移送才成立。 -/
theorem article46_decision_and_notice_states
    (believes transferred : FactStatus) :
    ((article46.expected believes transferred).decisionAndNoticeDuty =
        .established ↔
      believes = .established ∧ transferred = .negated) ∧
    ((article46.expected believes transferred).decisionAndNoticeDuty =
        .negated ↔
      believes = .negated ∨ transferred = .established) ∧
    ((article46.expected believes transferred).decisionAndNoticeDuty =
        .undetermined ↔
      believes ≠ .negated ∧ transferred ≠ .established ∧
        (believes = .undetermined ∨ transferred = .undetermined)) := by
  cases believes <;> cases transferred <;> decide

/-! ## 第47条：重大国情国力普查中的个人 -/

/-- 第47条：作为统计调查对象的个人在重大国情国力普查
活动中拒绝、阻碍统计调查，或者提供不真实或者不完整的
普查资料的，责令改正，予以批评教育。两类行为并列独立，
普查活动语境单独入参。 -/
@[legal_model] def article47 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 47, "1"⟩,
        "作为统计调查对象的个人在重大国情国力普查活动中拒绝、阻碍统计调查，或者提供不真实或者不完整的普查资料的，由县级以上人民政府统计机构责令改正，予以批评教育"⟩
     methods := [.literal]
     conclusion := "作为统计调查对象的个人在重大国情国力普查活动中拒绝、阻碍统计调查，或者提供不真实或者不完整的普查资料任一成立时，责令改正与予以批评教育成立。"
     scopeNote := "只核第47条触发结构；非普查活动中的同类行为是否触发其他条款不在本条结论内，结论被否定不表示无其他责任。"
     externalFacts := ["行为主体是否为作为统计调查对象的个人",
       "行为是否发生在重大国情国力普查活动中",
       "是否拒绝、阻碍统计调查",
       "是否提供不真实或者不完整的普查资料"] },
   fun subject census refuse untrue =>
     (subject.and census).and (refuse.or untrue)⟩

theorem article47_iff
    (subject census refuse untrue : FactStatus) :
    article47.expected subject census refuse untrue = .established ↔
      subject = .established ∧ census = .established ∧
        (refuse = .established ∨ untrue = .established) := by
  cases subject <;> cases census <;> cases refuse <;> cases untrue <;>
    decide

theorem article47_each_act_independent :
    article47.expected .established .established .established
        .undetermined = .established ∧
      article47.expected .established .established .undetermined
        .established = .established ∧
      article47.expected .established .negated .established
        .established = .negated ∧
      article47.expected .established .undetermined .established
        .negated = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第48条：利用虚假统计资料骗取利益 -/

/-- 第48条结果：取消荣誉称号、追缴物质利益、撤销晋升
职务职级，以及编造虚假统计资料行为依法追究责任的保留。 -/
@[legal_model] structure Article48Result where
  cancelHonor : FactStatus
  recoverBenefit : FactStatus
  revokePromotion : FactStatus
  fabricationLiabilityPreserved : FactStatus
  deriving DecidableEq, Repr

/-- 第48条：违反本法规定，利用虚假统计资料骗取荣誉称号、
物质利益或者职务职级等晋升的，除对其编造虚假统计资料
或者要求他人编造虚假统计资料的行为依法追究法律责任外，
取消荣誉称号，追缴物质利益，撤销晋升的职务职级等。
编造或者要求他人编造的事实与利用虚假统计资料骗取所得
分别入参：责任保留系于编造事实，三项后果系于利用骗取
与各该所得，三类所得并列独立、各自对应一项后果。 -/
@[legal_model] def article48 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → Article48Result) :=
  ⟨{ source := ⟨⟨.registered "cn_05_003", "2024-09-13", 48, "1"⟩,
        "违反本法规定，利用虚假统计资料骗取荣誉称号、物质利益或者职务职级等晋升的，除对其编造虚假统计资料或者要求他人编造虚假统计资料的行为依法追究法律责任外，由作出有关决定的单位或者其上级单位、监察机关取消其荣誉称号，追缴获得的物质利益，撤销晋升的职务职级等"⟩
     methods := [.literal]
     conclusion := "利用虚假统计资料骗取荣誉称号、物质利益、职务职级晋升的，分别对应取消荣誉称号、追缴物质利益、撤销晋升职务职级；编造或者要求他人编造虚假统计资料行为的法律责任保留系于编造事实本身，不因未骗得任何所得而免除，也不由骗得所得单独推出。"
     scopeNote := "只核第48条三项后果与责任保留的触发结构；编造事实与利用骗取所得分别入参，荣誉称号、物质利益与晋升的具体认定及追缴范围属外部事实或者其他规范事项。"
     externalFacts := ["是否编造虚假统计资料或者要求他人编造虚假统计资料",
       "是否违反本法规定利用虚假统计资料骗取荣誉称号、物质利益或者职务职级等晋升",
       "是否骗取荣誉称号",
       "是否骗取物质利益",
       "是否骗取职务职级等晋升"] },
   fun fabrication violation honor benefit promotion =>
     ⟨violation.and honor, violation.and benefit,
      violation.and promotion, fabrication⟩⟩

/-- 第48条四分量肯定充要：三个充要式在最外层并列，
责任保留单独系于编造事实。 -/
theorem article48_consequences_iff
    (fabrication violation honor benefit promotion : FactStatus) :
    ((article48.expected fabrication violation honor benefit
        promotion).cancelHonor = .established ↔
      violation = .established ∧ honor = .established) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).recoverBenefit = .established ↔
      violation = .established ∧ benefit = .established) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).revokePromotion = .established ↔
      violation = .established ∧ promotion = .established) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).fabricationLiabilityPreserved = .established ↔
      fabrication = .established) := by
  cases fabrication <;> cases violation <;> cases honor <;>
    cases benefit <;> cases promotion <;> decide

/-- 第48条四分量否定充要：无荣誉时追缴与撤销的约束
不失效，仅骗物质利益时追缴成立、取消与撤销被否定。 -/
theorem article48_consequences_negated_iff
    (fabrication violation honor benefit promotion : FactStatus) :
    ((article48.expected fabrication violation honor benefit
        promotion).cancelHonor = .negated ↔
      violation = .negated ∨ honor = .negated) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).recoverBenefit = .negated ↔
      violation = .negated ∨ benefit = .negated) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).revokePromotion = .negated ↔
      violation = .negated ∨ promotion = .negated) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).fabricationLiabilityPreserved = .negated ↔
      fabrication = .negated) := by
  cases fabrication <;> cases violation <;> cases honor <;>
    cases benefit <;> cases promotion <;> decide

/-- 第48条四分量未定充要：未定只在无确定反证且至少
一项未定时传播。 -/
theorem article48_consequences_undetermined_iff
    (fabrication violation honor benefit promotion : FactStatus) :
    ((article48.expected fabrication violation honor benefit
        promotion).cancelHonor = .undetermined ↔
      violation ≠ .negated ∧ honor ≠ .negated ∧
        (violation = .undetermined ∨ honor = .undetermined)) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).recoverBenefit = .undetermined ↔
      violation ≠ .negated ∧ benefit ≠ .negated ∧
        (violation = .undetermined ∨ benefit = .undetermined)) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).revokePromotion = .undetermined ↔
      violation ≠ .negated ∧ promotion ≠ .negated ∧
        (violation = .undetermined ∨ promotion = .undetermined)) ∧
    ((article48.expected fabrication violation honor benefit
        promotion).fabricationLiabilityPreserved = .undetermined ↔
      fabrication = .undetermined) := by
  cases fabrication <;> cases violation <;> cases honor <;>
    cases benefit <;> cases promotion <;> decide

theorem article48_each_benefit_independent :
    (article48.expected .undetermined .established .established
        .undetermined .negated).cancelHonor = .established ∧
      (article48.expected .undetermined .established .undetermined
        .established .negated).recoverBenefit = .established ∧
      (article48.expected .undetermined .established .negated
        .undetermined .established).revokePromotion = .established ∧
      (article48.expected .undetermined .established .negated
        .established .negated).cancelHonor = .negated ∧
      (article48.expected .undetermined .established .negated
        .established .negated).recoverBenefit = .established ∧
      (article48.expected .undetermined .established .negated
        .established .negated).revokePromotion = .negated := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 编造事实确立而未利用骗得任何所得时，责任保留成立、
三项后果被否定；骗得所得本身不推出编造责任保留。 -/
theorem article48_liability_preserved_without_benefit :
    (article48.expected .established .negated .negated .negated
        .negated).fabricationLiabilityPreserved = .established ∧
      (article48.expected .established .negated .negated .negated
        .negated).cancelHonor = .negated ∧
      (article48.expected .established .negated .negated .negated
        .negated).recoverBenefit = .negated ∧
      (article48.expected .established .negated .negated .negated
        .negated).revokePromotion = .negated ∧
      (article48.expected .undetermined .established .established
        .established .established).fabricationLiabilityPreserved =
        .undetermined ∧
      (article48.expected .negated .established .negated .established
        .negated).fabricationLiabilityPreserved = .negated ∧
      (article48.expected .negated .established .negated .established
        .negated).recoverBenefit = .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 各分量否定、未定与罚款槽完整刻画

成立充要之外，逐分量补否定与未定全称充要，罚款槽补
任意入参下有值与无值的完整刻画；与触发无关的入参
（如第45条第3款未设置原始记录、统计台账）逐三态
切换结果完全同值。 -/

theorem article41Paragraph1_negated_iff
    (subject violation : FactStatus) :
    ((article41Paragraph1.expected subject violation).1 =
        .negated ↔
      subject = .negated ∨ violation = .negated) ∧
    ((article41Paragraph1.expected subject violation).2 =
        .negated ↔
      subject = .negated ∨ violation = .negated) := by
  cases subject <;> cases violation <;> decide

theorem article41Paragraph1_undetermined_iff
    (subject violation : FactStatus) :
    ((article41Paragraph1.expected subject violation).1 =
        .undetermined ↔
      subject ≠ .negated ∧ violation ≠ .negated ∧
        (subject = .undetermined ∨ violation = .undetermined)) ∧
    ((article41Paragraph1.expected subject violation).2 =
        .undetermined ↔
      subject ≠ .negated ∧ violation ≠ .negated ∧
        (subject = .undetermined ∨ violation = .undetermined)) := by
  cases subject <;> cases violation <;> decide

theorem article41Paragraph2_negated_iff
    (statistician item1 item2 item3 item4 item5 : FactStatus) :
    article41Paragraph2.expected statistician item1 item2 item3
        item4 item5 = .negated ↔
      statistician = .negated ∨
        (item3 = .negated ∧ item4 = .negated ∧
          item5 = .negated) := by
  cases statistician <;> cases item1 <;> cases item2 <;>
    cases item3 <;> cases item4 <;> cases item5 <;> decide

theorem article41Paragraph2_undetermined_iff
    (statistician item1 item2 item3 item4 item5 : FactStatus) :
    article41Paragraph2.expected statistician item1 item2 item3
        item4 item5 = .undetermined ↔
      statistician ≠ .negated ∧
        (item3 ≠ .negated ∨ item4 ≠ .negated ∨
          item5 ≠ .negated) ∧
        ¬(statistician = .established ∧
          (item3 = .established ∨ item4 = .established ∨
            item5 = .established)) ∧
        (statistician = .undetermined ∨ item3 = .undetermined ∨
          item4 = .undetermined ∨ item5 = .undetermined) := by
  cases statistician <;> cases item1 <;> cases item2 <;>
    cases item3 <;> cases item4 <;> cases item5 <;> decide

theorem article43_negated_iff
    (subject stateSecret workSecret : FactStatus) :
    article43.expected subject stateSecret workSecret =
        .negated ↔
      subject = .negated ∨
        (stateSecret = .negated ∧ workSecret = .negated) := by
  cases subject <;> cases stateSecret <;> cases workSecret <;>
    decide

theorem article43_undetermined_iff
    (subject stateSecret workSecret : FactStatus) :
    article43.expected subject stateSecret workSecret =
        .undetermined ↔
      subject ≠ .negated ∧
        (stateSecret ≠ .negated ∨ workSecret ≠ .negated) ∧
        ¬(subject = .established ∧
          (stateSecret = .established ∨
            workSecret = .established)) ∧
        (subject = .undetermined ∨ stateSecret = .undetermined ∨
          workSecret = .undetermined) := by
  cases subject <;> cases stateSecret <;> cases workSecret <;>
    decide

theorem article44Paragraph1_correction_negated_iff
    (subject violation publicOfficial : FactStatus) :
    (article44Paragraph1.expected subject violation
        publicOfficial).correctionAndWarning = .negated ↔
      subject = .negated ∨ violation = .negated := by
  cases subject <;> cases violation <;> cases publicOfficial <;>
    decide

theorem article44Paragraph1_correction_undetermined_iff
    (subject violation publicOfficial : FactStatus) :
    (article44Paragraph1.expected subject violation
        publicOfficial).correctionAndWarning = .undetermined ↔
      subject ≠ .negated ∧ violation ≠ .negated ∧
        (subject = .undetermined ∨ violation = .undetermined) := by
  cases subject <;> cases violation <;> cases publicOfficial <;>
    decide

theorem article44Paragraph1_discipline_negated_iff
    (subject violation publicOfficial : FactStatus) :
    (article44Paragraph1.expected subject violation
        publicOfficial).responsibleDiscipline = .negated ↔
      subject = .negated ∨ violation = .negated ∨
        publicOfficial = .negated := by
  cases subject <;> cases violation <;> cases publicOfficial <;>
    decide

theorem article44Paragraph1_discipline_undetermined_iff
    (subject violation publicOfficial : FactStatus) :
    (article44Paragraph1.expected subject violation
        publicOfficial).responsibleDiscipline = .undetermined ↔
      subject ≠ .negated ∧ violation ≠ .negated ∧
        publicOfficial ≠ .negated ∧
        (subject = .undetermined ∨ violation = .undetermined ∨
          publicOfficial = .undetermined) := by
  cases subject <;> cases violation <;> cases publicOfficial <;>
    decide

theorem article44Paragraph2_fine_complete
    (subject violation severe : FactStatus) :
    (article44Paragraph2.expected subject violation severe =
        some ⟨none, 10000000⟩ ↔
      subject = .established ∧ violation = .established ∧
        severe = .negated) ∧
    (article44Paragraph2.expected subject violation severe =
        some ⟨some 10000000, 50000000⟩ ↔
      subject = .established ∧ violation = .established ∧
        severe = .established) ∧
    (article44Paragraph2.expected subject violation severe =
        none ↔
      subject ≠ .established ∨ violation ≠ .established ∨
        severe = .undetermined) := by
  cases subject <;> cases violation <;> cases severe <;> decide

theorem article44Paragraph3_negated_iff
    (subject violation : FactStatus) :
    (article44Paragraph3.expected subject violation).1 =
        .negated ↔
      subject = .negated ∨ violation = .negated := by
  cases subject <;> cases violation <;> decide

theorem article44Paragraph3_undetermined_iff
    (subject violation : FactStatus) :
    (article44Paragraph3.expected subject violation).1 =
        .undetermined ↔
      subject ≠ .negated ∧ violation ≠ .negated ∧
        (subject = .undetermined ∨ violation = .undetermined) := by
  cases subject <;> cases violation <;> decide

theorem article44Paragraph3_fine_complete
    (subject violation : FactStatus) :
    ((article44Paragraph3.expected subject violation).2 =
        some ⟨none, 1000000⟩ ↔
      subject = .established ∧ violation = .established) ∧
    ((article44Paragraph3.expected subject violation).2 =
        none ↔
      subject ≠ .established ∨ violation ≠ .established) := by
  cases subject <;> cases violation <;> decide

theorem article45Paragraph1_correction_negated_iff
    (subject late noRecords publicOfficial : FactStatus) :
    (article45Paragraph1.expected subject late noRecords
        publicOfficial).correctionAndWarning = .negated ↔
      subject = .negated ∨
        (late = .negated ∧ noRecords = .negated) := by
  cases subject <;> cases late <;> cases noRecords <;>
    cases publicOfficial <;> decide

theorem article45Paragraph1_correction_undetermined_iff
    (subject late noRecords publicOfficial : FactStatus) :
    (article45Paragraph1.expected subject late noRecords
        publicOfficial).correctionAndWarning = .undetermined ↔
      subject ≠ .negated ∧
        (late ≠ .negated ∨ noRecords ≠ .negated) ∧
        ¬(subject = .established ∧
          (late = .established ∨ noRecords = .established)) ∧
        (subject = .undetermined ∨ late = .undetermined ∨
          noRecords = .undetermined) := by
  cases subject <;> cases late <;> cases noRecords <;>
    cases publicOfficial <;> decide

theorem article45Paragraph1_discipline_negated_iff
    (subject late noRecords publicOfficial : FactStatus) :
    (article45Paragraph1.expected subject late noRecords
        publicOfficial).responsibleDiscipline = .negated ↔
      subject = .negated ∨
        (late = .negated ∧ noRecords = .negated) ∨
        publicOfficial = .negated := by
  cases subject <;> cases late <;> cases noRecords <;>
    cases publicOfficial <;> decide

theorem article45Paragraph1_discipline_undetermined_iff
    (subject late noRecords publicOfficial : FactStatus) :
    (article45Paragraph1.expected subject late noRecords
        publicOfficial).responsibleDiscipline = .undetermined ↔
      ¬(subject = .negated ∨
          (late = .negated ∧ noRecords = .negated) ∨
          publicOfficial = .negated) ∧
        ¬(subject = .established ∧
          (late = .established ∨ noRecords = .established) ∧
          publicOfficial = .established) ∧
        (subject = .undetermined ∨ late = .undetermined ∨
          noRecords = .undetermined ∨
          publicOfficial = .undetermined) := by
  cases subject <;> cases late <;> cases noRecords <;>
    cases publicOfficial <;> decide

theorem article45Paragraph2_fine_complete
    (subject late noRecords : FactStatus) :
    (article45Paragraph2.expected subject late noRecords =
        some ⟨none, 5000000⟩ ↔
      subject = .established ∧
        (late = .established ∨ noRecords = .established)) ∧
    (article45Paragraph2.expected subject late noRecords =
        none ↔
      subject ≠ .established ∨
        (late ≠ .established ∧ noRecords ≠ .established)) := by
  cases subject <;> cases late <;> cases noRecords <;> decide

theorem article45Paragraph3_negated_iff
    (subject late noRecords : FactStatus) :
    (article45Paragraph3.expected subject late noRecords).1 =
        .negated ↔
      subject = .negated ∨ late = .negated := by
  cases subject <;> cases late <;> cases noRecords <;> decide

theorem article45Paragraph3_undetermined_iff
    (subject late noRecords : FactStatus) :
    (article45Paragraph3.expected subject late noRecords).1 =
        .undetermined ↔
      subject ≠ .negated ∧ late ≠ .negated ∧
        (subject = .undetermined ∨ late = .undetermined) := by
  cases subject <;> cases late <;> cases noRecords <;> decide

/-- 第45条第3款罚款槽完整刻画：对任意三事实，罚款恰在
主体为个体工商户且迟报成立时给无明文下限、上限
100000分的区间，其余无值；未设置原始记录、统计台账
状态完全不参与。 -/
theorem article45Paragraph3_fine_complete
    (subject late noRecords : FactStatus) :
    ((article45Paragraph3.expected subject late noRecords).2 =
        some ⟨none, 100000⟩ ↔
      subject = .established ∧ late = .established) ∧
    ((article45Paragraph3.expected subject late noRecords).2 =
        none ↔
      subject ≠ .established ∨ late ≠ .established) := by
  cases subject <;> cases late <;> cases noRecords <;> decide

/-- 主体与迟报均成立时，未设置原始记录、统计台账
成立、否定、未定三态下罚款完全同值，含正常设账
但迟报一格。 -/
theorem article45Paragraph3_fine_record_irrelevant :
    (article45Paragraph3.expected .established .established
        .negated).2 = some ⟨none, 100000⟩ ∧
      (article45Paragraph3.expected .established .established
        .undetermined).2 = some ⟨none, 100000⟩ ∧
      (article45Paragraph3.expected .established .established
        .established).2 = some ⟨none, 100000⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article46_proposal_negated_iff
    (believes transferred : FactStatus) :
    (article46.expected believes transferred).proposalDuty =
        .negated ↔
      believes = .negated ∨ transferred = .established := by
  cases believes <;> cases transferred <;> decide

theorem article46_proposal_undetermined_iff
    (believes transferred : FactStatus) :
    (article46.expected believes transferred).proposalDuty =
        .undetermined ↔
      believes ≠ .negated ∧ transferred ≠ .established ∧
        (believes = .undetermined ∨
          transferred = .undetermined) := by
  cases believes <;> cases transferred <;> decide

theorem article46_supervisory_negated_iff
    (believes transferred : FactStatus) :
    (article46.expected believes transferred).supervisoryPath =
        .negated ↔
      believes = .negated ∨ transferred = .negated := by
  cases believes <;> cases transferred <;> decide

theorem article46_supervisory_undetermined_iff
    (believes transferred : FactStatus) :
    (article46.expected believes transferred).supervisoryPath =
        .undetermined ↔
      believes ≠ .negated ∧ transferred ≠ .negated ∧
        (believes = .undetermined ∨
          transferred = .undetermined) := by
  cases believes <;> cases transferred <;> decide

theorem article46_some_route_negated_iff
    (believes transferred : FactStatus) :
    (article46.expected believes transferred).someRouteDuty =
        .negated ↔ believes = .negated := by
  cases believes <;> cases transferred <;> decide

theorem article46_some_route_undetermined_iff
    (believes transferred : FactStatus) :
    (article46.expected believes transferred).someRouteDuty =
        .undetermined ↔ believes = .undetermined := by
  cases believes <;> cases transferred <;> decide

theorem article47_negated_iff
    (subject census refuse untrue : FactStatus) :
    article47.expected subject census refuse untrue =
        .negated ↔
      subject = .negated ∨ census = .negated ∨
        (refuse = .negated ∧ untrue = .negated) := by
  cases subject <;> cases census <;> cases refuse <;>
    cases untrue <;> decide

theorem article47_undetermined_iff
    (subject census refuse untrue : FactStatus) :
    article47.expected subject census refuse untrue =
        .undetermined ↔
      ¬(subject = .negated ∨ census = .negated ∨
          (refuse = .negated ∧ untrue = .negated)) ∧
        ¬(subject = .established ∧ census = .established ∧
          (refuse = .established ∨ untrue = .established)) ∧
        (subject = .undetermined ∨ census = .undetermined ∨
          refuse = .undetermined ∨ untrue = .undetermined) := by
  cases subject <;> cases census <;> cases refuse <;>
    cases untrue <;> decide

end CnLaw.Semantics.Economic.Statistics.PenaltyTiers
