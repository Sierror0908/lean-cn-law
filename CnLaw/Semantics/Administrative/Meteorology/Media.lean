import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国气象法》媒体播发与传播（2016-11-07 第三次修正并施行）

第24条第1款按日检查播发，第25条首句按次检查公开传播，第38条第2项检查同次传播的责任。
仅判断本法所列要件。适时性由外部认定，未查明与已否定分开。金额用分。
原文：https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230714_3162873.html
-/

namespace CnLaw.Semantics.Meteorology.Media
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def art24 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_037", "2016-11-07", .ordinary 24, "1"⟩
  quotation := "各级广播、电视台站和省级人民政府指定的报纸，应当安排专门的时间或者版面，每天播发或者刊登公众气象预报或者灾害性天气警报。"

/-- 单个主体、单日。台站指广播电视台站，指定指省级人民政府指定。
专门时间或版面和当日播刊内容分别核实。 -/
@[legal_model] def dailyBreach (station newspaper designated dedicated forecast warning : FactStatus) :
    FactStatus :=
  (station.or (newspaper.and designated)).and
    (dedicated.and (forecast.or warning)).not

@[legal_model] def dailyRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art24
     methods := [.literal]
     conclusion := "指定仅限定报纸。适格主体须安排专门时间或版面且当日至少播刊两类内容之一。"
     scopeNote := "只查第一款，不查节目质量、调时或增插播。"
     externalFacts := ["台站、报纸及指定身份，专门安排和当日两类内容的播刊记录。"] },
   dailyBreach⟩

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_no (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_yes (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 未作专门安排或当日两类均未播刊，须同时确认主体受本款约束。 -/
theorem dailyBreach_iff (s p d slot f w : FactStatus) :
    dailyBreach s p d slot f w = .established ↔
      (s = .established ∨ p = .established ∧ d = .established) ∧
      (slot = .negated ∨ f = .negated ∧ w = .negated) := by
  simp only [dailyBreach, FactStatus.and_eq_established_iff, or_yes, not_yes, and_no,
    FactStatus.or_eq_negated_iff]

/-- 报纸漏刊时，指定事实待查则违反也待查。 -/
theorem silentPaper (d : FactStatus) :
    dailyBreach .negated .established d .established .negated .negated = d := by
  cases d <;> decide

example : dailyBreach .established .negated .negated .established .negated .established = .negated ∧
    dailyBreach .established .negated .negated .negated .negated .established = .established := by decide

@[legal_source] def art25 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_037", "2016-11-07", .ordinary 25, "1"⟩
  quotation := "广播、电视、报纸、电信等媒体向社会传播气象预报和灾害性天气警报，必须使用气象主管机构所属的气象台站提供的适时气象信息，并标明发布时间和气象台站的名称。通过传播气象信息获得的收益，应当提取一部分支持气象事业的发展。"

/-- 同次传播可含多类内容。媒体包括明列以外经核定的媒体，向社会传播与自行发布分开。 -/
@[legal_model] structure Transmission where
  media : FactStatus
  toPublic : FactStatus
  publicForecast : FactStatus
  otherForecast : FactStatus
  disasterWarning : FactStatus
  /-- 使用气象主管机构所属台站提供的信息。 -/
  stationSource : FactStatus
  timely : FactStatus
  /-- 标明原发布时间和台站名称分别取证。 -/
  timeMarked : FactStatus
  stationNamed : FactStatus

/-- 首句任一要求确定未满足即可认定违反，缺证本身不构成违反。 -/
@[legal_model] def transmissionBreach (t : Transmission) : FactStatus :=
  (t.media.and t.toPublic).and
    (((t.publicForecast.or t.disasterWarning).or t.otherForecast).and
      ((t.stationSource.and t.timely).and (t.timeMarked.and t.stationNamed)).not)

@[legal_model] def transmissionRule : LegalModel (Transmission → FactStatus) :=
  ⟨{ source := art25
     methods := [.literal]
     conclusion := "两类传播对象分别受约束。来源、适时性和两项标注均须满足。"
     scopeNote := "仅首句，不推算传播收益提取比例。"
     assumptions := ["气象预报分公众与其他预报，允许同次传播并存。"]
     externalFacts := ["媒体身份、传播受众及内容、台站隶属和供稿、适时性与标注记录。"] },
   transmissionBreach⟩

theorem transmissionBreach_iff (t : Transmission) :
    transmissionBreach t = .established ↔
      (t.media = .established ∧ t.toPublic = .established) ∧
      ((t.publicForecast = .established ∨ t.disasterWarning = .established) ∨
        t.otherForecast = .established) ∧
      ((t.stationSource = .negated ∨ t.timely = .negated) ∨
        t.timeMarked = .negated ∨ t.stationNamed = .negated) := by
  simp only [transmissionBreach, FactStatus.and_eq_established_iff, or_yes, not_yes, and_no]

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_037", "2016-11-07", .ordinary 38, "1"⟩
  quotation := "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款：\n（一）非法向社会发布公众气象预报、灾害性天气警报的；\n（二）广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的；\n（三）从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的。"

@[legal_source] def art38ii : LawSource.SourceText where
  provision := ⟨.registered "cn_04_037", "2016-11-07", .ordinary 38, "1.2"⟩
  quotation := "（二）广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的；"

/-- 第（二）项责令改正、给予警告的共同触发事实。 -/
@[legal_model] def correctionAndWarning (t : Transmission) : FactStatus :=
  (t.media.and t.toPublic).and ((t.publicForecast.or t.disasterWarning).and
    (t.stationSource.and t.timely).not)

@[legal_model] def responseRule : LegalModel (Transmission → FactStatus) :=
  ⟨{ source := art38ii
     methods := [.literal, .systematic]
     conclusion := "本项仅列公众预报或灾害性天气警报的信息使用义务的违反。成立时有权气象主管机构责令改正并警告。"
     scopeNote := "不推定具体机关管辖权或个案最终处罚。"
     supporting := [⟨art38, .relatedProvision, "规定处理机关及共同后果。"⟩,
       ⟨art25, .relatedProvision, "对应首句的信息使用义务，未列单纯漏标。"⟩]
     externalFacts := ["同次传播的媒体、受众、内容和实际使用的信息。"] },
   correctionAndWarning⟩

theorem correctionAndWarning_iff (t : Transmission) :
    correctionAndWarning t = .established ↔
      (t.media = .established ∧ t.toPublic = .established) ∧
      (t.publicForecast = .established ∨ t.disasterWarning = .established) ∧
      (t.stationSource = .negated ∨ t.timely = .negated) := by
  simp only [correctionAndWarning, FactStatus.and_eq_established_iff, or_yes, not_yes, and_no]

/-- 第（二）项成立必违反第25条首句。 -/
theorem response_implies_breach (t : Transmission) (h : correctionAndWarning t = .established) :
    transmissionBreach t = .established := by
  obtain ⟨hm, hc, hs⟩ := (correctionAndWarning_iff t).mp h
  exact (transmissionBreach_iff t).mpr ⟨hm, .inl hc, .inl hs⟩

/-- 信息使用合规时即使漏标也不触发本项。 -/
theorem properSource (t : Transmission) (hs : t.stationSource = .established)
    (ht : t.timely = .established) : correctionAndWarning t = .negated := by
  unfold correctionAndWarning
  rw [hs, ht]
  cases t.media.and t.toPublic <;> cases t.publicForecast.or t.disasterWarning <;> decide

/-- 变量分别表示来源、适时、时间标注、台站标注。 -/
@[legal_auxiliary "仅为合成回归提供固定公众预报场景，不作法律判断"]
private def sample (s a b c : FactStatus) : Transmission :=
  ⟨.established, .established, .established, .negated, .negated, s, a, b, c⟩

/-- 同一公众预报仅漏标发布时间，给出逆命题的反例。 -/
theorem missingTimeOnly :
    let t : Transmission := ⟨.established, .established, .established, .negated, .negated,
      .established, .established, .negated, .established⟩
    transmissionBreach t = .established ∧ correctionAndWarning t = .negated := by decide

/-- 只传播其他预报时，不能仅由第25条违反推出第38条第二项成立。 -/
example :
    let t := { sample .negated .established .established .established with
      publicForecast := .negated, otherForecast := .established }
    transmissionBreach t = .established ∧ correctionAndWarning t = .negated := by decide

/-- 0 表示不并罚。返回值表示本项成立且金额可选，未定状态不作为授权。 -/
@[legal_model] def fineChoice (t : Transmission) (fen : Nat) : FactStatus :=
  (correctionAndWarning t).and (.ofBool (accepts (.band true 0 50000) fen))

@[legal_model] def fineRule : LegalModel (Transmission → Nat → FactStatus) :=
  ⟨{ source := art38
     methods := [.literal]
     conclusion := "可以并处保留不罚款选项，五万元以下含本数，不免除改正与警告。"
     scopeNote := "只检查第二项的并处罚款选择，不作裁量基准。"
     supporting := [⟨art38ii, .relatedProvision, "限定媒体传播行为。"⟩]
     assumptions := ["按分计，零表示不并处罚款。"]
     externalFacts := ["传播事实和拟并处罚款金额。"] }, fineChoice⟩

theorem fineChoice_iff (t : Transmission) (n : Nat) :
    fineChoice t n = .established ↔ correctionAndWarning t = .established ∧
      (n = 0 ∨ 1 ≤ n ∧ n ≤ 5000000) := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [fineChoice, FactStatus.and_eq_established_iff, h, accepts_band]

theorem unresolvedFine (t : Transmission) (h : correctionAndWarning t = .undetermined)
    (n : Nat) (hn : n ≤ 5000000) : fineChoice t n = .undetermined := by
  have ha : accepts (.band true 0 50000) n = true := by
    rw [accepts_band]
    simp
    omega
  rw [fineChoice, h, ha]
  rfl

example : correctionAndWarning (sample .established .undetermined .established .established) =
    .undetermined ∧
    fineChoice (sample .established .negated .established .established) 0 = .established ∧
    fineChoice (sample .established .negated .established .established) 1 = .established ∧
    fineChoice (sample .established .negated .established .established) 4999999 = .established ∧
    fineChoice (sample .established .negated .established .established) 5000000 = .established ∧
    fineChoice (sample .established .negated .established .established) 5000001 = .negated := by decide

section NormVerifyProjections

@[legal_model, legal_non_action] inductive MediaNormClause where
  | nvArt24P1R1
  | nvArt24P2R1
  | nvArt24P3R1
  | nvArt24P3R2
  | nvArt25P1R1
  | nvArt25P1R2
  | nvArt38P1R1
  | nvArt38P1R2
  | nvArt38P1R3
  | nvArt38P1R4
  | nvArt38P1FullItem1
  | nvArt38P1FullItem2
  | nvArt38P1FullItem3
  deriving DecidableEq

@[legal_model] def nvArt24P1R1Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 24 "1"
    "各级广播、电视台站和省级人民政府指定的报纸，应当安排专门的时间或者版面，每天播发或者刊登公众气象预报或者灾害性天气警报。").literalModel
    "第24条（1）条文规范语义映射。"
    "仅承接第24条（1）对应条文原文。"
    [.nvArt24P1R1]
@[legal_model] def nvArt24P1R1Map : LegalModel.EnumerationMapping nvArt24P1R1Model :=
  nvArt24P1R1Model.mapSingleExplicit "各级广播、电视台站和省级人民政府指定的报纸，应当安排专门的时间或者版面，每天播发或者刊登公众气象预报或者灾害性天气警报" [.nvArt24P1R1]
@[norm_projection] def nvArt24P1R1Projection : LegalModel.EnumerationProjection nvArt24P1R1Model :=
  nvArt24P1R1Map.statement .duty "各级广播、电视台站和省级人民政府指定的报纸"
    (decode := nvArt24P1R1Map.decodeExact "应当安排专门的时间或者版面，每天播发或者刊登公众气象预报或者灾害性天气警报" "各级广播、电视台站和省级人民政府指定的报纸，应当安排专门的时间或者版面，每天播发或者刊登公众气象预报或者灾害性天气警报")
    (proceduralTiming := some "每天")

@[legal_model] def nvArt24P2R1Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 24 "2"
    "各级气象主管机构所属的气象台站应当保证其制作的气象预报节目的质量。").literalModel
    "第24条（2）条文规范语义映射。"
    "仅承接第24条（2）对应条文原文。"
    [.nvArt24P2R1]
@[legal_model] def nvArt24P2R1Map : LegalModel.EnumerationMapping nvArt24P2R1Model :=
  nvArt24P2R1Model.mapSingleExplicit "各级气象主管机构所属的气象台站应当保证其制作的气象预报节目的质量" [.nvArt24P2R1]
@[norm_projection] def nvArt24P2R1Projection : LegalModel.EnumerationProjection nvArt24P2R1Model :=
  nvArt24P2R1Map.statement .duty "各级气象主管机构所属的气象台站"
    (decode := nvArt24P2R1Map.decodeExact "应当保证其制作的气象预报节目的质量" "各级气象主管机构所属的气象台站应当保证其制作的气象预报节目的质量")

@[legal_model] def nvArt24P3R1Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 24 "3"
    "广播、电视播出单位改变气象预报节目播发时间安排的，应当事先征得有关气象台站的同意；").literalModel
    "第24条（3）条文规范语义映射。"
    "仅承接第24条（3）对应条文原文。"
    [.nvArt24P3R1]
@[legal_model] def nvArt24P3R1Map : LegalModel.EnumerationMapping nvArt24P3R1Model :=
  nvArt24P3R1Model.mapSingleExplicit "广播、电视播出单位改变气象预报节目播发时间安排的，应当事先征得有关气象台站的同意" [.nvArt24P3R1]
@[norm_projection] def nvArt24P3R1Projection : LegalModel.EnumerationProjection nvArt24P3R1Model :=
  nvArt24P3R1Map.statement .procedure "广播、电视播出单位"
    (decode := nvArt24P3R1Map.decodeExact "改变气象预报节目播发时间安排的，应当事先征得有关气象台站的同意" "广播、电视播出单位改变气象预报节目播发时间安排的，应当事先征得有关气象台站的同意")
    (prerequisites := ["改变气象预报节目播发时间安排"])
    (proceduralTiming := some "事先")

@[legal_model] def nvArt24P3R2Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 24 "3"
    "对国计民生可能产生重大影响的灾害性天气警报和补充、订正的气象预报，应当及时增播或者插播。").literalModel
    "第24条（3）条文规范语义映射。"
    "仅承接第24条（3）对应条文原文。"
    [.nvArt24P3R2]
@[legal_model] def nvArt24P3R2Map : LegalModel.EnumerationMapping nvArt24P3R2Model :=
  nvArt24P3R2Model.mapSingleExplicit "对国计民生可能产生重大影响的灾害性天气警报和补充、订正的气象预报，应当及时增播或者插播" [.nvArt24P3R2]
@[norm_projection] def nvArt24P3R2Projection : LegalModel.EnumerationProjection nvArt24P3R2Model :=
  nvArt24P3R2Map.statement .duty "广播、电视播出单位"
    (decode := nvArt24P3R2Map.decodeExact "对国计民生可能产生重大影响的灾害性天气警报和补充、订正的气象预报，应当及时增播或者插播" "对国计民生可能产生重大影响的灾害性天气警报和补充、订正的气象预报，应当及时增播或者插播")
    (prerequisites := ["对国计民生可能产生重大影响"])
    (proceduralTiming := some "及时")

@[legal_model] def nvArt25P1R1Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 25 "1"
    "广播、电视、报纸、电信等媒体向社会传播气象预报和灾害性天气警报，必须使用气象主管机构所属的气象台站提供的适时气象信息，并标明发布时间和气象台站的名称。").literalModel
    "第25条（1）条文规范语义映射。"
    "仅承接第25条（1）对应条文原文。"
    [.nvArt25P1R1]
@[legal_model] def nvArt25P1R1Map : LegalModel.EnumerationMapping nvArt25P1R1Model :=
  nvArt25P1R1Model.mapSingleExplicit "广播、电视、报纸、电信等媒体向社会传播气象预报和灾害性天气警报，必须使用气象主管机构所属的气象台站提供的适时气象信息，并标明发布时间和气象台站的名称"
  [.nvArt25P1R1]
@[norm_projection] def nvArt25P1R1Projection : LegalModel.EnumerationProjection nvArt25P1R1Model :=
  nvArt25P1R1Map.statement .duty "广播、电视、报纸、电信等媒体"
    (decode := nvArt25P1R1Map.decodeExact "向社会传播气象预报和灾害性天气警报必须使用气象主管机构所属的气象台站提供的适时气象信息，并标明发布时间和气象台站的名称" "广播、电视、报纸、电信等媒体向社会传播气象预报和灾害性天气警报，必须使用气象主管机构所属的气象台站提供的适时气象信息，并标明发布时间和气象台站的名称")
    (prerequisites := ["向社会传播气象预报和灾害性天气警报"])

@[legal_model] def nvArt25P1R2Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 25 "1"
    "通过传播气象信息获得的收益，应当提取一部分支持气象事业的发展。").literalModel
    "第25条（1）条文规范语义映射。"
    "仅承接第25条（1）对应条文原文。"
    [.nvArt25P1R2]
@[legal_model] def nvArt25P1R2Map : LegalModel.EnumerationMapping nvArt25P1R2Model :=
  nvArt25P1R2Model.mapSingleExplicit "通过传播气象信息获得的收益，应当提取一部分支持气象事业的发展" [.nvArt25P1R2]
@[norm_projection] def nvArt25P1R2Projection : LegalModel.EnumerationProjection nvArt25P1R2Model :=
  nvArt25P1R2Map.statement .duty "通过传播气象信息获得收益的主体"
    (decode := nvArt25P1R2Map.decodeExact "应当提取一部分收益支持气象事业的发展" "通过传播气象信息获得的收益，应当提取一部分支持气象事业的发展")
    (prerequisites := ["通过传播气象信息获得收益"])
    (quantityConstraint := some "一部分")

@[legal_model] def nvArt38P1R1Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 38 "1"
    "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款：").literalModel
    "第38条（1）条文规范语义映射。"
    "仅承接第38条（1）对应条文原文。"
    [.nvArt38P1R1]
@[legal_model] def nvArt38P1R1Map : LegalModel.EnumerationMapping nvArt38P1R1Model :=
  nvArt38P1R1Model.mapSingleExplicit "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款" [.nvArt38P1R1]
@[norm_projection] def nvArt38P1R1Projection : LegalModel.EnumerationProjection nvArt38P1R1Model :=
  nvArt38P1R1Map.statement .penalty "有关气象主管机构"
    (decode := nvArt38P1R1Map.decodeExact "按照权限责令改正，给予警告，可以并处五万元以下的罚款" "违反本法规定，有下列行为之一的，由有关气象主管机构按照权限责令改正，给予警告，可以并处五万元以下的罚款")
    (prerequisites := ["违反本法规定", "有本条所列行为之一"])
    (quantityConstraint := some "五万元以下")

@[legal_model] def nvArt38P1R2Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 38 "1.1"
    "（一）非法向社会发布公众气象预报、灾害性天气警报的；").literalModel
    "第38条（1.1）条文规范语义映射。"
    "仅承接第38条（1.1）对应条文原文。"
    [.nvArt38P1R2]
@[legal_model] def nvArt38P1R2Map : LegalModel.EnumerationMapping nvArt38P1R2Model :=
  nvArt38P1R2Model.mapSingleExplicit "非法向社会发布公众气象预报、灾害性天气警报的" [.nvArt38P1R2]
@[norm_projection] def nvArt38P1R2Projection : LegalModel.EnumerationProjection nvArt38P1R2Model :=
  nvArt38P1R2Map.statement .prohibition "任何单位或个人"
    (decode := nvArt38P1R2Map.decodeExact "不得非法向社会发布公众气象预报、灾害性天气警报" "非法向社会发布公众气象预报、灾害性天气警报的")

@[legal_model] def nvArt38P1R3Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 38 "1.2"
    "（二）广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的；").literalModel
    "第38条（1.2）条文规范语义映射。"
    "仅承接第38条（1.2）对应条文原文。"
    [.nvArt38P1R3]
@[legal_model] def nvArt38P1R3Map : LegalModel.EnumerationMapping nvArt38P1R3Model :=
  nvArt38P1R3Model.mapSingleExplicit "广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的" [.nvArt38P1R3]
@[norm_projection] def nvArt38P1R3Projection : LegalModel.EnumerationProjection nvArt38P1R3Model :=
  nvArt38P1R3Map.statement .duty "广播、电视、报纸、电信等媒体"
    (decode := nvArt38P1R3Map.decodeExact "向社会传播公众气象预报、灾害性天气警报时，应当使用气象主管机构所属的气象台站提供的适时气象信息" "广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的")
    (prerequisites := ["向社会传播公众气象预报、灾害性天气警报"])

@[legal_model] def nvArt38P1R4Model : LegalModel (List MediaNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_037", "2016-11-07"⟩ 38 "1.3"
    "（三）从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的。").literalModel
    "第38条（1.3）条文规范语义映射。"
    "仅承接第38条（1.3）对应条文原文。"
    [.nvArt38P1R4]
@[legal_model] def nvArt38P1R4Map : LegalModel.EnumerationMapping nvArt38P1R4Model :=
  nvArt38P1R4Model.mapSingleExplicit "从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的" [.nvArt38P1R4]
@[norm_projection] def nvArt38P1R4Projection : LegalModel.EnumerationProjection nvArt38P1R4Model :=
  nvArt38P1R4Map.statement .duty "从事大气环境影响评价的单位"
    (decode := nvArt38P1R4Map.decodeExact "进行工程建设项目大气环境影响评价时，使用的气象资料应当符合国家气象技术标准" "从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的")
    (prerequisites := ["进行工程建设项目大气环境影响评价"])

@[legal_model] def nvArt38P1FullItemsModel : LegalModel (List MediaNormClause) :=
  art38.literalModel
    "第38条第1款三项列举违法行为完整映射。"
    "仅承接第38条第1款全段三项列举原文映射。"
    [.nvArt38P1FullItem1, .nvArt38P1FullItem2, .nvArt38P1FullItem3]
@[legal_model] def nvArt38P1FullItemsMap : LegalModel.EnumerationMapping nvArt38P1FullItemsModel :=
  nvArt38P1FullItemsModel.mapAtoms [
    ("（一）非法向社会发布公众气象预报、灾害性天气警报的", .nvArt38P1FullItem1),
    ("（二）广播、电视、报纸、电信等媒体向社会传播公众气象预报、灾害性天气警报，不使用气象主管机构所属的气象台站提供的适时气象信息的", .nvArt38P1FullItem2),
    ("（三）从事大气环境影响评价的单位进行工程建设项目大气环境影响评价时，使用的气象资料不符合国家气象技术标准的", .nvArt38P1FullItem3)
  ]

end NormVerifyProjections

end CnLaw.Semantics.Meteorology.Media
