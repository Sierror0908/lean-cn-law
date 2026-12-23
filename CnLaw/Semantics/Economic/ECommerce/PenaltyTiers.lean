import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子商务法》第76、77、78、79、
# 第80条第1款、82、83条 · 平台与经营者罚款档次

2018年8月31日通过，2019年1月1日起施行，全法共89条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S052）。

本专题只核七条：第76条第1款列举公示与用户信息
行为一万元以下罚款及平台经营者转致第81条第1款、
第2款平台经营者对违反前款的平台内经营者未采取
必要措施二万元以上十万元以下罚款；第77条违反
第18条第1款提供搜索结果或者违反第19条搭售
五万元以上二十万元以下、情节严重二十万元以上
五十万元以下罚款；第78条押金退还三类行为同档
罚款；第79条个人信息保护或者网络安全保障义务
转致网络安全法等规定处罚；第80条第1款平台
经营者四类行为逾期不改正二万元以上十万元以下、
情节严重十万元以上五十万元以下罚款并停业整顿；
第82条不合理限制、附加不合理条件或者收取
不合理费用五万元以上五十万元以下、情节严重
五十万元以上二百万元以下罚款；第83条未采取
必要措施、未尽资质资格审核义务或者未尽安全
保障义务同档罚款并情节严重时停业整顿。

既有登记第81条（固定罚款模块）与第84条不重证，
故本专题不含第81、84条；第80条第2款另有规定
依照其规定不在本专题结论内。第76条第1款与
第80条第1款列举的各项行为在镜像中以条件短语
逐项给出，外部事实逐项写明完整限定语，不以
裸类别名代替。

金额约定：罚款区间界限均以整数分计，档次含
本数；「一万元以下」下限为零，表示条文未设
最低罚款额，不表示必然处零元罚款。情节严重
改变罚款档次时，情节严重未定使区间无结果，
不以普通档冒充。并列触发情形各有独立三态
入参，已确立分支不被其他分支未定污染。区间
无结果只表示本条触发未成立或者尚不能确定，
不编码为零罚款。责令限期改正、没收违法所得
等非金额后果不在本专题结论内；停业整顿与
转致处罚只核触发结论，不建模为必然执行。
-/

namespace CnLaw.Semantics.Economic.ECommerce.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floorCents : Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-- 附带转致处罚触发结论的罚款结果。转致结论为
三态：确立表示条文规定的转致处罚触发成立，
被否定表示该触发不成立，未定表示尚不能确定。 -/
@[legal_model] structure FineOrReferralResult where
  fine : Option FineRange
  referral : FactStatus
  deriving DecidableEq, Repr

/-- 附带停业整顿触发结论的罚款结果。停业整顿
结论为三态，确立表示条文规定的停业整顿触发
成立。 -/
@[legal_model] structure ShutdownFineResult where
  fine : Option FineRange
  shutdown : FactStatus
  deriving DecidableEq, Repr

/-! ## 第76条第1款：公示与用户信息行为 -/

@[legal_model] def article76Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FineOrReferralResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 76, "1"⟩,
        "电子商务经营者违反本法规定，有下列行为之一的，由市场监督管理部门责令限期改正，可以处一万元以下的罚款，对其中的电子商务平台经营者，依照本法第八十一条第一款的规定处罚："⟩
     methods := [.literal]
     conclusion := "三类列举行为任一确立且行为人不是电子商务平台经营者时，罚款为一万元以下；行为人是电子商务平台经营者时转致第八十一条第一款处罚，本款罚款无结果。"
     scopeNote := "只核第76条第1款一万元以下罚款与平台经营者转致第八十一条第一款的触发；责令限期改正不在本结论内；平台身份未定且行为确立时罚款与转致均不能确定，不以普通经营者档冒充。"
     externalFacts := ["是否未在首页显著位置公示营业执照信息、行政许可信息、属于不需要办理市场主体登记情形等信息，或者上述信息的链接标识",
       "是否未在首页显著位置持续公示终止电子商务的有关信息",
       "是否未明示用户信息查询、更正、删除以及用户注销的方式、程序，或者对用户信息查询、更正、删除以及用户注销设置不合理条件",
       "行为人是否为电子商务平台经营者"] },
   fun conduct1 conduct2 conduct3 isPlatform =>
     match (conduct1.or conduct2).or conduct3, isPlatform with
     | .established, .negated => ⟨some ⟨0, 1000000⟩, .negated⟩
     | .established, .established => ⟨none, .established⟩
     | .established, .undetermined => ⟨none, .undetermined⟩
     | .negated, _ => ⟨none, .negated⟩
     | .undetermined, _ => ⟨none, .undetermined⟩⟩

theorem article76Paragraph1_each_conduct_independent :
    article76Paragraph1.expected .established .undetermined .undetermined
        .negated = ⟨some ⟨0, 1000000⟩, .negated⟩ ∧
      article76Paragraph1.expected .undetermined .established .undetermined
        .negated = ⟨some ⟨0, 1000000⟩, .negated⟩ ∧
      article76Paragraph1.expected .undetermined .undetermined .established
        .negated = ⟨some ⟨0, 1000000⟩, .negated⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article76Paragraph1_platform_referral :
    article76Paragraph1.expected .established .negated .negated
        .established = ⟨none, .established⟩ ∧
      article76Paragraph1.expected .negated .established .negated
        .established = ⟨none, .established⟩ ∧
      article76Paragraph1.expected .established .negated .negated
        .undetermined = ⟨none, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article76Paragraph1_gates :
    article76Paragraph1.expected .negated .negated .negated
        .negated = ⟨none, .negated⟩ ∧
      article76Paragraph1.expected .negated .negated .negated
        .established = ⟨none, .negated⟩ ∧
      article76Paragraph1.expected .undetermined .negated .negated
        .negated = ⟨none, .undetermined⟩ ∧
      article76Paragraph1.expected .undetermined .negated .negated
        .established = ⟨none, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article76Paragraph1_fine_ceiling (c1 c2 c3 p : FactStatus)
    (range : FineRange)
    (h : (article76Paragraph1.expected c1 c2 c3 p).fine = some range) :
    range = ⟨0, 1000000⟩ := by
  cases hc : (c1.or c2).or c3 <;> cases hp : p <;>
    simp [article76Paragraph1, hc, hp] at h
  exact h.symm

/-! ## 第76条第2款：平台未采取必要措施 -/

@[legal_model] def article76Paragraph2 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 76, "2"⟩,
        "电子商务平台经营者对违反前款规定的平台内经营者未采取必要措施的，由市场监督管理部门责令限期改正，可以处二万元以上十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者对违反前款规定的平台内经营者未采取必要措施确立时，罚款为二万元以上十万元以下。"
     scopeNote := "只核第76条第2款罚款区间；责令限期改正不在本结论内；未采取必要措施被否定或者未定时区间无结果，不编码为零罚款。"
     externalFacts := ["电子商务平台经营者是否对违反前款规定的平台内经营者未采取必要措施"] },
   fun failure =>
     match failure with
     | .established => some ⟨2000000, 10000000⟩
     | _ => none⟩

theorem article76Paragraph2_established :
    article76Paragraph2.expected .established =
      some ⟨2000000, 10000000⟩ := rfl

theorem article76Paragraph2_gates :
    article76Paragraph2.expected .negated = none ∧
      article76Paragraph2.expected .undetermined = none := by
  exact ⟨rfl, rfl⟩

theorem article76Paragraph2_range_bounds (failure : FactStatus)
    (range : FineRange)
    (h : article76Paragraph2.expected failure = some range) :
    range.floorCents = 2000000 ∧ range.ceilingCents = 10000000 ∧
      range.ceilingCents = 5 * range.floorCents := by
  match failure with
  | .established =>
      have : range = ⟨2000000, 10000000⟩ := Option.some.inj h.symm
      rw [this]
      exact ⟨rfl, rfl, rfl⟩
  | .negated => cases h
  | .undetermined => cases h

theorem article76Paragraph2_above_paragraph1_ceiling :
    (2000000 : Nat) > 1000000 ∧
      article76Paragraph2.expected .established =
        some ⟨2000000, 10000000⟩ ∧
      article76Paragraph1.expected .established .negated .negated
        .negated = ⟨some ⟨0, 1000000⟩, .negated⟩ := by
  exact ⟨by decide, rfl, rfl⟩

/-! ## 第77条：搜索结果与搭售 -/

@[legal_model] def article77 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 77, "1"⟩,
        "电子商务经营者违反本法第十八条第一款规定提供搜索结果，或者违反本法第十九条规定搭售商品、服务的，由市场监督管理部门责令限期改正，没收违法所得，可以并处五万元以上二十万元以下的罚款；情节严重的，并处二十万元以上五十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反第十八条第一款提供搜索结果或者违反第十九条搭售商品、服务任一确立时，普通档罚款五万元以上二十万元以下，情节严重档二十万元以上五十万元以下。"
     scopeNote := "只核第77条罚款区间；责令限期改正、没收违法所得不在本结论内；情节严重未定时区间无结果，不以普通档冒充。"
     externalFacts := ["是否违反本法第十八条第一款规定提供搜索结果",
       "是否违反本法第十九条规定搭售商品、服务",
       "是否情节严重"] },
   fun search bundling serious =>
     match search.or bundling, serious with
     | .established, .negated => some ⟨5000000, 20000000⟩
     | .established, .established => some ⟨20000000, 50000000⟩
     | _, _ => none⟩

theorem article77_each_conduct_independent :
    article77.expected .established .undetermined .negated =
        some ⟨5000000, 20000000⟩ ∧
      article77.expected .undetermined .established .negated =
        some ⟨5000000, 20000000⟩ ∧
      article77.expected .established .undetermined .established =
        some ⟨20000000, 50000000⟩ ∧
      article77.expected .undetermined .established .established =
        some ⟨20000000, 50000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article77_tiers_meet :
    article77.expected .established .negated .negated =
        some ⟨5000000, 20000000⟩ ∧
      article77.expected .established .negated .established =
        some ⟨20000000, 50000000⟩ := by
  exact ⟨rfl, rfl⟩

theorem article77_gates :
    article77.expected .established .negated .undetermined = none ∧
      article77.expected .negated .negated .negated = none ∧
      article77.expected .negated .negated .established = none ∧
      article77.expected .undetermined .negated .negated = none ∧
      article77.expected .undetermined .negated .established = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article77_serious_floor_is_normal_ceiling
    (normal seriousRange : FineRange)
    (hn : article77.expected .established .negated .negated =
      some normal)
    (hs : article77.expected .established .negated .established =
      some seriousRange) :
    seriousRange.floorCents = normal.ceilingCents ∧
      normal.floorCents < normal.ceilingCents ∧
      seriousRange.floorCents < seriousRange.ceilingCents := by
  have h1 : normal = ⟨5000000, 20000000⟩ := Option.some.inj hn.symm
  have h2 : seriousRange = ⟨20000000, 50000000⟩ := Option.some.inj hs.symm
  rw [h1, h2]
  exact ⟨rfl, by decide, by decide⟩

/-! ## 第78条：押金退还 -/

@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 78, "1"⟩,
        "电子商务经营者违反本法第二十一条规定，未向消费者明示押金退还的方式、程序，对押金退还设置不合理条件，或者不及时退还押金的，由有关主管部门责令限期改正，可以处五万元以上二十万元以下的罚款；情节严重的，处二十万元以上五十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "未明示押金退还方式程序、对押金退还设置不合理条件或者不及时退还押金任一确立时，普通档罚款五万元以上二十万元以下，情节严重档二十万元以上五十万元以下。"
     scopeNote := "只核第78条罚款区间；责令限期改正不在本结论内；情节严重未定时区间无结果，不以普通档冒充；本条无没收违法所得，与第77条不同。"
     externalFacts := ["是否违反本法第二十一条规定未向消费者明示押金退还的方式、程序",
       "是否对押金退还设置不合理条件",
       "是否不及时退还押金",
       "是否情节严重"] },
   fun undisclosed unreasonable delay serious =>
     match (undisclosed.or unreasonable).or delay, serious with
     | .established, .negated => some ⟨5000000, 20000000⟩
     | .established, .established => some ⟨20000000, 50000000⟩
     | _, _ => none⟩

theorem article78_each_conduct_independent :
    article78.expected .established .undetermined .undetermined .negated =
        some ⟨5000000, 20000000⟩ ∧
      article78.expected .undetermined .established .undetermined .negated =
        some ⟨5000000, 20000000⟩ ∧
      article78.expected .undetermined .undetermined .established .negated =
        some ⟨5000000, 20000000⟩ ∧
      article78.expected .undetermined .undetermined .established
        .established = some ⟨20000000, 50000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article78_same_tiers_as_article77 :
    article78.expected .established .negated .negated .negated =
        article77.expected .established .negated .negated ∧
      article78.expected .established .negated .negated .established =
        article77.expected .established .negated .established := by
  exact ⟨rfl, rfl⟩

theorem article78_gates :
    article78.expected .established .negated .negated .undetermined =
        none ∧
      article78.expected .negated .negated .negated .negated = none ∧
      article78.expected .negated .negated .negated .established = none ∧
      article78.expected .undetermined .negated .negated .negated = none ∧
      article78.expected .undetermined .negated .negated .established =
        none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article78_serious_floor_is_normal_ceiling
    (normal seriousRange : FineRange)
    (hn : article78.expected .established .negated .negated .negated =
      some normal)
    (hs : article78.expected .established .negated .negated .established =
      some seriousRange) :
    seriousRange.floorCents = normal.ceilingCents ∧
      seriousRange.ceilingCents = 50000000 := by
  have h1 : normal = ⟨5000000, 20000000⟩ := Option.some.inj hn.symm
  have h2 : seriousRange = ⟨20000000, 50000000⟩ := Option.some.inj hs.symm
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-! ## 第79条：转致网络安全法等规定 -/

@[legal_model] def article79 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 79, "1"⟩,
        "电子商务经营者违反法律、行政法规有关个人信息保护的规定，或者不履行本法第三十条和有关法律、行政法规规定的网络安全保障义务的，依照《中华人民共和国网络安全法》等法律、行政法规的规定处罚。"⟩
     methods := [.literal]
     conclusion := "违反个人信息保护规定或者不履行网络安全保障义务任一确立时，转致网络安全法等法律、行政法规的规定处罚的触发成立。"
     scopeNote := "只核第79条转致处罚触发，不建模网络安全法等被转致规定的具体处罚；两类行为均被否定时触发不成立，一类未定另一类被否定时触发未定。"
     externalFacts := ["是否违反法律、行政法规有关个人信息保护的规定",
       "是否不履行本法第三十条和有关法律、行政法规规定的网络安全保障义务"] },
   fun privacy security => privacy.or security⟩

theorem article79_each_conduct_independent :
    article79.expected .established .undetermined = .established ∧
      article79.expected .undetermined .established = .established ∧
      article79.expected .established .negated = .established ∧
      article79.expected .negated .established = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article79_gates :
    article79.expected .negated .negated = .negated ∧
      article79.expected .undetermined .negated = .undetermined ∧
      article79.expected .negated .undetermined = .undetermined ∧
      article79.expected .undetermined .undetermined = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article79_established_iff (privacy security : FactStatus) :
    article79.expected privacy security = .established ↔
      privacy = .established ∨ security = .established := by
  match privacy, security with
  | .established, .established => decide
  | .established, .negated => decide
  | .established, .undetermined => decide
  | .negated, .established => decide
  | .negated, .negated => decide
  | .negated, .undetermined => decide
  | .undetermined, .established => decide
  | .undetermined, .negated => decide
  | .undetermined, .undetermined => decide

theorem article79_negated_iff (privacy security : FactStatus) :
    article79.expected privacy security = .negated ↔
      privacy = .negated ∧ security = .negated := by
  match privacy, security with
  | .established, .established => decide
  | .established, .negated => decide
  | .established, .undetermined => decide
  | .negated, .established => decide
  | .negated, .negated => decide
  | .negated, .undetermined => decide
  | .undetermined, .established => decide
  | .undetermined, .negated => decide
  | .undetermined, .undetermined => decide

/-! ## 第80条第1款：平台核验登记等义务 -/

@[legal_model] def article80Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → ShutdownFineResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 80, "1"⟩,
        "电子商务平台经营者有下列行为之一的，由有关主管部门责令限期改正；逾期不改正的，处二万元以上十万元以下的罚款；情节严重的，责令停业整顿，并处十万元以上五十万元以下的罚款："⟩
     methods := [.literal]
     conclusion := "四类列举行为任一确立时，逾期不改正档罚款二万元以上十万元以下，情节严重档十万元以上五十万元以下并停业整顿触发成立；情节严重档按独立读法不以逾期不改正为前提，此为解释前提，待法学复核。"
     scopeNote := "只核第80条第1款罚款区间与停业整顿触发；情节严重情形是否须先逾期不改正，条文未明示，本模型按独立读法处理（严重档不以逾期为前提），该解释前提待法学复核，不冒充条文已定；责令限期改正与第2款另有规定依照其规定不在本结论内；未逾期且情节不严重时只有责令改正、罚款无结果；情节严重未定时罚款与停业整顿均不能确定，不以逾期档冒充。"
     externalFacts := ["是否不履行本法第二十七条规定的核验、登记义务",
       "是否不按照本法第二十八条规定向市场监督管理部门、税务部门报送有关信息",
       "是否不按照本法第二十九条规定对违法情形采取必要的处置措施，或者未向有关主管部门报告",
       "是否不履行本法第三十一条规定的商品和服务信息、交易信息保存义务",
       "是否逾期不改正",
       "是否情节严重"] },
   fun c1 c2 c3 c4 overdue serious =>
     match ((c1.or c2).or c3).or c4, serious, overdue with
     | .established, .established, _ =>
         ⟨some ⟨10000000, 50000000⟩, .established⟩
     | .established, .negated, .established =>
         ⟨some ⟨2000000, 10000000⟩, .negated⟩
     | .established, .negated, .negated => ⟨none, .negated⟩
     | .established, .negated, .undetermined => ⟨none, .negated⟩
     | .established, .undetermined, _ => ⟨none, .undetermined⟩
     | .negated, _, _ => ⟨none, .negated⟩
     | .undetermined, _, _ => ⟨none, .undetermined⟩⟩

theorem article80Paragraph1_each_conduct_independent :
    article80Paragraph1.expected .established .undetermined .undetermined
        .undetermined .established .negated =
        ⟨some ⟨2000000, 10000000⟩, .negated⟩ ∧
      article80Paragraph1.expected .undetermined .established .undetermined
        .undetermined .established .negated =
        ⟨some ⟨2000000, 10000000⟩, .negated⟩ ∧
      article80Paragraph1.expected .undetermined .undetermined .established
        .undetermined .established .negated =
        ⟨some ⟨2000000, 10000000⟩, .negated⟩ ∧
      article80Paragraph1.expected .undetermined .undetermined .undetermined
        .established .established .negated =
        ⟨some ⟨2000000, 10000000⟩, .negated⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article80Paragraph1_serious_tier_and_shutdown :
    article80Paragraph1.expected .established .negated .negated .negated
        .negated .established =
        ⟨some ⟨10000000, 50000000⟩, .established⟩ ∧
      article80Paragraph1.expected .established .negated .negated .negated
        .established .established =
        ⟨some ⟨10000000, 50000000⟩, .established⟩ ∧
      article80Paragraph1.expected .established .negated .negated .negated
        .undetermined .established =
        ⟨some ⟨10000000, 50000000⟩, .established⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article80Paragraph1_gates :
    article80Paragraph1.expected .established .negated .negated .negated
        .negated .negated = ⟨none, .negated⟩ ∧
      article80Paragraph1.expected .established .negated .negated .negated
        .undetermined .negated = ⟨none, .negated⟩ ∧
      article80Paragraph1.expected .established .negated .negated .negated
        .established .undetermined = ⟨none, .undetermined⟩ ∧
      article80Paragraph1.expected .negated .negated .negated .negated
        .established .established = ⟨none, .negated⟩ ∧
      article80Paragraph1.expected .undetermined .negated .negated .negated
        .established .established = ⟨none, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article80Paragraph1_serious_floor_is_overdue_ceiling
    (overdueRange seriousRange : FineRange)
    (ho : (article80Paragraph1.expected .established .negated .negated
      .negated .established .negated).fine = some overdueRange)
    (hs : (article80Paragraph1.expected .established .negated .negated
      .negated .negated .established).fine = some seriousRange) :
    seriousRange.floorCents = overdueRange.ceilingCents ∧
      seriousRange.ceilingCents = 5 * seriousRange.floorCents := by
  have h1 : overdueRange = ⟨2000000, 10000000⟩ := Option.some.inj ho.symm
  have h2 : seriousRange = ⟨10000000, 50000000⟩ := Option.some.inj hs.symm
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-! ## 第82条：不合理限制与不合理费用 -/

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 82, "1"⟩,
        "电子商务平台经营者违反本法第三十五条规定，对平台内经营者在平台内的交易、交易价格或者与其他经营者的交易等进行不合理限制或者附加不合理条件，或者向平台内经营者收取不合理费用的，由市场监督管理部门责令限期改正，可以处五万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "对平台内经营者进行不合理限制或者附加不合理条件，或者向平台内经营者收取不合理费用任一确立时，普通档罚款五万元以上五十万元以下，情节严重档五十万元以上二百万元以下。"
     scopeNote := "只核第82条罚款区间；责令限期改正不在本结论内；情节严重未定时区间无结果，不以普通档冒充。"
     externalFacts := ["是否违反本法第三十五条规定对平台内经营者在平台内的交易、交易价格或者与其他经营者的交易等进行不合理限制或者附加不合理条件",
       "是否向平台内经营者收取不合理费用",
       "是否情节严重"] },
   fun restriction fee serious =>
     match restriction.or fee, serious with
     | .established, .negated => some ⟨5000000, 50000000⟩
     | .established, .established => some ⟨50000000, 200000000⟩
     | _, _ => none⟩

theorem article82_each_conduct_independent :
    article82.expected .established .undetermined .negated =
        some ⟨5000000, 50000000⟩ ∧
      article82.expected .undetermined .established .negated =
        some ⟨5000000, 50000000⟩ ∧
      article82.expected .established .undetermined .established =
        some ⟨50000000, 200000000⟩ ∧
      article82.expected .undetermined .established .established =
        some ⟨50000000, 200000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article82_tiers_meet :
    article82.expected .established .negated .negated =
        some ⟨5000000, 50000000⟩ ∧
      article82.expected .established .negated .established =
        some ⟨50000000, 200000000⟩ := by
  exact ⟨rfl, rfl⟩

theorem article82_gates :
    article82.expected .established .negated .undetermined = none ∧
      article82.expected .negated .negated .negated = none ∧
      article82.expected .negated .negated .established = none ∧
      article82.expected .undetermined .negated .negated = none ∧
      article82.expected .undetermined .negated .established = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article82_serious_floor_is_normal_ceiling
    (normal seriousRange : FineRange)
    (hn : article82.expected .established .negated .negated = some normal)
    (hs : article82.expected .established .negated .established =
      some seriousRange) :
    seriousRange.floorCents = normal.ceilingCents ∧
      normal.ceilingCents = 10 * normal.floorCents ∧
      seriousRange.ceilingCents = 4 * seriousRange.floorCents := by
  have h1 : normal = ⟨5000000, 50000000⟩ := Option.some.inj hn.symm
  have h2 : seriousRange = ⟨50000000, 200000000⟩ := Option.some.inj hs.symm
  rw [h1, h2]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第83条：未采取必要措施与未尽审核保障义务 -/

@[legal_model] def article83 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      ShutdownFineResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 83, "1"⟩,
        "电子商务平台经营者违反本法第三十八条规定，对平台内经营者侵害消费者合法权益行为未采取必要措施，或者对平台内经营者未尽到资质资格审核义务，或者对消费者未尽到安全保障义务的，由市场监督管理部门责令限期改正，可以处五万元以上五十万元以下的罚款；情节严重的，责令停业整顿，并处五十万元以上二百万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "对平台内经营者侵害消费者合法权益行为未采取必要措施、对平台内经营者未尽到资质资格审核义务或者对消费者未尽到安全保障义务任一确立时，普通档罚款五万元以上五十万元以下，情节严重档五十万元以上二百万元以下并停业整顿触发成立。"
     scopeNote := "只核第83条罚款区间与停业整顿触发；责令限期改正不在本结论内；情节严重未定时罚款与停业整顿均不能确定，不以普通档冒充；普通档停业整顿触发不成立。"
     externalFacts := ["是否违反本法第三十八条规定对平台内经营者侵害消费者合法权益行为未采取必要措施",
       "是否对平台内经营者未尽到资质资格审核义务",
       "是否对消费者未尽到安全保障义务",
       "是否情节严重"] },
   fun measures review safety serious =>
     match (measures.or review).or safety, serious with
     | .established, .negated => ⟨some ⟨5000000, 50000000⟩, .negated⟩
     | .established, .established =>
         ⟨some ⟨50000000, 200000000⟩, .established⟩
     | .established, .undetermined => ⟨none, .undetermined⟩
     | .negated, _ => ⟨none, .negated⟩
     | .undetermined, _ => ⟨none, .undetermined⟩⟩

theorem article83_each_conduct_independent :
    article83.expected .established .undetermined .undetermined .negated =
        ⟨some ⟨5000000, 50000000⟩, .negated⟩ ∧
      article83.expected .undetermined .established .undetermined .negated =
        ⟨some ⟨5000000, 50000000⟩, .negated⟩ ∧
      article83.expected .undetermined .undetermined .established .negated =
        ⟨some ⟨5000000, 50000000⟩, .negated⟩ ∧
      article83.expected .undetermined .undetermined .established
        .established = ⟨some ⟨50000000, 200000000⟩, .established⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article83_serious_tier_and_shutdown :
    article83.expected .established .negated .negated .established =
        ⟨some ⟨50000000, 200000000⟩, .established⟩ ∧
      article83.expected .established .negated .negated .negated =
        ⟨some ⟨5000000, 50000000⟩, .negated⟩ := by
  exact ⟨rfl, rfl⟩

theorem article83_gates :
    article83.expected .established .negated .negated .undetermined =
        ⟨none, .undetermined⟩ ∧
      article83.expected .negated .negated .negated .negated =
        ⟨none, .negated⟩ ∧
      article83.expected .negated .negated .negated .established =
        ⟨none, .negated⟩ ∧
      article83.expected .undetermined .negated .negated .negated =
        ⟨none, .undetermined⟩ ∧
      article83.expected .undetermined .negated .negated .established =
        ⟨none, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article83_same_fine_tiers_as_article82 :
    (article83.expected .established .negated .negated .negated).fine =
        article82.expected .established .negated .negated ∧
      (article83.expected .established .negated .negated
        .established).fine =
        article82.expected .established .negated .established ∧
      (article83.expected .established .negated .negated
        .established).shutdown = .established := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## 完整规格与逐行为单独对照（审查修复）

以下全称规格对任意行为向量、身份、严重及逾期状态
给出完整输出（区间、停业与转致一并刻画），并以
仅单项行为成立、其余被否定的固定对照逐项锁定，
使把停业/转致改接单一行为或漏掉具体行为的变体
必然被拒绝。第80条严重档不以逾期为前提是独立
读法的解释前提，待法学复核。 -/

theorem article76Paragraph1_full_spec (c1 c2 c3 p : FactStatus) :
    article76Paragraph1.expected c1 c2 c3 p =
      match (c1.or c2).or c3, p with
      | .established, .negated => ⟨some ⟨0, 1000000⟩, .negated⟩
      | .established, .established => ⟨none, .established⟩
      | .established, .undetermined => ⟨none, .undetermined⟩
      | .negated, _ => ⟨none, .negated⟩
      | .undetermined, _ => ⟨none, .undetermined⟩ := by
  cases h : (c1.or c2).or c3 <;> cases hp : p <;>
    simp [article76Paragraph1, h]

theorem article76Paragraph1_each_conduct_alone_platform_referral :
    article76Paragraph1.expected .established .negated .negated
        .established = ⟨none, .established⟩ ∧
      article76Paragraph1.expected .negated .established .negated
        .established = ⟨none, .established⟩ ∧
      article76Paragraph1.expected .negated .negated .established
        .established = ⟨none, .established⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article76Paragraph1_each_conduct_alone_nonplatform :
    article76Paragraph1.expected .established .negated .negated
        .negated = ⟨some ⟨0, 1000000⟩, .negated⟩ ∧
      article76Paragraph1.expected .negated .established .negated
        .negated = ⟨some ⟨0, 1000000⟩, .negated⟩ ∧
      article76Paragraph1.expected .negated .negated .established
        .negated = ⟨some ⟨0, 1000000⟩, .negated⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article76Paragraph2_full_spec (failure : FactStatus) :
    article76Paragraph2.expected failure =
      match failure with
      | .established => some ⟨2000000, 10000000⟩
      | _ => none := by
  cases failure <;> rfl

theorem article77_full_spec (search bundling serious : FactStatus) :
    article77.expected search bundling serious =
      match search.or bundling, serious with
      | .established, .negated => some ⟨5000000, 20000000⟩
      | .established, .established => some ⟨20000000, 50000000⟩
      | _, _ => none := by
  cases h : search.or bundling <;> cases hs : serious <;>
    simp [article77, h]

theorem article77_each_conduct_alone_both_tiers :
    article77.expected .established .negated .negated =
        some ⟨5000000, 20000000⟩ ∧
      article77.expected .negated .established .negated =
        some ⟨5000000, 20000000⟩ ∧
      article77.expected .established .negated .established =
        some ⟨20000000, 50000000⟩ ∧
      article77.expected .negated .established .established =
        some ⟨20000000, 50000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article78_full_spec
    (undisclosed unreasonable delay serious : FactStatus) :
    article78.expected undisclosed unreasonable delay serious =
      match (undisclosed.or unreasonable).or delay, serious with
      | .established, .negated => some ⟨5000000, 20000000⟩
      | .established, .established => some ⟨20000000, 50000000⟩
      | _, _ => none := by
  cases h : (undisclosed.or unreasonable).or delay <;>
    cases hs : serious <;> simp [article78, h]

theorem article78_each_conduct_alone_both_tiers :
    article78.expected .established .negated .negated .negated =
        some ⟨5000000, 20000000⟩ ∧
      article78.expected .negated .established .negated .negated =
        some ⟨5000000, 20000000⟩ ∧
      article78.expected .negated .negated .established .negated =
        some ⟨5000000, 20000000⟩ ∧
      article78.expected .established .negated .negated .established =
        some ⟨20000000, 50000000⟩ ∧
      article78.expected .negated .established .negated .established =
        some ⟨20000000, 50000000⟩ ∧
      article78.expected .negated .negated .established .established =
        some ⟨20000000, 50000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem article79_full_spec (privacy security : FactStatus) :
    article79.expected privacy security = privacy.or security := rfl

theorem article79_undetermined_iff (privacy security : FactStatus) :
    article79.expected privacy security = .undetermined ↔
      (privacy = .undetermined ∧ security ≠ .established) ∨
        (security = .undetermined ∧ privacy ≠ .established) := by
  cases privacy <;> cases security <;> decide

theorem article80Paragraph1_full_spec
    (c1 c2 c3 c4 overdue serious : FactStatus) :
    article80Paragraph1.expected c1 c2 c3 c4 overdue serious =
      match ((c1.or c2).or c3).or c4, serious, overdue with
      | .established, .established, _ =>
          ⟨some ⟨10000000, 50000000⟩, .established⟩
      | .established, .negated, .established =>
          ⟨some ⟨2000000, 10000000⟩, .negated⟩
      | .established, .negated, .negated => ⟨none, .negated⟩
      | .established, .negated, .undetermined => ⟨none, .negated⟩
      | .established, .undetermined, _ => ⟨none, .undetermined⟩
      | .negated, _, _ => ⟨none, .negated⟩
      | .undetermined, _, _ => ⟨none, .undetermined⟩ := by
  cases h : ((c1.or c2).or c3).or c4 <;> cases hs : serious <;>
    cases ho : overdue <;> simp [article80Paragraph1, h]

theorem article80Paragraph1_each_conduct_alone_serious_shutdown :
    article80Paragraph1.expected .established .negated .negated .negated
        .negated .established =
        ⟨some ⟨10000000, 50000000⟩, .established⟩ ∧
      article80Paragraph1.expected .negated .established .negated .negated
        .negated .established =
        ⟨some ⟨10000000, 50000000⟩, .established⟩ ∧
      article80Paragraph1.expected .negated .negated .established .negated
        .negated .established =
        ⟨some ⟨10000000, 50000000⟩, .established⟩ ∧
      article80Paragraph1.expected .negated .negated .negated .established
        .negated .established =
        ⟨some ⟨10000000, 50000000⟩, .established⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article80Paragraph1_each_conduct_alone_overdue :
    article80Paragraph1.expected .established .negated .negated .negated
        .established .negated =
        ⟨some ⟨2000000, 10000000⟩, .negated⟩ ∧
      article80Paragraph1.expected .negated .established .negated .negated
        .established .negated =
        ⟨some ⟨2000000, 10000000⟩, .negated⟩ ∧
      article80Paragraph1.expected .negated .negated .established .negated
        .established .negated =
        ⟨some ⟨2000000, 10000000⟩, .negated⟩ ∧
      article80Paragraph1.expected .negated .negated .negated .established
        .established .negated =
        ⟨some ⟨2000000, 10000000⟩, .negated⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article82_full_spec (restriction fee serious : FactStatus) :
    article82.expected restriction fee serious =
      match restriction.or fee, serious with
      | .established, .negated => some ⟨5000000, 50000000⟩
      | .established, .established => some ⟨50000000, 200000000⟩
      | _, _ => none := by
  cases h : restriction.or fee <;> cases hs : serious <;>
    simp [article82, h]

theorem article82_each_conduct_alone_both_tiers :
    article82.expected .established .negated .negated =
        some ⟨5000000, 50000000⟩ ∧
      article82.expected .negated .established .negated =
        some ⟨5000000, 50000000⟩ ∧
      article82.expected .established .negated .established =
        some ⟨50000000, 200000000⟩ ∧
      article82.expected .negated .established .established =
        some ⟨50000000, 200000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article83_full_spec
    (measures review safety serious : FactStatus) :
    article83.expected measures review safety serious =
      match (measures.or review).or safety, serious with
      | .established, .negated =>
          ⟨some ⟨5000000, 50000000⟩, .negated⟩
      | .established, .established =>
          ⟨some ⟨50000000, 200000000⟩, .established⟩
      | .established, .undetermined => ⟨none, .undetermined⟩
      | .negated, _ => ⟨none, .negated⟩
      | .undetermined, _ => ⟨none, .undetermined⟩ := by
  cases h : (measures.or review).or safety <;> cases hs : serious <;>
    simp [article83, h]

theorem article83_each_conduct_alone_serious_shutdown :
    article83.expected .established .negated .negated .established =
        ⟨some ⟨50000000, 200000000⟩, .established⟩ ∧
      article83.expected .negated .established .negated .established =
        ⟨some ⟨50000000, 200000000⟩, .established⟩ ∧
      article83.expected .negated .negated .established .established =
        ⟨some ⟨50000000, 200000000⟩, .established⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article83_each_conduct_alone_normal :
    article83.expected .established .negated .negated .negated =
        ⟨some ⟨5000000, 50000000⟩, .negated⟩ ∧
      article83.expected .negated .established .negated .negated =
        ⟨some ⟨5000000, 50000000⟩, .negated⟩ ∧
      article83.expected .negated .negated .established .negated =
        ⟨some ⟨5000000, 50000000⟩, .negated⟩ := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Economic.ECommerce.PenaltyTiers
