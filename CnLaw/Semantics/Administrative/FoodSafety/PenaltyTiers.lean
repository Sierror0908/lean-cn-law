import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国食品安全法》第122至126、128、130、131、133至136条 · 罚款档次与处罚触发

2025年第三次修正、2025年12月1日施行本（版本键2025-12-01），
全法共154条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Administrative.S052）。

本专题只核十二条：第122条未取得食品生产经营许可或者
食品添加剂生产许可的没收与货值金额一万元门槛分档罚款，
明知仍提供场所或者其他条件的罚款与连带责任；第123条
列举情形且尚不构成犯罪时的没收、货值金额分档罚款、
情节严重吊销许可证与拘留裁量，明知仍提供场所或者
其他条件的罚款与连带责任，违法使用剧毒、高毒农药的
拘留裁量；第124条列举情形且尚不构成犯罪时的没收、
货值金额分档罚款与情节严重吊销许可证，以及不符合
标准食品、食品添加剂和食品相关产品新品种的转致处罚；
第125条列举情形的没收、货值金额分档罚款与情节严重
停产停业直至吊销许可证，标签、说明书瑕疵的改正与
拒不改正罚款；第126条第1款列举情形的改正、警告、
拒不改正罚款与情节严重停产停业直至吊销许可证；
第128条事故后未处置、报告的改正警告，隐匿、伪造、
毁灭证据的停产停业、没收与罚款，造成严重后果吊销
许可证；第130条集中交易市场开办者、柜台出租者、
展销会举办者的改正、没收、罚款、严重后果停业直至
吊销许可证与连带责任；第131条网络食品交易第三方
平台提供者的改正、没收、罚款、严重后果停业直至吊销
许可证与连带责任；第133条拒绝、阻挠、干涉监督检查
等的停产停业、罚款、情节严重吊销许可证与治安管理
处罚触发；第134条一年内累计三次受停产停业、吊销
许可证以外处罚的停产停业直至吊销许可证；第135条
吊销许可证后五年禁入、食品安全犯罪判处有期徒刑以上
刑罚终身禁入与聘用违反禁入人员吊销许可证；第136条
履行进货查验等义务、充分证据证明不知道且如实说明
来源时的免予处罚裁量与损害赔偿责任。

既有登记第35、63、87、88、103至105、148条不重证；
在审专题涉及的第41、132条不在本专题内。第123至126条
第1款列举项不逐项建模，触发事实明示限定为该款列举
情形之一（第123、124条另含尚不构成犯罪），不以裸
违法事实冒充涵盖列举项。第126条第2至4款转致、
第127条小作坊与摊贩地方办法、第129条进出口转致、
第130条第2款、第131条第2至4款、第133条第2款、
第136条没收不符合标准食品一句、第137至147条、
第149条以后均不在本专题内，施行条款不另写本地
日期比较。

金额约定：货值金额以整数分计，罚款区间以整数分计、
档次含本数。货值金额一万元门槛含本数：不足一万元
进入固定档，一万元以上进入货值金额倍数档。负货值
金额为非法输入，只使依赖该金额的罚款区间无结果，
不污染没收、吊销等不依赖金额的触发。只规定上限的
档次下限为零分，表示条文只规定上限。并列行为、并列
主体、并列义务逐项独立入参；附加事实未定时只影响
依赖该事实的结论，强三值析取中任一分支确立时结论
即确立。「可以」为裁量，触发表示裁量可处。五年、
终身禁入只核触发，期间起算与届满不在本结论内；
第134条计数明示限定为一年内累计受责令停产停业、
吊销许可证以外处罚的次数。
-/

namespace CnLaw.Semantics.Administrative.FoodSafety.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与三项触发结论。 -/
@[legal_model] structure FineThreeTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "门控事实确立时才给出罚款区间，未确立时无结果不编码零罚款"]
def gatedFine (status : FactStatus) (floor ceiling : Int) :
    Option FineRange :=
  match status with
  | .established => some ⟨floor, ceiling⟩
  | _ => none

@[legal_auxiliary "货值金额一万元门槛分档：不足一万元固定档，一万元以上倍数档，负货值无结果"]
def valueTierFine (status : FactStatus) (value fixedFloor fixedCeiling
    multipleFloor multipleCeiling : Int) : Option FineRange :=
  if value < 0 then none
  else if 1000000 ≤ value then
    gatedFine status (multipleFloor * value) (multipleCeiling * value)
  else gatedFine status fixedFloor fixedCeiling

@[legal_auxiliary "门控罚款区间有结果的充要条件，供各条刻画证明"]
theorem gatedFine_eq_some_iff {status : FactStatus}
    {floor ceiling : Int} {range : FineRange} :
    gatedFine status floor ceiling = some range ↔
      status = .established ∧ range = ⟨floor, ceiling⟩ := by
  cases status <;> simp [gatedFine, eq_comm]

@[legal_auxiliary "一万元门槛分档罚款有结果的充要条件，含负货值非法输入拦截与门槛含本数"]
theorem valueTierFine_eq_some_iff {status : FactStatus}
    {value fixedFloor fixedCeiling multipleFloor multipleCeiling : Int}
    {range : FineRange} :
    valueTierFine status value fixedFloor fixedCeiling
        multipleFloor multipleCeiling = some range ↔
      status = .established ∧
        ((1000000 ≤ value ∧
            range = ⟨multipleFloor * value, multipleCeiling * value⟩) ∨
          (0 ≤ value ∧ value < 1000000 ∧
            range = ⟨fixedFloor, fixedCeiling⟩)) := by
  by_cases hneg : value < 0
  · simp only [valueTierFine, ite_eq_left hneg, reduceCtorEq, false_iff]
    omega
  · by_cases hge : 1000000 ≤ value
    · simp only [valueTierFine, ite_eq_right hneg, ite_eq_left hge,
        gatedFine_eq_some_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inl ⟨hge, h2⟩⟩
      · rintro ⟨h1, ⟨-, h2⟩ | ⟨-, hlt, -⟩⟩
        · exact ⟨h1, h2⟩
        · omega
    · simp only [valueTierFine, ite_eq_right hneg, ite_eq_right hge,
        gatedFine_eq_some_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inr ⟨by omega, by omega, h2⟩⟩
      · rintro ⟨h1, ⟨hge', -⟩ | ⟨-, -, h2⟩⟩
        · omega
        · exact ⟨h1, h2⟩

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article122Paragraph1 :
    LegalModel (FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 122 "1"
        "违反本法规定，未取得食品生产经营许可从事食品生产经营活动，或者未取得食品添加剂生产许可从事食品添加剂生产活动的，由县级以上人民政府食品安全监督管理部门没收违法所得和违法生产经营的食品、食品添加剂以及用于违法生产经营的工具、设备、原料等物品；违法生产经营的食品、食品添加剂货值金额不足一万元的，并处五万元以上十万元以下罚款；货值金额一万元以上的，并处货值金额十倍以上二十倍以下罚款。"
     methods := [.literal]
     conclusion := "未取得食品生产经营许可从事食品生产经营活动，或者未取得食品添加剂生产许可从事食品添加剂生产活动任一确立时，触发没收违法所得和违法生产经营的食品、食品添加剂以及用于违法生产经营的工具、设备、原料等物品；货值金额不足一万元的并处五万元以上十万元以下罚款，货值金额一万元以上的并处货值金额十倍以上二十倍以下罚款。"
     scopeNote := "只核第122条第1款没收触发与货值金额分档罚款区间；两种无证活动逐项独立入参，货值金额以整数分计、负值为非法输入，一万元门槛含本数，负货值不污染没收触发。"
     externalFacts := ["是否未取得食品生产经营许可从事食品生产经营活动",
       "是否未取得食品添加剂生产许可从事食品添加剂生产活动",
       "违法生产经营的食品、食品添加剂货值金额（整数分）"] },
   fun unlicensedFood unlicensedAdditive value =>
     let conduct := unlicensedFood.or unlicensedAdditive
     ⟨valueTierFine conduct value 5000000 10000000 10 20, conduct⟩⟩

@[legal_model] def article122Paragraph2Fine :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 122 "2"
        "明知从事前款规定的违法行为，仍为其提供生产经营场所或者其他条件的，由县级以上人民政府食品安全监督管理部门责令停止违法行为，没收违法所得，并处五万元以上十万元以下罚款；"
     methods := [.literal]
     conclusion := "明知从事第122条第1款规定的违法行为，仍为其提供生产经营场所或者其他条件任一确立时，触发责令停止违法行为、没收违法所得，并处五万元以上十万元以下罚款。"
     scopeNote := "只核第122条第2款前半句停止、没收触发与罚款区间；明知与提供场所、提供其他条件逐项独立入参，连带责任见 article122Paragraph2Joint。"
     externalFacts := ["是否明知从事第122条第1款规定的违法行为",
       "是否仍为其提供生产经营场所",
       "是否仍为其提供其他条件"] },
   fun knowing place otherCondition =>
     let conduct := knowing.and (place.or otherCondition)
     ⟨gatedFine conduct 5000000 10000000, conduct⟩⟩

@[legal_model] def article122Paragraph2Joint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 122 "2"
        "使消费者的合法权益受到损害的，应当与食品、食品添加剂生产经营者承担连带责任。"
     methods := [.literal]
     conclusion := "明知从事第122条第1款规定的违法行为、仍为其提供生产经营场所或者其他条件，并使消费者的合法权益受到损害时，触发与食品、食品添加剂生产经营者承担连带责任。"
     scopeNote := "只核第122条第2款后半句连带责任触发；前半句停止、没收与罚款见 article122Paragraph2Fine。"
     externalFacts := ["是否明知从事第122条第1款规定的违法行为",
       "是否仍为其提供生产经营场所",
       "是否仍为其提供其他条件",
       "是否使消费者的合法权益受到损害"] },
   fun knowing place otherCondition damage =>
     (knowing.and (place.or otherCondition)).and damage⟩

@[legal_model] def article123Paragraph1 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus →
      FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 123 "1"
        "违反本法规定，有下列情形之一，尚不构成犯罪的，由县级以上人民政府食品安全监督管理部门没收违法所得和违法生产经营的食品，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的食品货值金额不足一万元的，并处十万元以上十五万元以下罚款；货值金额一万元以上的，并处货值金额十五倍以上三十倍以下罚款；情节严重的，吊销许可证，"
     methods := [.literal]
     conclusion := "有第123条第1款列举情形之一且尚不构成犯罪时，触发没收违法所得和违法生产经营的食品，并可以没收用于违法生产经营的工具、设备、原料等物品；货值金额不足一万元的并处十万元以上十五万元以下罚款，货值金额一万元以上的并处货值金额十五倍以上三十倍以下罚款；情节严重时另触发吊销许可证。"
     scopeNote := "只核第123条第1款没收、货值金额分档罚款与吊销触发；列举项不逐项建模，触发事实明示限定为本款列举情形之一，尚不构成犯罪为独立入参，货值金额负值不污染没收与吊销触发，拘留裁量见 article123Paragraph1Detention。"
     externalFacts := ["是否有第123条第1款列举情形之一",
       "是否尚不构成犯罪",
       "违法生产经营的食品货值金额（整数分）",
       "是否情节严重"] },
   fun listed notCrime value serious =>
     let conduct := listed.and notCrime
     ⟨valueTierFine conduct value 10000000 15000000 15 30,
       conduct, conduct.and serious⟩⟩

@[legal_model] def article123Paragraph1Detention :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 123 "1"
        "并可以由公安机关对其直接负责的主管人员和其他直接责任人员处五日以上十五日以下拘留："
     methods := [.literal]
     conclusion := "有第123条第1款列举情形之一、尚不构成犯罪且情节严重时，公安机关可以对其直接负责的主管人员和其他直接责任人员处五日以上十五日以下拘留。"
     scopeNote := "只核第123条第1款末句拘留裁量触发；五日以上十五日以下为拘留期限区间，触发表示裁量可处，列举项不逐项建模。"
     externalFacts := ["是否有第123条第1款列举情形之一",
       "是否尚不构成犯罪",
       "是否情节严重"] },
   fun listed notCrime serious =>
     (listed.and notCrime).and serious⟩

@[legal_model] def article123Paragraph2Fine :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 123 "2"
        "明知从事前款规定的违法行为，仍为其提供生产经营场所或者其他条件的，由县级以上人民政府食品安全监督管理部门责令停止违法行为，没收违法所得，并处十万元以上二十万元以下罚款；"
     methods := [.literal]
     conclusion := "明知从事第123条第1款规定的违法行为，仍为其提供生产经营场所或者其他条件任一确立时，触发责令停止违法行为、没收违法所得，并处十万元以上二十万元以下罚款。"
     scopeNote := "只核第123条第2款前半句停止、没收触发与罚款区间；明知与提供场所、提供其他条件逐项独立入参，连带责任见 article123Paragraph2Joint。"
     externalFacts := ["是否明知从事第123条第1款规定的违法行为",
       "是否仍为其提供生产经营场所",
       "是否仍为其提供其他条件"] },
   fun knowing place otherCondition =>
     let conduct := knowing.and (place.or otherCondition)
     ⟨gatedFine conduct 10000000 20000000, conduct⟩⟩

@[legal_model] def article123Paragraph2Joint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 123 "2"
        "使消费者的合法权益受到损害的，应当与食品生产经营者承担连带责任。"
     methods := [.literal]
     conclusion := "明知从事第123条第1款规定的违法行为、仍为其提供生产经营场所或者其他条件，并使消费者的合法权益受到损害时，触发与食品生产经营者承担连带责任。"
     scopeNote := "只核第123条第2款后半句连带责任触发；前半句停止、没收与罚款见 article123Paragraph2Fine。"
     externalFacts := ["是否明知从事第123条第1款规定的违法行为",
       "是否仍为其提供生产经营场所",
       "是否仍为其提供其他条件",
       "是否使消费者的合法权益受到损害"] },
   fun knowing place otherCondition damage =>
     (knowing.and (place.or otherCondition)).and damage⟩

@[legal_model] def article123Paragraph3 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 123 "3"
        "违法使用剧毒、高毒农药的，除依照有关法律、法规规定给予处罚外，可以由公安机关依照第一款规定给予拘留。"
     methods := [.literal]
     conclusion := "违法使用剧毒、高毒农药时，除依照有关法律、法规规定给予处罚外，公安机关可以依照第123条第1款规定给予拘留。"
     scopeNote := "只核第123条第3款拘留裁量触发；触发表示裁量可处，有关法律、法规的处罚不在本结论内。"
     externalFacts := ["是否违法使用剧毒、高毒农药"] },
   fun conduct => conduct⟩

@[legal_model] def article124Paragraph1 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus →
      FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 124 "1"
        "违反本法规定，有下列情形之一，尚不构成犯罪的，由县级以上人民政府食品安全监督管理部门没收违法所得和违法生产经营的食品、食品添加剂，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的食品、食品添加剂货值金额不足一万元的，并处五万元以上十万元以下罚款；货值金额一万元以上的，并处货值金额十倍以上二十倍以下罚款；情节严重的，吊销许可证："
     methods := [.literal]
     conclusion := "有第124条第1款列举情形之一且尚不构成犯罪时，触发没收违法所得和违法生产经营的食品、食品添加剂，并可以没收用于违法生产经营的工具、设备、原料等物品；货值金额不足一万元的并处五万元以上十万元以下罚款，货值金额一万元以上的并处货值金额十倍以上二十倍以下罚款；情节严重时另触发吊销许可证。"
     scopeNote := "只核第124条第1款没收、货值金额分档罚款与吊销触发；列举项不逐项建模，触发事实明示限定为本款列举情形之一，尚不构成犯罪为独立入参，货值金额负值不污染没收与吊销触发。"
     externalFacts := ["是否有第124条第1款列举情形之一",
       "是否尚不构成犯罪",
       "违法生产经营的食品、食品添加剂货值金额（整数分）",
       "是否情节严重"] },
   fun listed notCrime value serious =>
     let conduct := listed.and notCrime
     ⟨valueTierFine conduct value 5000000 10000000 10 20,
       conduct, conduct.and serious⟩⟩

@[legal_model] def article124Paragraph2 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 124 "2"
        "除前款和本法第一百二十三条、第一百二十五条规定的情形外，生产经营不符合法律、法规或者食品安全标准的食品、食品添加剂的，依照前款规定给予处罚。"
     methods := [.literal]
     conclusion := "除第124条第1款和第123条、第125条规定的情形外，生产经营不符合法律、法规或者食品安全标准的食品、食品添加剂时，依照第124条第1款规定给予处罚：货值金额不足一万元的并处五万元以上十万元以下罚款，货值金额一万元以上的并处货值金额十倍以上二十倍以下罚款，情节严重时触发吊销许可证。"
     scopeNote := "只核第124条第2款转致第1款的罚款区间与吊销触发；不属于第124条第1款、第123条、第125条情形为明示来源限定的独立入参，货值金额负值只使罚款无结果。"
     externalFacts := ["是否生产经营不符合法律、法规或者食品安全标准的食品、食品添加剂",
       "是否不属于第124条第1款和第123条、第125条规定的情形",
       "违法生产经营的食品、食品添加剂货值金额（整数分）",
       "是否情节严重"] },
   fun conduct excluded value serious =>
     let gate := conduct.and excluded
     ⟨valueTierFine gate value 5000000 10000000 10 20,
       gate.and serious⟩⟩

@[legal_model] def article124Paragraph3 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 124 "3"
        "生产食品相关产品新品种，未通过安全性评估，或者生产不符合食品安全标准的食品相关产品的，由县级以上人民政府食品安全监督管理部门依照第一款规定给予处罚。"
     methods := [.literal]
     conclusion := "生产食品相关产品新品种未通过安全性评估，或者生产不符合食品安全标准的食品相关产品任一确立时，依照第124条第1款规定给予处罚：货值金额不足一万元的并处五万元以上十万元以下罚款，货值金额一万元以上的并处货值金额十倍以上二十倍以下罚款，情节严重时触发吊销许可证。"
     scopeNote := "只核第124条第3款转致第1款的罚款区间与吊销触发；两种行为逐项独立入参，货值金额负值只使罚款无结果。"
     externalFacts := ["是否生产食品相关产品新品种未通过安全性评估",
       "是否生产不符合食品安全标准的食品相关产品",
       "违法生产经营的食品、食品添加剂货值金额（整数分）",
       "是否情节严重"] },
   fun unassessed substandard value serious =>
     let conduct := unassessed.or substandard
     ⟨valueTierFine conduct value 5000000 10000000 10 20,
       conduct.and serious⟩⟩

@[legal_model] def article125Paragraph1 :
    LegalModel (FactStatus → Int → FactStatus →
      FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 125 "1"
        "违反本法规定，有下列情形之一的，由县级以上人民政府食品安全监督管理部门没收违法所得和违法生产经营的食品、食品添加剂，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的食品、食品添加剂货值金额不足一万元的，并处五千元以上五万元以下罚款；货值金额一万元以上的，并处货值金额五倍以上十倍以下罚款；情节严重的，责令停产停业，直至吊销许可证："
     methods := [.literal]
     conclusion := "有第125条第1款列举情形之一时，触发没收违法所得和违法生产经营的食品、食品添加剂，并可以没收用于违法生产经营的工具、设备、原料等物品；货值金额不足一万元的并处五千元以上五万元以下罚款，货值金额一万元以上的并处货值金额五倍以上十倍以下罚款；情节严重时另触发责令停产停业直至吊销许可证。"
     scopeNote := "只核第125条第1款没收、货值金额分档罚款与停产停业直至吊销触发；列举项不逐项建模，触发事实明示限定为本款列举情形之一，货值金额负值不污染没收与停产停业触发。"
     externalFacts := ["是否有第125条第1款列举情形之一",
       "违法生产经营的食品、食品添加剂货值金额（整数分）",
       "是否情节严重"] },
   fun listed value serious =>
     ⟨valueTierFine listed value 500000 5000000 5 10,
       listed, listed.and serious⟩⟩

@[legal_model] def article125Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 125 "2"
        "生产经营的食品、食品添加剂的标签、说明书存在瑕疵但不影响食品安全且不会对消费者造成误导的，由县级以上人民政府食品安全监督管理部门责令改正；拒不改正的，处二千元以下罚款。"
     methods := [.literal]
     conclusion := "生产经营的食品、食品添加剂的标签、说明书存在瑕疵但不影响食品安全且不会对消费者造成误导时，触发责令改正；拒不改正时处二千元以下罚款。"
     scopeNote := "只核第125条第2款改正触发与拒不改正罚款区间；瑕疵、不影响食品安全、不会造成误导三项逐项独立入参，只规定上限档下限为零分，拒不改正未定不污染改正触发。"
     externalFacts := ["生产经营的食品、食品添加剂的标签、说明书是否存在瑕疵",
       "是否不影响食品安全",
       "是否不会对消费者造成误导",
       "是否拒不改正"] },
   fun defect safe noMislead refusal =>
     let conduct := (defect.and safe).and noMislead
     ⟨gatedFine (conduct.and refusal) 0 200000, conduct⟩⟩

@[legal_model] def article126Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 126 "1"
        "违反本法规定，有下列情形之一的，由县级以上人民政府食品安全监督管理部门责令改正，给予警告；拒不改正的，处五千元以上五万元以下罚款；情节严重的，责令停产停业，直至吊销许可证："
     methods := [.literal]
     conclusion := "有第126条第1款列举情形之一时，触发责令改正、给予警告；拒不改正时处五千元以上五万元以下罚款；情节严重时另触发责令停产停业直至吊销许可证。"
     scopeNote := "只核第126条第1款改正警告、拒不改正罚款与停产停业直至吊销触发；列举项不逐项建模，触发事实明示限定为本款列举情形之一，第2至4款转致不在本结论内。"
     externalFacts := ["是否有第126条第1款列举情形之一",
       "是否拒不改正",
       "是否情节严重"] },
   fun listed refusal serious =>
     ⟨gatedFine (listed.and refusal) 500000 5000000,
       listed, listed.and serious⟩⟩

@[legal_model] def article128 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 128 "1"
        "违反本法规定，事故单位在发生食品安全事故后未进行处置、报告的，由有关主管部门按照各自职责分工责令改正，给予警告；隐匿、伪造、毁灭有关证据的，责令停产停业，没收违法所得，并处十万元以上五十万元以下罚款；造成严重后果的，吊销许可证。"
     methods := [.literal]
     conclusion := "事故单位在发生食品安全事故后未进行处置或者未报告任一确立时，触发责令改正、给予警告；隐匿、伪造或者毁灭有关证据任一确立时，触发责令停产停业、没收违法所得，并处十万元以上五十万元以下罚款；造成严重后果时另触发吊销许可证。"
     scopeNote := "只核第128条改正警告、停产停业没收、罚款区间与吊销触发；未处置、未报告与隐匿、伪造、毁灭证据逐项独立入参，造成严重后果的吊销以证据行为为前提入参组合。"
     externalFacts := ["事故单位在发生食品安全事故后是否未进行处置",
       "事故单位在发生食品安全事故后是否未报告",
       "是否隐匿有关证据",
       "是否伪造有关证据",
       "是否毁灭有关证据",
       "是否造成严重后果"] },
   fun noDisposal noReport conceal forge destroy serious =>
     let omission := noDisposal.or noReport
     let evidence := (conceal.or forge).or destroy
     ⟨gatedFine evidence 10000000 50000000,
       omission, evidence, evidence.and serious⟩⟩

@[legal_model] def article130Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 130 "1"
        "违反本法规定，集中交易市场的开办者、柜台出租者、展销会的举办者允许未依法取得许可的食品经营者进入市场销售食品，或者未履行检查、报告等义务的，由县级以上人民政府食品安全监督管理部门责令改正，没收违法所得，并处五万元以上二十万元以下罚款；造成严重后果的，责令停业，直至由原发证部门吊销许可证；使消费者的合法权益受到损害的，应当与食品经营者承担连带责任。"
     methods := [.literal]
     conclusion := "集中交易市场的开办者、柜台出租者或者展销会的举办者允许未依法取得许可的食品经营者进入市场销售食品，或者未履行检查、报告等义务任一确立时，触发责令改正、没收违法所得，并处五万元以上二十万元以下罚款；造成严重后果时另触发责令停业直至由原发证部门吊销许可证；使消费者的合法权益受到损害时触发与食品经营者承担连带责任。"
     scopeNote := "只核第130条第1款改正没收、罚款区间、停业直至吊销与连带责任触发；主体类别为明示入参，允许无证经营与未履行检查报告等义务逐项独立入参，第2款不在本结论内。"
     externalFacts := ["责任主体是否为集中交易市场的开办者、柜台出租者或者展销会的举办者",
       "是否允许未依法取得许可的食品经营者进入市场销售食品",
       "是否未履行检查、报告等义务",
       "是否造成严重后果",
       "是否使消费者的合法权益受到损害"] },
   fun subject allowUnlicensed failDuty serious damage =>
     let conduct := subject.and (allowUnlicensed.or failDuty)
     ⟨gatedFine conduct 5000000 20000000,
       conduct, conduct.and serious, conduct.and damage⟩⟩

@[legal_model] def article131Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 131 "1"
        "违反本法规定，网络食品交易第三方平台提供者未对入网食品经营者进行实名登记、审查许可证，或者未履行报告、停止提供网络交易平台服务等义务的，由县级以上人民政府食品安全监督管理部门责令改正，没收违法所得，并处五万元以上二十万元以下罚款；造成严重后果的，责令停业，直至由原发证部门吊销许可证；使消费者的合法权益受到损害的，应当与食品经营者承担连带责任。"
     methods := [.literal]
     conclusion := "网络食品交易第三方平台提供者未对入网食品经营者进行实名登记、未审查许可证，或者未履行报告、停止提供网络交易平台服务等义务任一确立时，触发责令改正、没收违法所得，并处五万元以上二十万元以下罚款；造成严重后果时另触发责令停业直至由原发证部门吊销许可证；使消费者的合法权益受到损害时触发与食品经营者承担连带责任。"
     scopeNote := "只核第131条第1款改正没收、罚款区间、停业直至吊销与连带责任触发；主体类别为明示入参，三项未履行事实逐项独立入参，第2至4款不在本结论内。"
     externalFacts := ["责任主体是否为网络食品交易第三方平台提供者",
       "是否未对入网食品经营者进行实名登记",
       "是否未审查入网食品经营者许可证",
       "是否未履行报告、停止提供网络交易平台服务等义务",
       "是否造成严重后果",
       "是否使消费者的合法权益受到损害"] },
   fun subject noRegistration noReview failDuty serious damage =>
     let conduct :=
       subject.and ((noRegistration.or noReview).or failDuty)
     ⟨gatedFine conduct 5000000 20000000,
       conduct, conduct.and serious, conduct.and damage⟩⟩

@[legal_model] def article133Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 133 "1"
        "违反本法规定，拒绝、阻挠、干涉有关部门、机构及其工作人员依法开展食品安全监督检查、事故调查处理、风险监测和风险评估的，由有关主管部门按照各自职责分工责令停产停业，并处二千元以上五万元以下罚款；情节严重的，吊销许可证；构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "拒绝、阻挠或者干涉有关部门、机构及其工作人员依法开展食品安全监督检查、事故调查处理、风险监测和风险评估任一确立时，触发责令停产停业，并处二千元以上五万元以下罚款；情节严重时另触发吊销许可证；构成违反治安管理行为时触发由公安机关依法给予治安管理处罚。"
     scopeNote := "只核第133条第1款停产停业、罚款区间、吊销与治安管理处罚触发；拒绝、阻挠、干涉逐项独立入参，第2款不在本结论内。"
     externalFacts := ["是否拒绝有关部门、机构及其工作人员依法开展食品安全监督检查、事故调查处理、风险监测和风险评估",
       "是否阻挠有关部门、机构及其工作人员依法开展食品安全监督检查、事故调查处理、风险监测和风险评估",
       "是否干涉有关部门、机构及其工作人员依法开展食品安全监督检查、事故调查处理、风险监测和风险评估",
       "是否情节严重",
       "是否构成违反治安管理行为"] },
   fun refuse obstruct interfere serious publicSecurity =>
     let conduct := (refuse.or obstruct).or interfere
     ⟨gatedFine conduct 200000 5000000,
       conduct, conduct.and serious, conduct.and publicSecurity⟩⟩

@[legal_model] def article134 :
    LegalModel (Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 134 "1"
        "食品生产经营者在一年内累计三次因违反本法规定受到责令停产停业、吊销许可证以外处罚的，由食品安全监督管理部门责令停产停业，直至吊销许可证。"
     methods := [.literal]
     conclusion := "食品生产经营者在一年内累计三次因违反本法规定受到责令停产停业、吊销许可证以外处罚时，触发由食品安全监督管理部门责令停产停业直至吊销许可证；累计次数达到三次（含本数）即触发。"
     scopeNote := "只核第134条停产停业直至吊销触发；计数明示限定为一年内累计受责令停产停业、吊销许可证以外处罚的次数，一年期间的起算不在本结论内。"
     externalFacts := ["一年内累计因违反本法规定受到责令停产停业、吊销许可证以外处罚的次数"] },
   fun count => if 3 ≤ count then .established else .negated⟩

@[legal_model] def article135Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 135 "1"
        "被吊销许可证的食品生产经营者及其法定代表人、直接负责的主管人员和其他直接责任人员自处罚决定作出之日起五年内不得申请食品生产经营许可，或者从事食品生产经营管理工作、担任食品生产经营企业食品安全管理人员。"
     methods := [.literal]
     conclusion := "被吊销许可证的食品生产经营者及其法定代表人、直接负责的主管人员和其他直接责任人员，自处罚决定作出之日起五年内不得申请食品生产经营许可，或者从事食品生产经营管理工作、担任食品生产经营企业食品安全管理人员。"
     scopeNote := "只核第135条第1款五年禁入触发；主体类别为明示入参，五年期间的起算与届满不在本结论内。"
     externalFacts := ["是否为被吊销许可证的食品生产经营者及其法定代表人、直接负责的主管人员和其他直接责任人员",
       "食品生产经营许可证是否已被吊销"] },
   fun subject revoked => subject.and revoked⟩

@[legal_model] def article135Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 135 "2"
        "因食品安全犯罪被判处有期徒刑以上刑罚的，终身不得从事食品生产经营管理工作，也不得担任食品生产经营企业食品安全管理人员。"
     methods := [.literal]
     conclusion := "因食品安全犯罪被判处有期徒刑以上刑罚时，触发终身不得从事食品生产经营管理工作，也不得担任食品生产经营企业食品安全管理人员。"
     scopeNote := "只核第135条第2款终身禁入触发；食品安全犯罪与判处有期徒刑以上刑罚逐项独立入参。"
     externalFacts := ["是否因食品安全犯罪",
       "是否被判处有期徒刑以上刑罚"] },
   fun crime sentence => crime.and sentence⟩

@[legal_model] def article135Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 135 "3"
        "食品生产经营者聘用人员违反前两款规定的，由县级以上人民政府食品安全监督管理部门吊销许可证。"
     methods := [.literal]
     conclusion := "食品生产经营者聘用人员违反第135条第1款或者第2款规定任一确立时，触发由县级以上人民政府食品安全监督管理部门吊销许可证。"
     scopeNote := "只核第135条第3款吊销触发；违反第1款与违反第2款逐项独立入参。"
     externalFacts := ["食品生产经营者聘用人员是否违反第135条第1款规定",
       "食品生产经营者聘用人员是否违反第135条第2款规定"] },
   fun violateFirst violateSecond => violateFirst.or violateSecond⟩

@[legal_model] def article136Exemption :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 136 "1"
        "食品经营者履行了本法规定的进货查验等义务，有充分证据证明其不知道所采购的食品不符合食品安全标准，并能如实说明其进货来源的，可以免予处罚"
     methods := [.literal]
     conclusion := "食品经营者履行了本法规定的进货查验等义务，有充分证据证明其不知道所采购的食品不符合食品安全标准，并能如实说明其进货来源时，可以免予处罚。"
     scopeNote := "只核第136条免予处罚裁量触发；三项事实逐项独立入参，触发表示裁量可免，没收不符合食品安全标准的食品一句不在本结论内。"
     externalFacts := ["食品经营者是否履行了本法规定的进货查验等义务",
       "是否有充分证据证明其不知道所采购的食品不符合食品安全标准",
       "是否能如实说明其进货来源"] },
   fun inspection unknown source =>
     (inspection.and unknown).and source⟩

@[legal_model] def article136Compensation :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 136 "1"
        "造成人身、财产或者其他损害的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "造成人身、财产或者其他损害时，触发依法承担赔偿责任。"
     scopeNote := "只核第136条末句赔偿责任触发；免予处罚裁量见 article136Exemption，赔偿数额不在本结论内。"
     externalFacts := ["是否造成人身、财产或者其他损害"] },
   fun damage => damage⟩

theorem article122Paragraph1_established :
    (article122Paragraph1.expected .established .negated
        999999).fine = some ⟨5000000, 10000000⟩ ∧
      (article122Paragraph1.expected .negated .established
        1000000).fine = some ⟨10000000, 20000000⟩ ∧
      (article122Paragraph1.expected .established .negated
        0).fine = some ⟨5000000, 10000000⟩ := by
  decide
theorem article122Paragraph1_gates :
    (article122Paragraph1.expected .established .negated
        (-1)).fine = none ∧
      (article122Paragraph1.expected .established .negated
        (-1)).trigger = .established ∧
      (article122Paragraph1.expected .undetermined .negated
        1000000).fine = none ∧
      (article122Paragraph1.expected .undetermined .negated
        1000000).trigger = .undetermined ∧
      (article122Paragraph1.expected .established .undetermined
        1000000).fine = some ⟨10000000, 20000000⟩ := by
  decide
theorem article122Paragraph1_fine_characterization
    (unlicensedFood unlicensedAdditive : FactStatus) (value : Int)
    (range : FineRange) :
    (article122Paragraph1.expected unlicensedFood unlicensedAdditive
        value).fine = some range ↔
      (unlicensedFood = .established ∨
        unlicensedAdditive = .established) ∧
        ((1000000 ≤ value ∧ range = ⟨10 * value, 20 * value⟩) ∨
          (0 ≤ value ∧ value < 1000000 ∧
            range = ⟨5000000, 10000000⟩)) := by
  change valueTierFine (unlicensedFood.or unlicensedAdditive) value
      5000000 10000000 10 20 = some range ↔ _
  rw [valueTierFine_eq_some_iff]
  simp [factStatus_or_established_iff]

theorem article122Paragraph2Fine_established :
    (article122Paragraph2Fine.expected .established .established
        .negated).fine = some ⟨5000000, 10000000⟩ ∧
      (article122Paragraph2Fine.expected .established .negated
        .established).trigger = .established := by
  decide
theorem article122Paragraph2Fine_gates :
    (article122Paragraph2Fine.expected .undetermined .established
        .negated).fine = none ∧
      (article122Paragraph2Fine.expected .established .undetermined
        .negated).trigger = .undetermined ∧
      (article122Paragraph2Fine.expected .established .undetermined
        .established).fine = some ⟨5000000, 10000000⟩ ∧
      (article122Paragraph2Fine.expected .negated .established
        .established).trigger = .negated := by
  decide
theorem article122Paragraph2Fine_characterization
    (knowing place otherCondition : FactStatus) (range : FineRange) :
    (article122Paragraph2Fine.expected knowing place
        otherCondition).fine = some range ↔
      knowing = .established ∧
        (place = .established ∨ otherCondition = .established) ∧
        range = ⟨5000000, 10000000⟩ := by
  change gatedFine (knowing.and (place.or otherCondition))
      5000000 10000000 = some range ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    factStatus_or_established_iff, and_assoc]

theorem article122Paragraph2Joint_established :
    article122Paragraph2Joint.expected .established .negated
        .established .established = .established := by
  decide
theorem article122Paragraph2Joint_gates :
    article122Paragraph2Joint.expected .established .established
        .negated .undetermined = .undetermined ∧
      article122Paragraph2Joint.expected .undetermined .established
        .negated .established = .undetermined ∧
      article122Paragraph2Joint.expected .established .negated
        .negated .established = .negated := by
  decide
theorem article122Paragraph2Joint_characterization
    (knowing place otherCondition damage : FactStatus) :
    article122Paragraph2Joint.expected knowing place otherCondition
        damage = .established ↔
      knowing = .established ∧
        (place = .established ∨ otherCondition = .established) ∧
        damage = .established := by
  change (knowing.and (place.or otherCondition)).and damage =
      .established ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    and_assoc]

theorem article123Paragraph1_established :
    (article123Paragraph1.expected .established .established
        999999 .established).fine = some ⟨10000000, 15000000⟩ ∧
      (article123Paragraph1.expected .established .established
        1000000 .negated).fine = some ⟨15000000, 30000000⟩ ∧
      (article123Paragraph1.expected .established .established
        1000000 .established).secondTrigger = .established := by
  decide
theorem article123Paragraph1_gates :
    (article123Paragraph1.expected .established .established
        (-1) .established).fine = none ∧
      (article123Paragraph1.expected .established .established
        (-1) .established).firstTrigger = .established ∧
      (article123Paragraph1.expected .established .established
        (-1) .established).secondTrigger = .established ∧
      (article123Paragraph1.expected .established .undetermined
        1000000 .established).fine = none ∧
      (article123Paragraph1.expected .established .established
        1000000 .undetermined).fine =
        some ⟨15000000, 30000000⟩ ∧
      (article123Paragraph1.expected .established .established
        1000000 .undetermined).secondTrigger = .undetermined := by
  decide
theorem article123Paragraph1_fine_characterization
    (listed notCrime : FactStatus) (value : Int) (serious : FactStatus)
    (range : FineRange) :
    (article123Paragraph1.expected listed notCrime value
        serious).fine = some range ↔
      listed = .established ∧ notCrime = .established ∧
        ((1000000 ≤ value ∧ range = ⟨15 * value, 30 * value⟩) ∨
          (0 ≤ value ∧ value < 1000000 ∧
            range = ⟨10000000, 15000000⟩)) := by
  change valueTierFine (listed.and notCrime) value
      10000000 15000000 15 30 = some range ↔ _
  rw [valueTierFine_eq_some_iff]
  simp [factStatus_and_established_iff, and_assoc]

theorem article123Paragraph1Detention_established :
    article123Paragraph1Detention.expected .established
        .established .established = .established := by
  decide
theorem article123Paragraph1Detention_gates :
    article123Paragraph1Detention.expected .established
        .established .undetermined = .undetermined ∧
      article123Paragraph1Detention.expected .established
        .negated .established = .negated := by
  decide
theorem article123Paragraph1Detention_characterization
    (listed notCrime serious : FactStatus) :
    article123Paragraph1Detention.expected listed notCrime serious =
        .established ↔
      listed = .established ∧ notCrime = .established ∧
        serious = .established := by
  change (listed.and notCrime).and serious = .established ↔ _
  simp [factStatus_and_established_iff, and_assoc]

theorem article123Paragraph2Fine_established :
    (article123Paragraph2Fine.expected .established .established
        .negated).fine = some ⟨10000000, 20000000⟩ := by
  decide
theorem article123Paragraph2Fine_gates :
    (article123Paragraph2Fine.expected .undetermined .established
        .negated).fine = none ∧
      (article123Paragraph2Fine.expected .established .undetermined
        .established).fine = some ⟨10000000, 20000000⟩ := by
  decide
theorem article123Paragraph2Fine_characterization
    (knowing place otherCondition : FactStatus) (range : FineRange) :
    (article123Paragraph2Fine.expected knowing place
        otherCondition).fine = some range ↔
      knowing = .established ∧
        (place = .established ∨ otherCondition = .established) ∧
        range = ⟨10000000, 20000000⟩ := by
  change gatedFine (knowing.and (place.or otherCondition))
      10000000 20000000 = some range ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    factStatus_or_established_iff, and_assoc]

theorem article123Paragraph2Joint_established :
    article123Paragraph2Joint.expected .established .established
        .negated .established = .established := by
  decide
theorem article123Paragraph2Joint_gates :
    article123Paragraph2Joint.expected .established .established
        .negated .undetermined = .undetermined ∧
      article123Paragraph2Joint.expected .negated .established
        .established .established = .negated := by
  decide
theorem article123Paragraph2Joint_characterization
    (knowing place otherCondition damage : FactStatus) :
    article123Paragraph2Joint.expected knowing place otherCondition
        damage = .established ↔
      knowing = .established ∧
        (place = .established ∨ otherCondition = .established) ∧
        damage = .established := by
  change (knowing.and (place.or otherCondition)).and damage =
      .established ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    and_assoc]

theorem article123Paragraph3_established :
    article123Paragraph3.expected .established = .established := by
  decide
theorem article123Paragraph3_gates :
    article123Paragraph3.expected .undetermined = .undetermined ∧
      article123Paragraph3.expected .negated = .negated := by
  decide
theorem article123Paragraph3_characterization (conduct : FactStatus) :
    article123Paragraph3.expected conduct = .established ↔
      conduct = .established := by
  cases conduct <;> decide

theorem article124Paragraph1_established :
    (article124Paragraph1.expected .established .established
        999999 .negated).fine = some ⟨5000000, 10000000⟩ ∧
      (article124Paragraph1.expected .established .established
        1000000 .established).fine = some ⟨10000000, 20000000⟩ ∧
      (article124Paragraph1.expected .established .established
        1000000 .established).secondTrigger = .established := by
  decide
theorem article124Paragraph1_gates :
    (article124Paragraph1.expected .established .established
        (-1) .established).fine = none ∧
      (article124Paragraph1.expected .established .established
        (-1) .established).secondTrigger = .established ∧
      (article124Paragraph1.expected .undetermined .established
        1000000 .established).fine = none ∧
      (article124Paragraph1.expected .established .established
        1000000 .undetermined).fine =
        some ⟨10000000, 20000000⟩ := by
  decide
theorem article124Paragraph1_fine_characterization
    (listed notCrime : FactStatus) (value : Int) (serious : FactStatus)
    (range : FineRange) :
    (article124Paragraph1.expected listed notCrime value
        serious).fine = some range ↔
      listed = .established ∧ notCrime = .established ∧
        ((1000000 ≤ value ∧ range = ⟨10 * value, 20 * value⟩) ∨
          (0 ≤ value ∧ value < 1000000 ∧
            range = ⟨5000000, 10000000⟩)) := by
  change valueTierFine (listed.and notCrime) value
      5000000 10000000 10 20 = some range ↔ _
  rw [valueTierFine_eq_some_iff]
  simp [factStatus_and_established_iff, and_assoc]

theorem article124Paragraph2_established :
    (article124Paragraph2.expected .established .established
        999999 .established).fine = some ⟨5000000, 10000000⟩ ∧
      (article124Paragraph2.expected .established .established
        1000000 .established).trigger = .established := by
  decide
theorem article124Paragraph2_gates :
    (article124Paragraph2.expected .established .undetermined
        1000000 .established).fine = none ∧
      (article124Paragraph2.expected .established .established
        (-1) .established).fine = none ∧
      (article124Paragraph2.expected .established .established
        (-1) .established).trigger = .established ∧
      (article124Paragraph2.expected .established .established
        1000000 .undetermined).fine =
        some ⟨10000000, 20000000⟩ := by
  decide
theorem article124Paragraph2_fine_characterization
    (conduct excluded : FactStatus) (value : Int)
    (serious : FactStatus) (range : FineRange) :
    (article124Paragraph2.expected conduct excluded value
        serious).fine = some range ↔
      conduct = .established ∧ excluded = .established ∧
        ((1000000 ≤ value ∧ range = ⟨10 * value, 20 * value⟩) ∨
          (0 ≤ value ∧ value < 1000000 ∧
            range = ⟨5000000, 10000000⟩)) := by
  change valueTierFine (conduct.and excluded) value
      5000000 10000000 10 20 = some range ↔ _
  rw [valueTierFine_eq_some_iff]
  simp [factStatus_and_established_iff, and_assoc]

theorem article124Paragraph3_established :
    (article124Paragraph3.expected .established .negated
        1000000 .negated).fine = some ⟨10000000, 20000000⟩ ∧
      (article124Paragraph3.expected .negated .established
        999999 .established).fine = some ⟨5000000, 10000000⟩ ∧
      (article124Paragraph3.expected .negated .established
        999999 .established).trigger = .established := by
  decide
theorem article124Paragraph3_gates :
    (article124Paragraph3.expected .undetermined .negated
        1000000 .established).fine = none ∧
      (article124Paragraph3.expected .established .undetermined
        (-1) .established).fine = none ∧
      (article124Paragraph3.expected .established .undetermined
        (-1) .established).trigger = .established := by
  decide
theorem article124Paragraph3_fine_characterization
    (unassessed substandard : FactStatus) (value : Int)
    (serious : FactStatus) (range : FineRange) :
    (article124Paragraph3.expected unassessed substandard value
        serious).fine = some range ↔
      (unassessed = .established ∨ substandard = .established) ∧
        ((1000000 ≤ value ∧ range = ⟨10 * value, 20 * value⟩) ∨
          (0 ≤ value ∧ value < 1000000 ∧
            range = ⟨5000000, 10000000⟩)) := by
  change valueTierFine (unassessed.or substandard) value
      5000000 10000000 10 20 = some range ↔ _
  rw [valueTierFine_eq_some_iff]
  simp [factStatus_or_established_iff]

theorem article125Paragraph1_established :
    (article125Paragraph1.expected .established 999999
        .negated).fine = some ⟨500000, 5000000⟩ ∧
      (article125Paragraph1.expected .established 1000000
        .established).fine = some ⟨5000000, 10000000⟩ ∧
      (article125Paragraph1.expected .established 1000000
        .established).secondTrigger = .established := by
  decide
theorem article125Paragraph1_gates :
    (article125Paragraph1.expected .established (-1)
        .established).fine = none ∧
      (article125Paragraph1.expected .established (-1)
        .established).secondTrigger = .established ∧
      (article125Paragraph1.expected .undetermined 1000000
        .established).fine = none ∧
      (article125Paragraph1.expected .established 1000000
        .undetermined).fine = some ⟨5000000, 10000000⟩ := by
  decide
theorem article125Paragraph1_fine_characterization
    (listed : FactStatus) (value : Int) (serious : FactStatus)
    (range : FineRange) :
    (article125Paragraph1.expected listed value serious).fine =
        some range ↔
      listed = .established ∧
        ((1000000 ≤ value ∧ range = ⟨5 * value, 10 * value⟩) ∨
          (0 ≤ value ∧ value < 1000000 ∧
            range = ⟨500000, 5000000⟩)) := by
  change valueTierFine listed value 500000 5000000 5 10 =
      some range ↔ _
  rw [valueTierFine_eq_some_iff]

theorem article125Paragraph2_established :
    (article125Paragraph2.expected .established .established
        .established .established).fine = some ⟨0, 200000⟩ ∧
      (article125Paragraph2.expected .established .established
        .established .negated).trigger = .established := by
  decide
theorem article125Paragraph2_gates :
    (article125Paragraph2.expected .established .established
        .established .undetermined).fine = none ∧
      (article125Paragraph2.expected .established .established
        .established .undetermined).trigger = .established ∧
      (article125Paragraph2.expected .established .undetermined
        .established .established).trigger = .undetermined ∧
      (article125Paragraph2.expected .established .negated
        .established .established).fine = none := by
  decide
theorem article125Paragraph2_characterization
    (defect safe noMislead refusal : FactStatus) (range : FineRange) :
    (article125Paragraph2.expected defect safe noMislead
        refusal).fine = some range ↔
      defect = .established ∧ safe = .established ∧
        noMislead = .established ∧ refusal = .established ∧
        range = ⟨0, 200000⟩ := by
  change gatedFine (((defect.and safe).and noMislead).and refusal)
      0 200000 = some range ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    and_assoc]

theorem article126Paragraph1_established :
    (article126Paragraph1.expected .established .established
        .negated).fine = some ⟨500000, 5000000⟩ ∧
      (article126Paragraph1.expected .established .negated
        .established).secondTrigger = .established := by
  decide
theorem article126Paragraph1_gates :
    (article126Paragraph1.expected .established .undetermined
        .negated).fine = none ∧
      (article126Paragraph1.expected .established .undetermined
        .negated).firstTrigger = .established ∧
      (article126Paragraph1.expected .undetermined .established
        .established).fine = none := by
  decide
theorem article126Paragraph1_characterization
    (listed refusal serious : FactStatus) (range : FineRange) :
    (article126Paragraph1.expected listed refusal serious).fine =
        some range ∧
      (article126Paragraph1.expected listed refusal
        serious).secondTrigger = .established ↔
      listed = .established ∧ refusal = .established ∧
        serious = .established ∧ range = ⟨500000, 5000000⟩ := by
  change (gatedFine (listed.and refusal) 500000 5000000 = some range ∧
      listed.and serious = .established) ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    and_assoc, and_left_comm, and_comm]

theorem article128_established :
    (article128.expected .established .negated .negated .established
        .negated .established).fine = some ⟨10000000, 50000000⟩ ∧
      (article128.expected .negated .established .established
        .negated .negated .negated).firstTrigger = .established ∧
      (article128.expected .negated .negated .negated .negated
        .established .established).thirdTrigger = .established := by
  decide
theorem article128_gates :
    (article128.expected .undetermined .negated .established
        .negated .negated .negated).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article128.expected .undetermined .negated .established
        .negated .negated .negated).firstTrigger = .undetermined ∧
      (article128.expected .established .negated .undetermined
        .negated .negated .established).fine = none ∧
      (article128.expected .established .negated .undetermined
        .negated .negated .established).thirdTrigger =
        .undetermined := by
  decide
theorem article128_characterization
    (noDisposal noReport conceal forge destroy serious : FactStatus)
    (range : FineRange) :
    (article128.expected noDisposal noReport conceal forge destroy
        serious).fine = some range ↔
      (conceal = .established ∨ forge = .established ∨
        destroy = .established) ∧
        range = ⟨10000000, 50000000⟩ := by
  change gatedFine ((conceal.or forge).or destroy)
      10000000 50000000 = some range ↔ _
  simp [gatedFine_eq_some_iff, factStatus_or_established_iff,
    or_assoc]

theorem article130Paragraph1_established :
    (article130Paragraph1.expected .established .established
        .negated .established .established).fine =
        some ⟨5000000, 20000000⟩ ∧
      (article130Paragraph1.expected .established .negated
        .established .negated .negated).firstTrigger =
        .established := by
  decide
theorem article130Paragraph1_gates :
    (article130Paragraph1.expected .undetermined .established
        .negated .established .established).fine = none ∧
      (article130Paragraph1.expected .established .established
        .negated .undetermined .undetermined).fine =
        some ⟨5000000, 20000000⟩ ∧
      (article130Paragraph1.expected .established .established
        .negated .undetermined .undetermined).secondTrigger =
        .undetermined ∧
      (article130Paragraph1.expected .established .established
        .negated .undetermined .undetermined).thirdTrigger =
        .undetermined := by
  decide
theorem article130Paragraph1_characterization
    (subject allowUnlicensed failDuty serious damage : FactStatus)
    (range : FineRange) :
    (article130Paragraph1.expected subject allowUnlicensed failDuty
        serious damage).fine = some range ∧
      (article130Paragraph1.expected subject allowUnlicensed failDuty
        serious damage).thirdTrigger = .established ↔
      subject = .established ∧
        (allowUnlicensed = .established ∨
          failDuty = .established) ∧
        damage = .established ∧ range = ⟨5000000, 20000000⟩ := by
  change (gatedFine (subject.and (allowUnlicensed.or failDuty))
        5000000 20000000 = some range ∧
      (subject.and (allowUnlicensed.or failDuty)).and damage =
        .established) ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    factStatus_or_established_iff, and_assoc, and_left_comm, and_comm]

theorem article131Paragraph1_established :
    (article131Paragraph1.expected .established .established
        .negated .negated .established .negated).fine =
        some ⟨5000000, 20000000⟩ ∧
      (article131Paragraph1.expected .established .negated
        .negated .established .negated .established).thirdTrigger =
        .established := by
  decide
theorem article131Paragraph1_gates :
    (article131Paragraph1.expected .undetermined .established
        .negated .negated .established .established).fine = none ∧
      (article131Paragraph1.expected .established .undetermined
        .negated .established .undetermined .undetermined).fine =
        some ⟨5000000, 20000000⟩ ∧
      (article131Paragraph1.expected .established .undetermined
        .negated .negated .negated .negated).firstTrigger =
        .undetermined := by
  decide
theorem article131Paragraph1_characterization
    (subject noRegistration noReview failDuty serious damage :
      FactStatus) (range : FineRange) :
    (article131Paragraph1.expected subject noRegistration noReview
        failDuty serious damage).fine = some range ∧
      (article131Paragraph1.expected subject noRegistration noReview
        failDuty serious damage).secondTrigger = .established ↔
      subject = .established ∧
        (noRegistration = .established ∨ noReview = .established ∨
          failDuty = .established) ∧
        serious = .established ∧ range = ⟨5000000, 20000000⟩ := by
  change (gatedFine
        (subject.and ((noRegistration.or noReview).or failDuty))
        5000000 20000000 = some range ∧
      (subject.and ((noRegistration.or noReview).or failDuty)).and
        serious = .established) ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    factStatus_or_established_iff, or_assoc, and_assoc, and_left_comm,
    and_comm]

theorem article133Paragraph1_established :
    (article133Paragraph1.expected .established .negated .negated
        .established .established).fine = some ⟨200000, 5000000⟩ ∧
      (article133Paragraph1.expected .negated .negated .established
        .negated .negated).firstTrigger = .established := by
  decide
theorem article133Paragraph1_gates :
    (article133Paragraph1.expected .undetermined .negated .negated
        .established .established).fine = none ∧
      (article133Paragraph1.expected .established .undetermined
        .negated .undetermined .undetermined).fine =
        some ⟨200000, 5000000⟩ ∧
      (article133Paragraph1.expected .established .undetermined
        .negated .undetermined .undetermined).thirdTrigger =
        .undetermined := by
  decide
theorem article133Paragraph1_characterization
    (refuse obstruct interfere serious publicSecurity : FactStatus)
    (range : FineRange) :
    (article133Paragraph1.expected refuse obstruct interfere serious
        publicSecurity).fine = some range ↔
      (refuse = .established ∨ obstruct = .established ∨
        interfere = .established) ∧ range = ⟨200000, 5000000⟩ := by
  change gatedFine ((refuse.or obstruct).or interfere)
      200000 5000000 = some range ↔ _
  simp [gatedFine_eq_some_iff, factStatus_or_established_iff,
    or_assoc]

theorem article134_established :
    article134.expected 3 = .established ∧
      article134.expected 4 = .established := by
  decide
theorem article134_gates :
    article134.expected 2 = .negated ∧
      article134.expected 0 = .negated := by
  decide
theorem article134_characterization (count : Nat) :
    article134.expected count = .established ↔ 3 ≤ count := by
  by_cases h : 3 ≤ count <;> simp [article134, h]

theorem article135Paragraph1_established :
    article135Paragraph1.expected .established .established =
        .established := by
  decide
theorem article135Paragraph1_gates :
    article135Paragraph1.expected .established .undetermined =
        .undetermined ∧
      article135Paragraph1.expected .negated .established =
        .negated := by
  decide
theorem article135Paragraph1_characterization
    (subject revoked : FactStatus) :
    article135Paragraph1.expected subject revoked = .established ↔
      subject = .established ∧ revoked = .established := by
  change subject.and revoked = .established ↔ _
  simp [factStatus_and_established_iff]

theorem article135Paragraph2_established :
    article135Paragraph2.expected .established .established =
        .established := by
  decide
theorem article135Paragraph2_gates :
    article135Paragraph2.expected .established .undetermined =
        .undetermined ∧
      article135Paragraph2.expected .negated .established =
        .negated := by
  decide
theorem article135Paragraph2_characterization
    (crime sentence : FactStatus) :
    article135Paragraph2.expected crime sentence = .established ↔
      crime = .established ∧ sentence = .established := by
  change crime.and sentence = .established ↔ _
  simp [factStatus_and_established_iff]

theorem article135Paragraph3_established :
    article135Paragraph3.expected .established .negated =
        .established ∧
      article135Paragraph3.expected .negated .established =
        .established := by
  decide
theorem article135Paragraph3_gates :
    article135Paragraph3.expected .undetermined .negated =
        .undetermined ∧
      article135Paragraph3.expected .undetermined .established =
        .established := by
  decide
theorem article135Paragraph3_characterization
    (violateFirst violateSecond : FactStatus) :
    article135Paragraph3.expected violateFirst violateSecond =
        .established ↔
      violateFirst = .established ∨ violateSecond = .established := by
  change violateFirst.or violateSecond = .established ↔ _
  simp [factStatus_or_established_iff]

theorem article136Exemption_established :
    article136Exemption.expected .established .established
        .established = .established := by
  decide
theorem article136Exemption_gates :
    article136Exemption.expected .established .undetermined
        .established = .undetermined ∧
      article136Exemption.expected .established .negated
        .established = .negated := by
  decide
theorem article136Exemption_characterization
    (inspection unknown source : FactStatus) :
    article136Exemption.expected inspection unknown source =
        .established ↔
      inspection = .established ∧ unknown = .established ∧
        source = .established := by
  change (inspection.and unknown).and source = .established ↔ _
  simp [factStatus_and_established_iff, and_assoc]

theorem article136Compensation_established :
    article136Compensation.expected .established = .established := by
  decide
theorem article136Compensation_gates :
    article136Compensation.expected .undetermined = .undetermined ∧
      article136Compensation.expected .negated = .negated := by
  decide
theorem article136Compensation_characterization
    (damage : FactStatus) :
    article136Compensation.expected damage = .established ↔
      damage = .established := by
  cases damage <;> decide

theorem value_tier_threshold_continuity :
    (article122Paragraph1.expected .established .negated
        999999).fine = some ⟨5000000, 10000000⟩ ∧
      (article122Paragraph1.expected .established .negated
        1000000).fine = some ⟨10000000, 20000000⟩ ∧
      (article125Paragraph1.expected .established 999999
        .negated).fine = some ⟨500000, 5000000⟩ ∧
      (article125Paragraph1.expected .established 1000000
        .negated).fine = some ⟨5000000, 10000000⟩ := by
  decide

/- 附随分量三态全称刻画：没收、连带、吊销等每一触发分量补否定与未定
全称充要（未定即既未确立、亦未被否定），不只证肯定充要；
预期按法条原始事实写出。-/
theorem article122Paragraph1_trigger_negated_iff (unlicensedFood : FactStatus) (unlicensedAdditive : FactStatus) (value : Int) :
    (article122Paragraph1.expected unlicensedFood unlicensedAdditive value).trigger = .negated ↔
      (unlicensedFood = .negated ∧ unlicensedAdditive = .negated) := by
  change (unlicensedFood.or unlicensedAdditive) = .negated ↔ _
  cases unlicensedFood <;> cases unlicensedAdditive <;> decide
theorem article122Paragraph1_trigger_undetermined_iff (unlicensedFood : FactStatus) (unlicensedAdditive : FactStatus) (value : Int) :
    (article122Paragraph1.expected unlicensedFood unlicensedAdditive value).trigger = .undetermined ↔
      ¬(unlicensedFood = .established ∨ unlicensedAdditive = .established) ∧ ¬(unlicensedFood = .negated ∧ unlicensedAdditive = .negated) := by
  change (unlicensedFood.or unlicensedAdditive) = .undetermined ↔ _
  cases unlicensedFood <;> cases unlicensedAdditive <;> decide
theorem article122Paragraph2Fine_trigger_negated_iff (knowing : FactStatus) (place : FactStatus) (otherCondition : FactStatus) :
    (article122Paragraph2Fine.expected knowing place otherCondition).trigger = .negated ↔
      (knowing = .negated ∨ (place = .negated ∧ otherCondition = .negated)) := by
  change (knowing.and (place.or otherCondition)) = .negated ↔ _
  cases knowing <;> cases place <;> cases otherCondition <;> decide
theorem article122Paragraph2Fine_trigger_undetermined_iff (knowing : FactStatus) (place : FactStatus) (otherCondition : FactStatus) :
    (article122Paragraph2Fine.expected knowing place otherCondition).trigger = .undetermined ↔
      ¬(knowing = .established ∧ (place = .established ∨ otherCondition = .established)) ∧ ¬(knowing = .negated ∨ (place = .negated ∧ otherCondition = .negated)) := by
  change (knowing.and (place.or otherCondition)) = .undetermined ↔ _
  cases knowing <;> cases place <;> cases otherCondition <;> decide
theorem article122Paragraph2Joint_negated_iff (knowing : FactStatus) (place : FactStatus) (otherCondition : FactStatus) (damage : FactStatus) :
    article122Paragraph2Joint.expected knowing place otherCondition damage = .negated ↔
      ((knowing = .negated ∨ (place = .negated ∧ otherCondition = .negated)) ∨ damage = .negated) := by
  change ((knowing.and (place.or otherCondition)).and damage) = .negated ↔ _
  cases knowing <;> cases place <;> cases otherCondition <;> cases damage <;> decide
theorem article122Paragraph2Joint_undetermined_iff (knowing : FactStatus) (place : FactStatus) (otherCondition : FactStatus) (damage : FactStatus) :
    article122Paragraph2Joint.expected knowing place otherCondition damage = .undetermined ↔
      ¬((knowing = .established ∧ (place = .established ∨ otherCondition = .established)) ∧ damage = .established) ∧ ¬((knowing = .negated ∨ (place = .negated ∧ otherCondition = .negated)) ∨ damage = .negated) := by
  change ((knowing.and (place.or otherCondition)).and damage) = .undetermined ↔ _
  cases knowing <;> cases place <;> cases otherCondition <;> cases damage <;> decide
theorem article123Paragraph1_firstTrigger_negated_iff (listed : FactStatus) (notCrime : FactStatus) (value : Int) (serious : FactStatus) :
    (article123Paragraph1.expected listed notCrime value serious).firstTrigger = .negated ↔
      (listed = .negated ∨ notCrime = .negated) := by
  change (listed.and notCrime) = .negated ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article123Paragraph1_firstTrigger_undetermined_iff (listed : FactStatus) (notCrime : FactStatus) (value : Int) (serious : FactStatus) :
    (article123Paragraph1.expected listed notCrime value serious).firstTrigger = .undetermined ↔
      ¬(listed = .established ∧ notCrime = .established) ∧ ¬(listed = .negated ∨ notCrime = .negated) := by
  change (listed.and notCrime) = .undetermined ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article123Paragraph1_secondTrigger_negated_iff (listed : FactStatus) (notCrime : FactStatus) (value : Int) (serious : FactStatus) :
    (article123Paragraph1.expected listed notCrime value serious).secondTrigger = .negated ↔
      ((listed = .negated ∨ notCrime = .negated) ∨ serious = .negated) := by
  change ((listed.and notCrime).and serious) = .negated ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article123Paragraph1_secondTrigger_undetermined_iff (listed : FactStatus) (notCrime : FactStatus) (value : Int) (serious : FactStatus) :
    (article123Paragraph1.expected listed notCrime value serious).secondTrigger = .undetermined ↔
      ¬((listed = .established ∧ notCrime = .established) ∧ serious = .established) ∧ ¬((listed = .negated ∨ notCrime = .negated) ∨ serious = .negated) := by
  change ((listed.and notCrime).and serious) = .undetermined ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article123Paragraph1Detention_negated_iff (listed : FactStatus) (notCrime : FactStatus) (serious : FactStatus) :
    article123Paragraph1Detention.expected listed notCrime serious = .negated ↔
      ((listed = .negated ∨ notCrime = .negated) ∨ serious = .negated) := by
  change ((listed.and notCrime).and serious) = .negated ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article123Paragraph1Detention_undetermined_iff (listed : FactStatus) (notCrime : FactStatus) (serious : FactStatus) :
    article123Paragraph1Detention.expected listed notCrime serious = .undetermined ↔
      ¬((listed = .established ∧ notCrime = .established) ∧ serious = .established) ∧ ¬((listed = .negated ∨ notCrime = .negated) ∨ serious = .negated) := by
  change ((listed.and notCrime).and serious) = .undetermined ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article123Paragraph2Fine_trigger_negated_iff (knowing : FactStatus) (place : FactStatus) (otherCondition : FactStatus) :
    (article123Paragraph2Fine.expected knowing place otherCondition).trigger = .negated ↔
      (knowing = .negated ∨ (place = .negated ∧ otherCondition = .negated)) := by
  change (knowing.and (place.or otherCondition)) = .negated ↔ _
  cases knowing <;> cases place <;> cases otherCondition <;> decide
theorem article123Paragraph2Fine_trigger_undetermined_iff (knowing : FactStatus) (place : FactStatus) (otherCondition : FactStatus) :
    (article123Paragraph2Fine.expected knowing place otherCondition).trigger = .undetermined ↔
      ¬(knowing = .established ∧ (place = .established ∨ otherCondition = .established)) ∧ ¬(knowing = .negated ∨ (place = .negated ∧ otherCondition = .negated)) := by
  change (knowing.and (place.or otherCondition)) = .undetermined ↔ _
  cases knowing <;> cases place <;> cases otherCondition <;> decide
theorem article123Paragraph2Joint_negated_iff (knowing : FactStatus) (place : FactStatus) (otherCondition : FactStatus) (damage : FactStatus) :
    article123Paragraph2Joint.expected knowing place otherCondition damage = .negated ↔
      ((knowing = .negated ∨ (place = .negated ∧ otherCondition = .negated)) ∨ damage = .negated) := by
  change ((knowing.and (place.or otherCondition)).and damage) = .negated ↔ _
  cases knowing <;> cases place <;> cases otherCondition <;> cases damage <;> decide
theorem article123Paragraph2Joint_undetermined_iff (knowing : FactStatus) (place : FactStatus) (otherCondition : FactStatus) (damage : FactStatus) :
    article123Paragraph2Joint.expected knowing place otherCondition damage = .undetermined ↔
      ¬((knowing = .established ∧ (place = .established ∨ otherCondition = .established)) ∧ damage = .established) ∧ ¬((knowing = .negated ∨ (place = .negated ∧ otherCondition = .negated)) ∨ damage = .negated) := by
  change ((knowing.and (place.or otherCondition)).and damage) = .undetermined ↔ _
  cases knowing <;> cases place <;> cases otherCondition <;> cases damage <;> decide
theorem article123Paragraph3_negated_iff (conduct : FactStatus) :
    article123Paragraph3.expected conduct = .negated ↔
      conduct = .negated := by
  change conduct = .negated ↔ _
  cases conduct <;> decide
theorem article123Paragraph3_undetermined_iff (conduct : FactStatus) :
    article123Paragraph3.expected conduct = .undetermined ↔
      ¬conduct = .established ∧ ¬conduct = .negated := by
  change conduct = .undetermined ↔ _
  cases conduct <;> decide
theorem article124Paragraph1_firstTrigger_negated_iff (listed : FactStatus) (notCrime : FactStatus) (value : Int) (serious : FactStatus) :
    (article124Paragraph1.expected listed notCrime value serious).firstTrigger = .negated ↔
      (listed = .negated ∨ notCrime = .negated) := by
  change (listed.and notCrime) = .negated ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article124Paragraph1_firstTrigger_undetermined_iff (listed : FactStatus) (notCrime : FactStatus) (value : Int) (serious : FactStatus) :
    (article124Paragraph1.expected listed notCrime value serious).firstTrigger = .undetermined ↔
      ¬(listed = .established ∧ notCrime = .established) ∧ ¬(listed = .negated ∨ notCrime = .negated) := by
  change (listed.and notCrime) = .undetermined ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article124Paragraph1_secondTrigger_negated_iff (listed : FactStatus) (notCrime : FactStatus) (value : Int) (serious : FactStatus) :
    (article124Paragraph1.expected listed notCrime value serious).secondTrigger = .negated ↔
      ((listed = .negated ∨ notCrime = .negated) ∨ serious = .negated) := by
  change ((listed.and notCrime).and serious) = .negated ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article124Paragraph1_secondTrigger_undetermined_iff (listed : FactStatus) (notCrime : FactStatus) (value : Int) (serious : FactStatus) :
    (article124Paragraph1.expected listed notCrime value serious).secondTrigger = .undetermined ↔
      ¬((listed = .established ∧ notCrime = .established) ∧ serious = .established) ∧ ¬((listed = .negated ∨ notCrime = .negated) ∨ serious = .negated) := by
  change ((listed.and notCrime).and serious) = .undetermined ↔ _
  cases listed <;> cases notCrime <;> cases serious <;> decide
theorem article124Paragraph2_trigger_negated_iff (conduct : FactStatus) (excluded : FactStatus) (value : Int) (serious : FactStatus) :
    (article124Paragraph2.expected conduct excluded value serious).trigger = .negated ↔
      ((conduct = .negated ∨ excluded = .negated) ∨ serious = .negated) := by
  change ((conduct.and excluded).and serious) = .negated ↔ _
  cases conduct <;> cases excluded <;> cases serious <;> decide
theorem article124Paragraph2_trigger_undetermined_iff (conduct : FactStatus) (excluded : FactStatus) (value : Int) (serious : FactStatus) :
    (article124Paragraph2.expected conduct excluded value serious).trigger = .undetermined ↔
      ¬((conduct = .established ∧ excluded = .established) ∧ serious = .established) ∧ ¬((conduct = .negated ∨ excluded = .negated) ∨ serious = .negated) := by
  change ((conduct.and excluded).and serious) = .undetermined ↔ _
  cases conduct <;> cases excluded <;> cases serious <;> decide
theorem article124Paragraph3_trigger_negated_iff (unassessed : FactStatus) (substandard : FactStatus) (value : Int) (serious : FactStatus) :
    (article124Paragraph3.expected unassessed substandard value serious).trigger = .negated ↔
      ((unassessed = .negated ∧ substandard = .negated) ∨ serious = .negated) := by
  change ((unassessed.or substandard).and serious) = .negated ↔ _
  cases unassessed <;> cases substandard <;> cases serious <;> decide
theorem article124Paragraph3_trigger_undetermined_iff (unassessed : FactStatus) (substandard : FactStatus) (value : Int) (serious : FactStatus) :
    (article124Paragraph3.expected unassessed substandard value serious).trigger = .undetermined ↔
      ¬((unassessed = .established ∨ substandard = .established) ∧ serious = .established) ∧ ¬((unassessed = .negated ∧ substandard = .negated) ∨ serious = .negated) := by
  change ((unassessed.or substandard).and serious) = .undetermined ↔ _
  cases unassessed <;> cases substandard <;> cases serious <;> decide
theorem article125Paragraph1_firstTrigger_negated_iff (listed : FactStatus) (value : Int) (serious : FactStatus) :
    (article125Paragraph1.expected listed value serious).firstTrigger = .negated ↔
      listed = .negated := by
  change listed = .negated ↔ _
  cases listed <;> cases serious <;> decide
theorem article125Paragraph1_firstTrigger_undetermined_iff (listed : FactStatus) (value : Int) (serious : FactStatus) :
    (article125Paragraph1.expected listed value serious).firstTrigger = .undetermined ↔
      ¬listed = .established ∧ ¬listed = .negated := by
  change listed = .undetermined ↔ _
  cases listed <;> cases serious <;> decide
theorem article125Paragraph1_secondTrigger_negated_iff (listed : FactStatus) (value : Int) (serious : FactStatus) :
    (article125Paragraph1.expected listed value serious).secondTrigger = .negated ↔
      (listed = .negated ∨ serious = .negated) := by
  change (listed.and serious) = .negated ↔ _
  cases listed <;> cases serious <;> decide
theorem article125Paragraph1_secondTrigger_undetermined_iff (listed : FactStatus) (value : Int) (serious : FactStatus) :
    (article125Paragraph1.expected listed value serious).secondTrigger = .undetermined ↔
      ¬(listed = .established ∧ serious = .established) ∧ ¬(listed = .negated ∨ serious = .negated) := by
  change (listed.and serious) = .undetermined ↔ _
  cases listed <;> cases serious <;> decide
theorem article125Paragraph2_trigger_negated_iff (defect : FactStatus) (safe : FactStatus) (noMislead : FactStatus) (refusal : FactStatus) :
    (article125Paragraph2.expected defect safe noMislead refusal).trigger = .negated ↔
      ((defect = .negated ∨ safe = .negated) ∨ noMislead = .negated) := by
  change ((defect.and safe).and noMislead) = .negated ↔ _
  cases defect <;> cases safe <;> cases noMislead <;> cases refusal <;> decide
theorem article125Paragraph2_trigger_undetermined_iff (defect : FactStatus) (safe : FactStatus) (noMislead : FactStatus) (refusal : FactStatus) :
    (article125Paragraph2.expected defect safe noMislead refusal).trigger = .undetermined ↔
      ¬((defect = .established ∧ safe = .established) ∧ noMislead = .established) ∧ ¬((defect = .negated ∨ safe = .negated) ∨ noMislead = .negated) := by
  change ((defect.and safe).and noMislead) = .undetermined ↔ _
  cases defect <;> cases safe <;> cases noMislead <;> cases refusal <;> decide
theorem article126Paragraph1_firstTrigger_negated_iff (listed : FactStatus) (refusal : FactStatus) (serious : FactStatus) :
    (article126Paragraph1.expected listed refusal serious).firstTrigger = .negated ↔
      listed = .negated := by
  change listed = .negated ↔ _
  cases listed <;> cases refusal <;> cases serious <;> decide
theorem article126Paragraph1_firstTrigger_undetermined_iff (listed : FactStatus) (refusal : FactStatus) (serious : FactStatus) :
    (article126Paragraph1.expected listed refusal serious).firstTrigger = .undetermined ↔
      ¬listed = .established ∧ ¬listed = .negated := by
  change listed = .undetermined ↔ _
  cases listed <;> cases refusal <;> cases serious <;> decide
theorem article126Paragraph1_secondTrigger_negated_iff (listed : FactStatus) (refusal : FactStatus) (serious : FactStatus) :
    (article126Paragraph1.expected listed refusal serious).secondTrigger = .negated ↔
      (listed = .negated ∨ serious = .negated) := by
  change (listed.and serious) = .negated ↔ _
  cases listed <;> cases refusal <;> cases serious <;> decide
theorem article126Paragraph1_secondTrigger_undetermined_iff (listed : FactStatus) (refusal : FactStatus) (serious : FactStatus) :
    (article126Paragraph1.expected listed refusal serious).secondTrigger = .undetermined ↔
      ¬(listed = .established ∧ serious = .established) ∧ ¬(listed = .negated ∨ serious = .negated) := by
  change (listed.and serious) = .undetermined ↔ _
  cases listed <;> cases refusal <;> cases serious <;> decide
theorem article128_firstTrigger_negated_iff (noDisposal : FactStatus) (noReport : FactStatus) (conceal : FactStatus) (forge : FactStatus) (destroy : FactStatus) (serious : FactStatus) :
    (article128.expected noDisposal noReport conceal forge destroy serious).firstTrigger = .negated ↔
      (noDisposal = .negated ∧ noReport = .negated) := by
  change (noDisposal.or noReport) = .negated ↔ _
  cases noDisposal <;> cases noReport <;> cases conceal <;> cases forge <;> cases destroy <;> cases serious <;> decide
theorem article128_firstTrigger_undetermined_iff (noDisposal : FactStatus) (noReport : FactStatus) (conceal : FactStatus) (forge : FactStatus) (destroy : FactStatus) (serious : FactStatus) :
    (article128.expected noDisposal noReport conceal forge destroy serious).firstTrigger = .undetermined ↔
      ¬(noDisposal = .established ∨ noReport = .established) ∧ ¬(noDisposal = .negated ∧ noReport = .negated) := by
  change (noDisposal.or noReport) = .undetermined ↔ _
  cases noDisposal <;> cases noReport <;> cases conceal <;> cases forge <;> cases destroy <;> cases serious <;> decide
theorem article128_secondTrigger_negated_iff (noDisposal : FactStatus) (noReport : FactStatus) (conceal : FactStatus) (forge : FactStatus) (destroy : FactStatus) (serious : FactStatus) :
    (article128.expected noDisposal noReport conceal forge destroy serious).secondTrigger = .negated ↔
      ((conceal = .negated ∧ forge = .negated) ∧ destroy = .negated) := by
  change ((conceal.or forge).or destroy) = .negated ↔ _
  cases noDisposal <;> cases noReport <;> cases conceal <;> cases forge <;> cases destroy <;> cases serious <;> decide
theorem article128_secondTrigger_undetermined_iff (noDisposal : FactStatus) (noReport : FactStatus) (conceal : FactStatus) (forge : FactStatus) (destroy : FactStatus) (serious : FactStatus) :
    (article128.expected noDisposal noReport conceal forge destroy serious).secondTrigger = .undetermined ↔
      ¬((conceal = .established ∨ forge = .established) ∨ destroy = .established) ∧ ¬((conceal = .negated ∧ forge = .negated) ∧ destroy = .negated) := by
  change ((conceal.or forge).or destroy) = .undetermined ↔ _
  cases noDisposal <;> cases noReport <;> cases conceal <;> cases forge <;> cases destroy <;> cases serious <;> decide
theorem article128_thirdTrigger_negated_iff (noDisposal : FactStatus) (noReport : FactStatus) (conceal : FactStatus) (forge : FactStatus) (destroy : FactStatus) (serious : FactStatus) :
    (article128.expected noDisposal noReport conceal forge destroy serious).thirdTrigger = .negated ↔
      (((conceal = .negated ∧ forge = .negated) ∧ destroy = .negated) ∨ serious = .negated) := by
  change (((conceal.or forge).or destroy).and serious) = .negated ↔ _
  cases noDisposal <;> cases noReport <;> cases conceal <;> cases forge <;> cases destroy <;> cases serious <;> decide
theorem article128_thirdTrigger_undetermined_iff (noDisposal : FactStatus) (noReport : FactStatus) (conceal : FactStatus) (forge : FactStatus) (destroy : FactStatus) (serious : FactStatus) :
    (article128.expected noDisposal noReport conceal forge destroy serious).thirdTrigger = .undetermined ↔
      ¬(((conceal = .established ∨ forge = .established) ∨ destroy = .established) ∧ serious = .established) ∧ ¬(((conceal = .negated ∧ forge = .negated) ∧ destroy = .negated) ∨ serious = .negated) := by
  change (((conceal.or forge).or destroy).and serious) = .undetermined ↔ _
  cases noDisposal <;> cases noReport <;> cases conceal <;> cases forge <;> cases destroy <;> cases serious <;> decide
theorem article130Paragraph1_firstTrigger_negated_iff (subject : FactStatus) (allowUnlicensed : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article130Paragraph1.expected subject allowUnlicensed failDuty serious damage).firstTrigger = .negated ↔
      (subject = .negated ∨ (allowUnlicensed = .negated ∧ failDuty = .negated)) := by
  change (subject.and (allowUnlicensed.or failDuty)) = .negated ↔ _
  cases subject <;> cases allowUnlicensed <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article130Paragraph1_firstTrigger_undetermined_iff (subject : FactStatus) (allowUnlicensed : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article130Paragraph1.expected subject allowUnlicensed failDuty serious damage).firstTrigger = .undetermined ↔
      ¬(subject = .established ∧ (allowUnlicensed = .established ∨ failDuty = .established)) ∧ ¬(subject = .negated ∨ (allowUnlicensed = .negated ∧ failDuty = .negated)) := by
  change (subject.and (allowUnlicensed.or failDuty)) = .undetermined ↔ _
  cases subject <;> cases allowUnlicensed <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article130Paragraph1_secondTrigger_negated_iff (subject : FactStatus) (allowUnlicensed : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article130Paragraph1.expected subject allowUnlicensed failDuty serious damage).secondTrigger = .negated ↔
      ((subject = .negated ∨ (allowUnlicensed = .negated ∧ failDuty = .negated)) ∨ serious = .negated) := by
  change ((subject.and (allowUnlicensed.or failDuty)).and serious) = .negated ↔ _
  cases subject <;> cases allowUnlicensed <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article130Paragraph1_secondTrigger_undetermined_iff (subject : FactStatus) (allowUnlicensed : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article130Paragraph1.expected subject allowUnlicensed failDuty serious damage).secondTrigger = .undetermined ↔
      ¬((subject = .established ∧ (allowUnlicensed = .established ∨ failDuty = .established)) ∧ serious = .established) ∧ ¬((subject = .negated ∨ (allowUnlicensed = .negated ∧ failDuty = .negated)) ∨ serious = .negated) := by
  change ((subject.and (allowUnlicensed.or failDuty)).and serious) = .undetermined ↔ _
  cases subject <;> cases allowUnlicensed <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article130Paragraph1_thirdTrigger_negated_iff (subject : FactStatus) (allowUnlicensed : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article130Paragraph1.expected subject allowUnlicensed failDuty serious damage).thirdTrigger = .negated ↔
      ((subject = .negated ∨ (allowUnlicensed = .negated ∧ failDuty = .negated)) ∨ damage = .negated) := by
  change ((subject.and (allowUnlicensed.or failDuty)).and damage) = .negated ↔ _
  cases subject <;> cases allowUnlicensed <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article130Paragraph1_thirdTrigger_undetermined_iff (subject : FactStatus) (allowUnlicensed : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article130Paragraph1.expected subject allowUnlicensed failDuty serious damage).thirdTrigger = .undetermined ↔
      ¬((subject = .established ∧ (allowUnlicensed = .established ∨ failDuty = .established)) ∧ damage = .established) ∧ ¬((subject = .negated ∨ (allowUnlicensed = .negated ∧ failDuty = .negated)) ∨ damage = .negated) := by
  change ((subject.and (allowUnlicensed.or failDuty)).and damage) = .undetermined ↔ _
  cases subject <;> cases allowUnlicensed <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article131Paragraph1_firstTrigger_negated_iff (subject : FactStatus) (noRegistration : FactStatus) (noReview : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article131Paragraph1.expected subject noRegistration noReview failDuty serious damage).firstTrigger = .negated ↔
      (subject = .negated ∨ ((noRegistration = .negated ∧ noReview = .negated) ∧ failDuty = .negated)) := by
  change (subject.and ((noRegistration.or noReview).or failDuty)) = .negated ↔ _
  cases subject <;> cases noRegistration <;> cases noReview <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article131Paragraph1_firstTrigger_undetermined_iff (subject : FactStatus) (noRegistration : FactStatus) (noReview : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article131Paragraph1.expected subject noRegistration noReview failDuty serious damage).firstTrigger = .undetermined ↔
      ¬(subject = .established ∧ ((noRegistration = .established ∨ noReview = .established) ∨ failDuty = .established)) ∧ ¬(subject = .negated ∨ ((noRegistration = .negated ∧ noReview = .negated) ∧ failDuty = .negated)) := by
  change (subject.and ((noRegistration.or noReview).or failDuty)) = .undetermined ↔ _
  cases subject <;> cases noRegistration <;> cases noReview <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article131Paragraph1_secondTrigger_negated_iff (subject : FactStatus) (noRegistration : FactStatus) (noReview : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article131Paragraph1.expected subject noRegistration noReview failDuty serious damage).secondTrigger = .negated ↔
      ((subject = .negated ∨ ((noRegistration = .negated ∧ noReview = .negated) ∧ failDuty = .negated)) ∨ serious = .negated) := by
  change ((subject.and ((noRegistration.or noReview).or failDuty)).and serious) = .negated ↔ _
  cases subject <;> cases noRegistration <;> cases noReview <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article131Paragraph1_secondTrigger_undetermined_iff (subject : FactStatus) (noRegistration : FactStatus) (noReview : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article131Paragraph1.expected subject noRegistration noReview failDuty serious damage).secondTrigger = .undetermined ↔
      ¬((subject = .established ∧ ((noRegistration = .established ∨ noReview = .established) ∨ failDuty = .established)) ∧ serious = .established) ∧ ¬((subject = .negated ∨ ((noRegistration = .negated ∧ noReview = .negated) ∧ failDuty = .negated)) ∨ serious = .negated) := by
  change ((subject.and ((noRegistration.or noReview).or failDuty)).and serious) = .undetermined ↔ _
  cases subject <;> cases noRegistration <;> cases noReview <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article131Paragraph1_thirdTrigger_negated_iff (subject : FactStatus) (noRegistration : FactStatus) (noReview : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article131Paragraph1.expected subject noRegistration noReview failDuty serious damage).thirdTrigger = .negated ↔
      ((subject = .negated ∨ ((noRegistration = .negated ∧ noReview = .negated) ∧ failDuty = .negated)) ∨ damage = .negated) := by
  change ((subject.and ((noRegistration.or noReview).or failDuty)).and damage) = .negated ↔ _
  cases subject <;> cases noRegistration <;> cases noReview <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article131Paragraph1_thirdTrigger_undetermined_iff (subject : FactStatus) (noRegistration : FactStatus) (noReview : FactStatus) (failDuty : FactStatus) (serious : FactStatus) (damage : FactStatus) :
    (article131Paragraph1.expected subject noRegistration noReview failDuty serious damage).thirdTrigger = .undetermined ↔
      ¬((subject = .established ∧ ((noRegistration = .established ∨ noReview = .established) ∨ failDuty = .established)) ∧ damage = .established) ∧ ¬((subject = .negated ∨ ((noRegistration = .negated ∧ noReview = .negated) ∧ failDuty = .negated)) ∨ damage = .negated) := by
  change ((subject.and ((noRegistration.or noReview).or failDuty)).and damage) = .undetermined ↔ _
  cases subject <;> cases noRegistration <;> cases noReview <;> cases failDuty <;> cases serious <;> cases damage <;> decide
theorem article133Paragraph1_firstTrigger_negated_iff (refuse : FactStatus) (obstruct : FactStatus) (interfere : FactStatus) (serious : FactStatus) (publicSecurity : FactStatus) :
    (article133Paragraph1.expected refuse obstruct interfere serious publicSecurity).firstTrigger = .negated ↔
      ((refuse = .negated ∧ obstruct = .negated) ∧ interfere = .negated) := by
  change ((refuse.or obstruct).or interfere) = .negated ↔ _
  cases refuse <;> cases obstruct <;> cases interfere <;> cases serious <;> cases publicSecurity <;> decide
theorem article133Paragraph1_firstTrigger_undetermined_iff (refuse : FactStatus) (obstruct : FactStatus) (interfere : FactStatus) (serious : FactStatus) (publicSecurity : FactStatus) :
    (article133Paragraph1.expected refuse obstruct interfere serious publicSecurity).firstTrigger = .undetermined ↔
      ¬((refuse = .established ∨ obstruct = .established) ∨ interfere = .established) ∧ ¬((refuse = .negated ∧ obstruct = .negated) ∧ interfere = .negated) := by
  change ((refuse.or obstruct).or interfere) = .undetermined ↔ _
  cases refuse <;> cases obstruct <;> cases interfere <;> cases serious <;> cases publicSecurity <;> decide
theorem article133Paragraph1_secondTrigger_negated_iff (refuse : FactStatus) (obstruct : FactStatus) (interfere : FactStatus) (serious : FactStatus) (publicSecurity : FactStatus) :
    (article133Paragraph1.expected refuse obstruct interfere serious publicSecurity).secondTrigger = .negated ↔
      (((refuse = .negated ∧ obstruct = .negated) ∧ interfere = .negated) ∨ serious = .negated) := by
  change (((refuse.or obstruct).or interfere).and serious) = .negated ↔ _
  cases refuse <;> cases obstruct <;> cases interfere <;> cases serious <;> cases publicSecurity <;> decide
theorem article133Paragraph1_secondTrigger_undetermined_iff (refuse : FactStatus) (obstruct : FactStatus) (interfere : FactStatus) (serious : FactStatus) (publicSecurity : FactStatus) :
    (article133Paragraph1.expected refuse obstruct interfere serious publicSecurity).secondTrigger = .undetermined ↔
      ¬(((refuse = .established ∨ obstruct = .established) ∨ interfere = .established) ∧ serious = .established) ∧ ¬(((refuse = .negated ∧ obstruct = .negated) ∧ interfere = .negated) ∨ serious = .negated) := by
  change (((refuse.or obstruct).or interfere).and serious) = .undetermined ↔ _
  cases refuse <;> cases obstruct <;> cases interfere <;> cases serious <;> cases publicSecurity <;> decide
theorem article133Paragraph1_thirdTrigger_negated_iff (refuse : FactStatus) (obstruct : FactStatus) (interfere : FactStatus) (serious : FactStatus) (publicSecurity : FactStatus) :
    (article133Paragraph1.expected refuse obstruct interfere serious publicSecurity).thirdTrigger = .negated ↔
      (((refuse = .negated ∧ obstruct = .negated) ∧ interfere = .negated) ∨ publicSecurity = .negated) := by
  change (((refuse.or obstruct).or interfere).and publicSecurity) = .negated ↔ _
  cases refuse <;> cases obstruct <;> cases interfere <;> cases serious <;> cases publicSecurity <;> decide
theorem article133Paragraph1_thirdTrigger_undetermined_iff (refuse : FactStatus) (obstruct : FactStatus) (interfere : FactStatus) (serious : FactStatus) (publicSecurity : FactStatus) :
    (article133Paragraph1.expected refuse obstruct interfere serious publicSecurity).thirdTrigger = .undetermined ↔
      ¬(((refuse = .established ∨ obstruct = .established) ∨ interfere = .established) ∧ publicSecurity = .established) ∧ ¬(((refuse = .negated ∧ obstruct = .negated) ∧ interfere = .negated) ∨ publicSecurity = .negated) := by
  change (((refuse.or obstruct).or interfere).and publicSecurity) = .undetermined ↔ _
  cases refuse <;> cases obstruct <;> cases interfere <;> cases serious <;> cases publicSecurity <;> decide
theorem article135Paragraph1_negated_iff (subject : FactStatus) (revoked : FactStatus) :
    article135Paragraph1.expected subject revoked = .negated ↔
      (subject = .negated ∨ revoked = .negated) := by
  change (subject.and revoked) = .negated ↔ _
  cases subject <;> cases revoked <;> decide
theorem article135Paragraph1_undetermined_iff (subject : FactStatus) (revoked : FactStatus) :
    article135Paragraph1.expected subject revoked = .undetermined ↔
      ¬(subject = .established ∧ revoked = .established) ∧ ¬(subject = .negated ∨ revoked = .negated) := by
  change (subject.and revoked) = .undetermined ↔ _
  cases subject <;> cases revoked <;> decide
theorem article135Paragraph2_negated_iff (crime : FactStatus) (sentence : FactStatus) :
    article135Paragraph2.expected crime sentence = .negated ↔
      (crime = .negated ∨ sentence = .negated) := by
  change (crime.and sentence) = .negated ↔ _
  cases crime <;> cases sentence <;> decide
theorem article135Paragraph2_undetermined_iff (crime : FactStatus) (sentence : FactStatus) :
    article135Paragraph2.expected crime sentence = .undetermined ↔
      ¬(crime = .established ∧ sentence = .established) ∧ ¬(crime = .negated ∨ sentence = .negated) := by
  change (crime.and sentence) = .undetermined ↔ _
  cases crime <;> cases sentence <;> decide
theorem article135Paragraph3_negated_iff (violateFirst : FactStatus) (violateSecond : FactStatus) :
    article135Paragraph3.expected violateFirst violateSecond = .negated ↔
      (violateFirst = .negated ∧ violateSecond = .negated) := by
  change (violateFirst.or violateSecond) = .negated ↔ _
  cases violateFirst <;> cases violateSecond <;> decide
theorem article135Paragraph3_undetermined_iff (violateFirst : FactStatus) (violateSecond : FactStatus) :
    article135Paragraph3.expected violateFirst violateSecond = .undetermined ↔
      ¬(violateFirst = .established ∨ violateSecond = .established) ∧ ¬(violateFirst = .negated ∧ violateSecond = .negated) := by
  change (violateFirst.or violateSecond) = .undetermined ↔ _
  cases violateFirst <;> cases violateSecond <;> decide
theorem article136Exemption_negated_iff (inspection : FactStatus) (unknown : FactStatus) (source : FactStatus) :
    article136Exemption.expected inspection unknown source = .negated ↔
      ((inspection = .negated ∨ unknown = .negated) ∨ source = .negated) := by
  change ((inspection.and unknown).and source) = .negated ↔ _
  cases inspection <;> cases unknown <;> cases source <;> decide
theorem article136Exemption_undetermined_iff (inspection : FactStatus) (unknown : FactStatus) (source : FactStatus) :
    article136Exemption.expected inspection unknown source = .undetermined ↔
      ¬((inspection = .established ∧ unknown = .established) ∧ source = .established) ∧ ¬((inspection = .negated ∨ unknown = .negated) ∨ source = .negated) := by
  change ((inspection.and unknown).and source) = .undetermined ↔ _
  cases inspection <;> cases unknown <;> cases source <;> decide
theorem article136Compensation_negated_iff (damage : FactStatus) :
    article136Compensation.expected damage = .negated ↔
      damage = .negated := by
  change damage = .negated ↔ _
  cases damage <;> decide
theorem article136Compensation_undetermined_iff (damage : FactStatus) :
    article136Compensation.expected damage = .undetermined ↔
      ¬damage = .established ∧ ¬damage = .negated := by
  change damage = .undetermined ↔ _
  cases damage <;> decide
theorem article134_negated_iff (count : Nat) :
    article134.expected count = .negated ↔ count < 3 := by
  by_cases h : 3 ≤ count <;> simp [article134, h, Nat.lt_of_not_le]
theorem article134_never_undetermined (count : Nat) :
    article134.expected count ≠ .undetermined := by
  by_cases h : 3 ≤ count <;> simp [article134, h]
theorem article122Paragraph1_confiscation_cases :
    (article122Paragraph1.expected .negated .established
        1000000).trigger = .established ∧
      (article122Paragraph1.expected .negated .established
        1000000).fine = some ⟨10000000, 20000000⟩ ∧
      (article122Paragraph1.expected .established .negated
        1000000).trigger = .established ∧
      (article122Paragraph1.expected .negated .negated
        1000000).trigger = .negated ∧
      (article122Paragraph1.expected .undetermined .negated
        1000000).trigger = .undetermined ∧
      (article122Paragraph1.expected .negated .undetermined
        1000000).trigger = .undetermined := by
  decide
theorem article122Paragraph2Joint_help_swap_cases :
    article122Paragraph2Joint.expected .established .negated
        .established .undetermined = .undetermined ∧
      article122Paragraph2Joint.expected .established .established
        .negated .undetermined = .undetermined ∧
      article122Paragraph2Joint.expected .established .negated
        .established .negated = .negated ∧
      article122Paragraph2Joint.expected .established .established
        .negated .negated = .negated ∧
      article123Paragraph2Joint.expected .established .negated
        .established .undetermined = .undetermined ∧
      article123Paragraph2Joint.expected .established .negated
        .established .negated = .negated := by
  decide
