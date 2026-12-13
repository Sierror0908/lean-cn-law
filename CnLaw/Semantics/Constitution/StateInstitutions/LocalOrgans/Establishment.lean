import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 形式化范围：中华人民共和国宪法第95、96条（2018年文本）
- 第95条第一至三款：地方人大、政府与自治机关的设置、法定组织和工作及引述的基本原则。
- 第96条第一、二款：地方国家权力机关性质及县级以上地方人大常委会设置要求。
不代替组织法或具体机关事实认定。

## 组织类别与法定设立要求
第95条第一款列举地方人大与人民政府的设置单位，第三款另列民族自治机关；第二款及第三款中依法规定的事项范围不同。
模型将机关类别与具体机关存在的事实分开，使用有限类型表达列举；外部名称若未被核定，不据字符串推测层级或身份。
第96条第一款确定地方国家权力机关为地方人大，第二款“县级以上”按包含县级的普通文义建模。
县级、低于县级和层级未知分别得到成立、否定及待定；这里只判断法律是否要求设立常委会，不证明现实已设立。
第96条单独的真实对照包含县级端点、错范围、错版、缺记录及未知表达；相应法律组织程序仍由其他法源补充。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans

open CnLaw.Organization

/-! ## 共用类型（非独立法律判断） -/

/-- 第95条列举的行政单位类型，包括普通设立范围和自治地方；类型不表示机关实际存在。 -/
@[legal_model, legal_non_action] inductive Unit where
  | province | municipality | county | city | municipalDistrict | township | ethnicTownship | town
  | autonomousRegion | autonomousPrefecture | autonomousCounty
  deriving DecidableEq, Repr

/-- 第95—96条所涉地方人大、政府和自治机关；类别不等于个案机关身份。 -/
@[legal_model, legal_non_action] inductive Organ where | congress | government | autonomousOrgan | standingCommittee deriving DecidableEq

/-- 第96条第二款以县级为包含端点。输入须对应同一地方人大及其实际层级。
第96条的县级分界划为低于、等于和高于；不使用整数暗示这些级别可任意相加。 -/
@[legal_model, legal_non_action] inductive Level where | belowCounty | county | aboveCounty deriving DecidableEq

/-- 第95条由法律规定的组织、工作事项，具体法律内容需要另查。 -/
@[legal_model, legal_non_action] inductive Matter where | organization | work deriving DecidableEq

/-! ## 第95条第一至三款：地方机关设置与法定组织（第三款与前两款共用分类） -/


@[legal_model] def unitsInFirstParagraph : List Unit :=
  [.province,.municipality,.county,.city,.municipalDistrict,.township,.ethnicTownship,.town]

/-- 第95条第三款明确民族自治地方的自治机关适用范围。 -/
@[legal_model] def autonomousUnits : List Unit := [.autonomousRegion,.autonomousPrefecture,.autonomousCounty]

/-- 第95条逐款明列的设置要求。自治机关的具体组成另见第六节。
普通单位设置人大和政府，民族自治地方另设置自治机关。该布尔值核对条文设立要求，不是组织登记事实。 -/
@[legal_model] def requiredByArt95 (unit : Unit) (organ : Organ) :=
  match organ with
  | .congress | .government => unitsInFirstParagraph.contains unit
  | .autonomousOrgan => autonomousUnits.contains unit
  | .standingCommittee => false

/-- 第95条第二、三款转引法律的范围。自治机关还须遵循第三章第五、六节的基本原则。
按第95条区分人大、政府的法定组织，与自治机关依法确定组织和工作；空列表不推论实际没有其它法定义务。 -/
@[legal_model] def statutoryMatters : Organ → List Matter
  | .congress | .government => [.organization]
  | .autonomousOrgan => [.organization,.work]
  | .standingCommittee => []

/-- 第三章中自治机关组织和工作立法须遵循基本原则的两节。
第95条第三款指向第三章第五、六节基本原则；仅引用节号，不自动形成每一种自治机关权限。 -/
@[legal_model] def autonomousPrincipleSections : List Nat := [5,6]

@[legal_source] def source2018Art95p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨95,0⟩,"1"⟩
  quotation := "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。"

@[legal_source] def source2018Art95p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨95,0⟩,"3"⟩
  quotation := "自治区、自治州、自治县设立自治机关。自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定。"

def localEstablishmentReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art95p1
  methods := [.literal,.systematic]
  conclusion := "第一款逐一确定设置人大和政府的单位；第三款另列自治机关。未列入本款不等于其他法源禁止设置。"
  scopeNote := "仅按两款明列单位及机关比较。"
  supporting := [⟨source2018Art95p3,.relatedProvision,"自治机关的三个明列单位。"⟩]
  externalFacts := ["机关所属行政单位及其类别。"]

/-- 从实际设立谓词计算完整单位—机关配对，不把自治机关与普通设置范围互换。 -/
@[legal_model] def establishmentPairs (units : List Unit) : List (Unit × Organ) :=
  units.flatMap (fun u => ([Organ.congress,.government,.autonomousOrgan,.standingCommittee].filter (requiredByArt95 u)).map (fun o => (u,o)))

@[legal_model] def ordinaryEstablishmentPairs : CnLaw.LegalModel (List (Unit × Organ)) :=
  ⟨{ source := source2018Art95p1, methods := [.literal]
     conclusion := "普通行政单位设置人大和政府。"
     scopeNote := "仅本款所列单位与机关。" }, (establishmentPairs unitsInFirstParagraph)⟩

@[legal_model] def ordinaryEstablishmentMapping : CnLaw.LegalModel.EnumerationMapping ordinaryEstablishmentPairs :=
  { entries := [("省",[(.province,.congress),(.province,.government)]), ("直辖市",[(.municipality,.congress),(.municipality,.government)]), ("县",[(.county,.congress),(.county,.government)]), ("市",[(.city,.congress),(.city,.government)]), ("市辖区",[(.municipalDistrict,.congress),(.municipalDistrict,.government)]), ("乡",[(.township,.congress),(.township,.government)]), ("民族乡",[(.ethnicTownship,.congress),(.ethnicTownship,.government)]), ("镇",[(.town,.congress),(.town,.government)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def autonomousEstablishmentPairs : CnLaw.LegalModel (List (Unit × Organ)) :=
  ⟨{ source := source2018Art95p3, methods := [.literal]
     conclusion := "自治地方设置自治机关。"
     scopeNote := "具体自治机关的法律性质及组成另查。" }, (establishmentPairs autonomousUnits)⟩

@[legal_model] def autonomousEstablishmentMapping : CnLaw.LegalModel.EnumerationMapping autonomousEstablishmentPairs :=
  { entries := [("自治区",[(.autonomousRegion,.autonomousOrgan)]), ("自治州",[(.autonomousPrefecture,.autonomousOrgan)]), ("自治县",[(.autonomousCounty,.autonomousOrgan)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-- 从已绑定的单位—机关配对解码原文单位，不另维护硬编码名称表。 -/
@[legal_model] def unitFromText (text : String) : Option Unit := do
  let pairs ← ordinaryEstablishmentMapping.decode text <|> autonomousEstablishmentMapping.decode text
  let first :: _ := pairs | none
  return first.1

@[legal_model] def localEstablishmentModelBinding :=
  CnLaw.LegalModel.mk localEstablishmentReading ((requiredByArt95, unitsInFirstParagraph, autonomousUnits, unitFromText))

@[legal_source] def source2018Art95p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨95,0⟩,"2"⟩
  quotation := "地方各级人民代表大会和地方各级人民政府的组织由法律规定。"

def localOrganizationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art95p2
  methods := [.literal,.systematic]
  conclusion := "地方人大和政府的组织由法律规定；自治机关的组织和工作均由法律规定并遵循两节原则。"
  scopeNote := "仅区分本条明示的组织、工作及所引宪法章节，不代替具体组织法。"
  supporting := [⟨source2018Art95p3,.relatedProvision,"自治机关的工作及组织、第五六节引用。"⟩]

@[legal_model] def localOrganizationModelBinding :=
  CnLaw.LegalModel.mk localOrganizationReading ((statutoryMatters, autonomousPrincipleSections))

@[legal_model] def ordinaryStatutoryMatters : CnLaw.LegalModel (List (Organ × Matter)) :=
  ⟨{ source := source2018Art95p2, methods := [.literal]
     conclusion := "地方人大和政府的组织由法律规定。"
     scopeNote := "不推定其他法律事项。" }, ([Organ.congress,.government].flatMap (fun o => (statutoryMatters o).map (fun m => (o,m))))⟩

@[legal_model] def ordinaryMattersMapping : CnLaw.LegalModel.EnumerationMapping ordinaryStatutoryMatters :=
  { entries := [("地方各级人民代表大会和地方各级人民政府的组织",[(.congress,.organization),(.government,.organization)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def autonomousStatutoryMatters : CnLaw.LegalModel (List (Organ × Matter)) :=
  ⟨{ source := source2018Art95p3, methods := [.literal]
     conclusion := "自治机关的组织和工作依法确定。"
     scopeNote := "不推定具体制度内容。" }, ((statutoryMatters .autonomousOrgan).map (fun m => (.autonomousOrgan,m)))⟩

@[legal_model] def autonomousMattersMapping : CnLaw.LegalModel.EnumerationMapping autonomousStatutoryMatters :=
  { entries := [("自治机关的组织和工作",[(.autonomousOrgan,.organization),(.autonomousOrgan,.work)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def autonomousPrincipleSectionBinding : CnLaw.LegalModel (List Nat) :=
  ⟨{ source := source2018Art95p3, methods := [.literal]
     conclusion := "引第三章第五、六节基本原则。"
     scopeNote := "仅表示所引节号，不推定权限。" }, autonomousPrincipleSections⟩

@[legal_model] def autonomousPrincipleSectionMapping : CnLaw.LegalModel.EnumerationMapping autonomousPrincipleSectionBinding :=
  { entries := [("第三章第五节、第六节",[5,6])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ### 模型回归 -/

-- 民族乡是独立法定类别，不将名称近似等同于自治地方。
example : unitFromText "民族乡" = some .ethnicTownship := by decide
-- 县级普通地方人大属于第95条的设置要求。
example : requiredByArt95 .county .congress = true := by decide
-- 自治机关的组织、工作两事项均依法规定；具体规定的内容需另查。
example : statutoryMatters .autonomousOrgan = [.organization,.work] := by decide

/-! ## 第96条第一款：地方国家权力机关 -/


@[legal_model] def organOfLocalStatePower : Organ := .congress

@[legal_source] def source2018Art96p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨96,0⟩,"1"⟩
  quotation := "地方各级人民代表大会是地方国家权力机关。"

def localStatePowerReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art96p1
  methods := [.literal]
  conclusion := "地方各级人民代表大会是地方国家权力机关。"
  scopeNote := "机关性质，不推出所有具体职权或其实际行使。"

@[legal_model] def localStatePowerModelBinding :=
  CnLaw.LegalModel.mk localStatePowerReading (organOfLocalStatePower)

/-! ### 模型回归 -/

-- 第96条第一款明确地方人大为地方国家权力机关。
example : organOfLocalStatePower = .congress := rfl

/-! ## 第96条第二款：县级以上地方人大常委会 -/


/-- 第96条第二款以地方人大及县级以上为共同要求。县级在范围内；未知层级返回 undetermined。实际组织成立或撤销另查。 -/
@[legal_model] def requiresStandingCommittee (organ : Organ) (level : Option Level) : FactStatus :=
  (FactStatus.ofBool (organ == .congress)).and
    ((level.map (fun l => FactStatus.ofBool (l != .belowCounty))).getD .undetermined)

/-- 2018年宪法第96条第二款原文。声明不依赖抽取层。 -/
@[legal_source] def standingCommitteeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001", "2018-03-11", ⟨96,0⟩, "2"⟩
  quotation := "县级以上的地方各级人民代表大会设立常务委员会。"

/-- 文义：以上含本数；本条只规定设置要求，不证明机关已实际设立。 -/
def standingCommitteeReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := standingCommitteeSource
  methods := [.literal]
  conclusion := "县级以上包含县级；地方人大属于该层级时适用设置常委会的要求。"
  scopeNote := "2018年宪法第96条第二款；地方人民代表大会，不扩及其他机关。"
  externalFacts := ["该具体机关是地方人大及其实际行政层级。"]

/-- 第96条第二款：由模型计算所覆盖的行政层级。 -/
@[legal_model] def standingCommitteeScope : CnLaw.LegalModel (List Level) :=
  ⟨standingCommitteeReading,
    [Level.belowCounty,.county,.aboveCounty].filter fun level =>
      requiresStandingCommittee .congress (some level) == .established⟩

/- 低于县级是本条设置要求的比较范围外层级，不是第96条明列范围。 -/
attribute [legal_auxiliary "县级以下不在第96条县级以上的明列层级范围内"] Level.belowCounty

@[legal_model] def standingCommitteeScopeMapping : CnLaw.LegalModel.EnumerationMapping standingCommitteeScope :=
  { entries := [("县级以上",[.county,.aboveCounty])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def standingCommitteeOrganBinding : CnLaw.LegalModel (List Organ) :=
  ⟨{ source := standingCommitteeSource, methods := [.literal]
     conclusion := "县级以上地方人大设置常委会。"
     scopeNote := "目标机关类别不证明已设立。" }, [.standingCommittee]⟩

@[legal_model] def standingCommitteeOrganMapping : CnLaw.LegalModel.EnumerationMapping standingCommitteeOrganBinding :=
  { entries := [("设立常务委员会",[.standingCommittee])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



/-! ### 模型回归 -/

-- 县级正好处于第96条第二款包含的最低层级；这不是实际已设常委会的事实证明。
example : requiresStandingCommittee .congress (some .county) = .established := by decide
-- 低于县级不在本款明列设置要求内，不推断其他法律的组织安排。
example : requiresStandingCommittee .congress (some .belowCounty) = .negated := by decide
-- 层级缺少认定时，判断保留未定而非否定。
example : requiresStandingCommittee .congress none = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans
