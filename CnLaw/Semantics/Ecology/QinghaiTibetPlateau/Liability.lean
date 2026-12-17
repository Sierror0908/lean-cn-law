import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国青藏高原生态保护法》适用地域、重点禁止与行政法律责任（第2、21、45、46、54、55、57、58、61条）

本模块基于《中华人民共和国青藏高原生态保护法》（全国目录编号 `cn_07_023`，2023年4月26日第十四届全国人民代表大会常务委员会第二次会议通过，2023年9月1日起施行），形式化建模并验证以下五组核心可判定规则：

1. **地域适用范围（第2条第2款、第61条）**：西藏、青海全域适用；新疆、四川、甘肃、云南须以国务院授权部门确定的相关县级行政区域名录（外部事实，配套规范参见国家发展改革委发改农经规〔2024〕971号）为准，未核定时保持 `FactStatus.undetermined`；其余省份为 `negated`。
2. **河道、湖泊水域和岸线违法利用、占用（第21条第2款、第55条）**：5万元至50万元罚款精确整数区间，以及“逾期不拆除或者不恢复原状”的析取强制执行/代履行触发条件。
3. **新建小水电项目禁令与总投资额比例罚款（第45条第2款、第57条）**：并列检验“保障居民用电和巩固边防需要”的析取与合取读法；以精确整数交叉乘法刻画总投资额 1%–5% 罚款区间，并依反隐藏冲突铁律显性证出总投资额为零时无正罚款解的零基数坍缩边界。
4. **旅游与山地户外运动随意倾倒、抛撒生活垃圾（第46条第4款、第58条）**：区分个人一般情节（100–500元）、个人情节严重（500–10000元）与单位（5万–50万元）三档罚则，显性刻画 500 元共享端点及单位罚则不分情节严重档次的结构特征。
5. **七类法定从重处罚情形（第54条）**：完整绑定七项明列违法情形，并以“违反本法规定”与青藏高原地域范围合取触发，保留第32条第2款、第39条第2款、第40条第2款等法定审批例外对违法性的阻却效果。

## 共用计算口径与边界声明
- 所有金额均采用精确自然数“分”（`Nat`），1元 = `100` 分，1万元 = `1_000_000` 分；比例罚款采用精确整数交叉乘法，杜绝浮点近似。
- 第56条江河源头自然保护地违法采矿10万元临界点最低罚款跳升90万元断崖已在 `CnLaw.Findings.NationalAudit.Ecological.qinghaiTibet_art56_min_fine_cliff_witness`（PR #1718）证成，本模块不重复建模。
- 本模块不替代行政机关对“情节严重”“危害后果”“总投资额”或相关县级名录的个案事实认定，亦不自动决定数行为竞合、从轻减轻或治安管理/刑事责任移送（第60条）。
-/

namespace CnLaw.Semantics.Ecology.QinghaiTibetPlateau.Liability

open CnLaw CnLaw.Organization

/-! ## 一、地域适用范围（第2条第2款、第61条） -/

@[legal_source] def srcArt2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 2, "2"⟩
  quotation := "本法所称青藏高原，是指西藏自治区、青海省的全部行政区域和新疆维吾尔自治区、四川省、甘肃省、云南省的相关县级行政区域。"

@[legal_source] def srcArt61 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 61, "1"⟩
  quotation := "本法第二条第二款规定的相关县级行政区域，由国务院授权的部门确定。"

/-- 《青藏高原生态保护法》第2条第2款列举的六省区与范围外省级行政区分类。 -/
@[legal_model, legal_non_action] inductive PlateauProvince where
  | tibet
  | qinghai
  | xinjiang
  | sichuan
  | gansu
  | yunnan
  | other
  deriving DecidableEq, Repr

attribute [legal_auxiliary "本法第二条第二款未列举的其他省级行政区域，仅用于表达地域适用范围外情形"]
  PlateauProvince.other

/-- 判断某活动所在地是否落入本法所称“青藏高原”地域范围。
西藏、青海全域为 `established`；新疆、四川、甘肃、云南取决于国务院授权部门确定的相关县级行政区域核定结果 `designatedCounty`；其余省级行政区为 `negated`。 -/
@[legal_model] def inPlateauScope (province : PlateauProvince) (designatedCounty : FactStatus) : FactStatus :=
  match province with
  | .tibet | .qinghai => .established
  | .xinjiang | .sichuan | .gansu | .yunnan => designatedCounty
  | .other => .negated

@[legal_model] def plateauScopeModel : LegalModel (PlateauProvince → FactStatus → FactStatus) :=
  ⟨{ source := srcArt2p2
     methods := [.literal, .systematic]
     conclusion := "西藏自治区与青海省全域适用本法；新疆、四川、甘肃、云南四省区仅限国务院授权部门确定的相关县级行政区域适用，县级名录未核定时保持未定；其他省级行政区不属本法地域范围。"
     scopeNote := "仅判定第2条第2款地域归属；不判断跨区域活动是否构成第2条第1款所称“涉及青藏高原生态保护相关活动”。"
     supporting := [⟨srcArt61, .relatedProvision, "第61条将四省区相关县级行政区域的确定授权国务院授权部门。"⟩]
     externalFacts := ["活动发生地所属省级行政区域；四省区情形下是否列入国务院授权部门确定的相关县级行政区域名录（如发改农经规〔2024〕971号所列59个县级行政区域）。"] },
   inPlateauScope⟩

@[legal_model] def listedPlateauProvinces : LegalModel (List PlateauProvince) :=
  LegalModel.mk plateauScopeModel.reading [.tibet, .qinghai, .xinjiang, .sichuan, .gansu, .yunnan]

@[legal_model] def listedPlateauProvincesMapping : LegalModel.EnumerationMapping listedPlateauProvinces :=
  { entries :=
      [ ("西藏自治区", [.tibet])
      , ("青海省", [.qinghai])
      , ("新疆维吾尔自治区", [.xinjiang])
      , ("四川省", [.sichuan])
      , ("甘肃省", [.gansu])
      , ("云南省", [.yunnan]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 西藏自治区与青海省全域直接落入本法地域范围，不依赖县级名录核定。 -/
theorem full_province_in_scope (d : FactStatus) :
    inPlateauScope .tibet d = .established ∧ inPlateauScope .qinghai d = .established := by
  exact ⟨rfl, rfl⟩

/-- 新疆、四川、甘肃、云南四省区严格以国务院授权部门确定的县级名录核定状态为准。 -/
theorem partial_province_iff (p : PlateauProvince) (d : FactStatus)
    (h : p = .xinjiang ∨ p = .sichuan ∨ p = .gansu ∨ p = .yunnan) :
    inPlateauScope p d = d := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- 第61条授权核定未完成时，新疆、四川、甘肃、云南四省区保持 `undetermined`，不得推定适用或排除。 -/
theorem partial_province_undetermined_when_unverified (p : PlateauProvince)
    (h : p = .xinjiang ∨ p = .sichuan ∨ p = .gansu ∨ p = .yunnan) :
    inPlateauScope p .undetermined = .undetermined := by
  exact partial_province_iff p .undetermined h

/-- 六省区以外的省级行政区域不落入第2条第2款地域范围。 -/
theorem outside_province_negated (d : FactStatus) :
    inPlateauScope .other d = .negated := rfl

/-! ## 二、河道、湖泊水域和岸线违法利用、占用与逾期代履行（第21条第2款、第55条） -/

@[legal_source] def srcArt21p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 21, "2"⟩
  quotation := "青藏高原河道、湖泊管理范围由有关县级以上地方人民政府依法科学划定并公布。禁止违法利用、占用青藏高原河道、湖泊水域和岸线。"

@[legal_source] def srcArt55 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 55, "1"⟩
  quotation := "违反本法规定，利用、占用青藏高原河道、湖泊水域和岸线的，由县级以上人民政府水行政主管部门责令停止违法行为，限期拆除并恢复原状，处五万元以上五十万元以下罚款；逾期不拆除或者不恢复原状的，强制拆除或者代为恢复原状，所需费用由违法者承担。"

/-- 第55条法定罚款区间：5万元（`5_000_000` 分）以上 50万元（`50_000_000` 分）以下（含本数）。 -/
@[legal_model] def art55FineInRange (fineFen : Nat) : Bool :=
  decide (5_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000)

/-- 第55条后段强制拆除或者代为恢复原状触发条件：
限期届满（`deadlineExpired`）且存在“不拆除”或者“不恢复原状”任一情形。 -/
@[legal_model] def art55EnforcementTriggered
    (deadlineExpired demolishedInTime restoredInTime : FactStatus) : FactStatus :=
  deadlineExpired.and (demolishedInTime.not.or restoredInTime.not)

@[legal_model] def art55FineModel : LegalModel (Nat → Bool) :=
  ⟨{ source := srcArt55
     methods := [.literal, .systematic]
     conclusion := "违法利用、占用青藏高原河道、湖泊水域和岸线的法定罚款区间为闭区间 [50000元, 500000元]（5000000分至50000000分）。"
     scopeNote := "仅校验罚款金额是否落入第55条法定幅度；不判断执法主体管辖、从轻减轻情节或责令停止违法行为的执行程序。"
     supporting := [⟨srcArt21p2, .relatedProvision, "第21条第2款确立河道、湖泊水域和岸线禁止违法利用、占用的实体义务。"⟩]
     assumptions := ["金额以整数分表示，1万元 = 1,000,000分；依我国立法惯例，“以上”“以下”均含本数。"]
     externalFacts := ["行为发生在依法划定公布的青藏高原河道、湖泊管理范围内，且构成违法利用或占用。"] },
   art55FineInRange⟩

@[legal_model] def art55EnforcementModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt55
     methods := [.literal]
     conclusion := "限期届满后，违法者未拆除或者未恢复原状（任一成立）即触发强制拆除或代为恢复原状并由违法者承担费用；两项均按期完成时不触发；事实未核定时保持未定。"
     scopeNote := "仅刻画逾期强制拆除/代履行的触发逻辑，不替代行政强制法下的催告与决定程序。"
     externalFacts := ["限期是否已届满、违法设施是否已按期拆除、水域岸线是否已按期恢复原状。"] },
   art55EnforcementTriggered⟩

/-- 第55条罚款区间精确刻画。 -/
theorem art55_fine_in_range_iff (fineFen : Nat) :
    art55FineInRange fineFen = true ↔ 5_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000 := by
  simp [art55FineInRange]

/-- 第55条强制拆除或代为恢复原状成立当且仅当限期届满且未拆除或未恢复原状至少其一成立。 -/
theorem art55_enforcement_established_iff (exp dem res : FactStatus) :
    art55EnforcementTriggered exp dem res = .established ↔
      exp = .established ∧ (dem = .negated ∨ res = .negated) := by
  cases exp <;> cases dem <;> cases res <;> decide

/-- 按期拆除但逾期未恢复原状时，仍触发第55条代为恢复原状及费用承担。 -/
theorem art55_demolished_without_restore_triggers :
    art55EnforcementTriggered .established .established .negated = .established := by
  decide

/-! ## 三、新建小水电项目禁令、例外范围与总投资额比例罚款（第45条第2款、第57条） -/

@[legal_source] def srcArt45p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 45, "2"⟩
  quotation := "除保障居民用电和巩固边防需要外，禁止在青藏高原新建小水电项目。"

@[legal_source] def srcArt57 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 57, "1"⟩
  quotation := "违反本法规定，建设单位新建小水电项目的，由县级以上地方人民政府责令停止建设，根据违法情节和危害后果，责令恢复原状，处建设项目总投资额百分之一以上百分之五以下罚款。"

/-- 第45条第2款新建小水电项目禁令（析取读法）
在青藏高原范围内新建小水电项目，且既非保障居民用电需要也非巩固边防需要时，落入禁令（`established`）；
任一需要成立或地域、新建任一被否定即排除禁令，其余无法判定的情形保持 `undetermined`。 -/
@[legal_model] def smallHydroProhibited
    (inPlateau isNewSmallHydro residentPowerNeed borderDefenseNeed : FactStatus) : FactStatus :=
  FactStatus.all [inPlateau, isNewSmallHydro, (residentPowerNeed.or borderDefenseNeed).not]

/-- 第57条按建设项目总投资额 1%–5% 罚款的精确整数校验（避免浮点误差）：
`totalInvestmentFen ≤ 100 * fineFen ∧ 100 * fineFen ≤ 5 * totalInvestmentFen`。 -/
@[legal_model] def art57FineInRange (totalInvestmentFen fineFen : Nat) : Bool :=
  decide (totalInvestmentFen ≤ 100 * fineFen ∧ 100 * fineFen ≤ 5 * totalInvestmentFen)

@[legal_model] def smallHydroProhibitionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt45p2
     methods := [.literal, .purposive]
     conclusion := "青藏高原内新建小水电项目受禁令约束，但满足“保障居民用电需要”或“巩固边防需要”任一法定例外即豁免；“和”在除外条款中列举两类独立例外情形。"
     scopeNote := "仅适用于析取读法，与合取读法并列待法学复核。不涵盖既有小水电改扩建、审批手续或其他环评要件。"
     externalFacts := ["项目是否位于青藏高原、是否属于新建小水电项目、是否确属保障居民用电需要或巩固边防需要。"] },
   smallHydroProhibited⟩

@[legal_model] def art57FineModel : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := srcArt57
     methods := [.literal, .systematic]
     conclusion := "违法新建小水电项目的罚款区间为建设项目总投资额的 1% 至 5%（含本数），以精确整数乘法 `inv ≤ 100 * fine ≤ 5 * inv` 表达；条文未设定额保底罚款。"
     scopeNote := "仅检验给定总投资额基数下的罚款区间；不决定县级以上地方人民政府是否责令恢复原状（条文赋予“根据违法情节和危害后果”的裁量权）。"
     supporting := [⟨srcArt45p2, .relatedProvision, "第45条第2款界定违法新建小水电项目的禁止范围，例外条件的组合方式待复核。"⟩]
     assumptions := ["建设项目总投资额与罚款均以整数分计量，不作四舍五入。"]
     externalFacts := ["经核定的建设项目总投资额（分）以及建设单位主体资格。"] },
   art57FineInRange⟩

/-- 仅在析取读法下，第45条第2款禁令成立当且仅当在青藏高原内新建小水电且两项法定例外均被否定。 -/
theorem small_hydro_prohibited_iff (p n r b : FactStatus) :
    smallHydroProhibited p n r b = .established ↔
      p = .established ∧ n = .established ∧ r = .negated ∧ b = .negated := by
  cases p <;> cases n <;> cases r <;> cases b <;> decide

/-- 仅在析取读法下，满足“保障居民用电”或“巩固边防需要”中任一例外时，第45条第2款禁令即被排除。 -/
theorem small_hydro_single_exception_exempts (p n : FactStatus) :
    smallHydroProhibited p n .established .negated = .negated ∧
    smallHydroProhibited p n .negated .established = .negated := by
  cases p <;> cases n <;> decide

/-- 合取读法下，任一需要被否定即排除例外。地域或新建被否定仍优先排除禁令。 -/
@[legal_model] def smallHydroProhibitedConjunctive
    (inPlateau isNewSmallHydro residentPowerNeed borderDefenseNeed : FactStatus) : FactStatus :=
  FactStatus.all [inPlateau, isNewSmallHydro, (residentPowerNeed.and borderDefenseNeed).not]

@[legal_model] def smallHydroConjunctiveModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt45p2
     methods := [.literal]
     conclusion := "将“和”理解为连接两个累积条件，保障居民用电与巩固边防两项需要同时成立才适用例外。"
     scopeNote := "仅判定第45条第2款禁令，与析取读法并列待法学复核，不判断项目审批或环评。"
     externalFacts := smallHydroProhibitionModel.reading.externalFacts },
   smallHydroProhibitedConjunctive⟩

/-- 在地域和新建均成立的共同场景比较两项需要。holds 只表示禁令成立。 -/
@[legal_auxiliary "将已绑定第45条第2款的模型投影为候选解释，供同一事实下的分歧证明使用"] private def hydroCandidate (id : String)
    (model : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus)) :
    Interpretation.Candidate (FactStatus × FactStatus) where
  id := id
  provisionId := "cn_07_023:45:2"
  methods := model.reading.methods
  basis := { kind := .statutoryText, sourceTitle := "中华人民共和国青藏高原生态保护法第45条第2款"
             effectiveDate := some 20230901, scopeNote := model.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun needs => model.expected .established .established needs.1 needs.2 = .established

/-- 合取读法下，两项需要中任一被否定即足以阻却例外，另一项可以未定。 -/
theorem small_hydro_conjunctive_prohibited_iff (p n r b : FactStatus) :
    smallHydroProhibitedConjunctive p n r b = .established ↔
      p = .established ∧ n = .established ∧ (r = .negated ∨ b = .negated) := by
  cases p <;> cases n <;> cases r <;> cases b <;> decide

/-- 同一高原新建项目仅有居民用电需要，析取排除禁令，合取适用禁令。 -/
theorem small_hydro_resident_only_divergence :
    smallHydroProhibited .established .established .established .negated = .negated ∧
    smallHydroProhibitedConjunctive .established .established .established .negated = .established := by
  decide

theorem small_hydro_readings_disagree :
    Interpretation.DisagreeOn (fun needs => needs = (.established, .negated))
      (hydroCandidate "disjunctive" smallHydroProhibitionModel).holds
      (hydroCandidate "conjunctive" smallHydroConjunctiveModel).holds := by
  exact ⟨(.established, .negated), rfl, Or.inr ⟨rfl, by intro h; cases h⟩⟩

example :
    smallHydroProhibited .established .established .established .undetermined = .negated ∧
    smallHydroProhibitedConjunctive .established .established .established .undetermined = .undetermined ∧
    smallHydroProhibited .established .established .negated .undetermined = .undetermined ∧
    smallHydroProhibitedConjunctive .established .established .negated .undetermined = .established := by
  decide

/-- 第57条比例罚款区间精确刻画。 -/
theorem art57_fine_in_range_iff (inv fine : Nat) :
    art57FineInRange inv fine = true ↔ inv ≤ 100 * fine ∧ 100 * fine ≤ 5 * inv := by
  simp [art57FineInRange]

/-- 反隐藏冲突边界（第57条零基数坍缩）：当建设项目总投资额核定为零（如未立项、无核定概算的违规先建情形）时，
由于条文未设定额保底幅度，任何正数罚款均无法落入 1%–5% 法定区间。 -/
theorem art57_zero_investment_no_positive_fine (fine : Nat) (hPos : 0 < fine) :
    art57FineInRange 0 fine = false := by
  simp only [art57FineInRange, decide_eq_false_iff_not]
  omega

/-- 第57条整数分粒度边界：总投资额小于 20 分时，在无舍入整数分模型下不存在正罚款解（合成算术边界，非实务缺陷）。 -/
theorem art57_sub20_fen_no_positive_fine (inv fine : Nat) (hInv : inv < 20) (hPos : 0 < fine) :
    art57FineInRange inv fine = false := by
  simp only [art57FineInRange, decide_eq_false_iff_not]
  omega

/-! ## 四、旅游与山地户外运动随意倾倒、抛撒生活垃圾（第46条第4款、第58条） -/

@[legal_source] def srcArt46p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 46, "4"⟩
  quotation := "组织或者参加青藏高原旅游、山地户外运动等活动，应当自行带走产生的垃圾或者在指定地点投放；禁止随意倾倒、抛撒生活垃圾。"

@[legal_source] def srcArt58 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 58, "1"⟩
  quotation := "违反本法规定，在旅游、山地户外运动中随意倾倒、抛撒生活垃圾的，由环境卫生主管部门或者县级以上地方人民政府指定的部门责令改正，对个人处一百元以上五百元以下罚款，情节严重的，处五百元以上一万元以下罚款；对单位处五万元以上五十万元以下罚款。"

/-- 第58条区分的两类违法行为主体：个人与单位。 -/
@[legal_model, legal_non_action] inductive LitterActor where
  | individual
  | unit
  deriving DecidableEq, Repr

/-- 第58条分主体、分情节罚款区间校验（单位：分）：
- 个人一般情节：`[10_000, 50_000]`（100元–500元）；
- 个人情节严重：`[50_000, 1_000_000]`（500元–10,000元）；
- 单位（条文未按“情节严重”再分档）：`[5_000_000, 50_000_000]`（5万元–50万元）。 -/
@[legal_model] def art58FineInRange (actor : LitterActor) (serious : Bool) (fineFen : Nat) : Bool :=
  match actor, serious with
  | .individual, false => decide (10_000 ≤ fineFen ∧ fineFen ≤ 50_000)
  | .individual, true  => decide (50_000 ≤ fineFen ∧ fineFen ≤ 1_000_000)
  | .unit, _           => decide (5_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000)

@[legal_model] def art58FineModel : LegalModel (LitterActor → Bool → Nat → Bool) :=
  ⟨{ source := srcArt58
     methods := [.literal, .systematic]
     conclusion := "对个人区分一般情节（100–500元）与情节严重（500–10000元）两档，两档在500元处共享闭端点；对单位统一适用5万元–50万元单一幅度，不设“情节严重”升档。"
     scopeNote := "仅校验第58条罚款幅度；“情节严重”的裁量标准由执法机关依据地方规定或裁量基准核定，且本模型不判断责令改正的履行。"
     supporting := [⟨srcArt46p4, .relatedProvision, "第46条第4款设定旅游、山地户外运动中自行带走或在指定地点投放垃圾的义务及随意倾倒、抛撒生活垃圾禁令。"⟩]
     assumptions := ["金额以整数分计量，1元 = 100分；“以上”“以下”均含本数。"]
     externalFacts := ["行为发生在青藏高原旅游或山地户外运动中、违法主体属个人或单位、个人行为是否构成情节严重。"] },
   art58FineInRange⟩

@[legal_model] def listedLitterActors : LegalModel (List LitterActor) :=
  LegalModel.mk art58FineModel.reading [.individual, .unit]

@[legal_model] def listedLitterActorsMapping : LegalModel.EnumerationMapping listedLitterActors :=
  { entries := [("个人", [.individual]), ("单位", [.unit])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第58条个人一般情节罚款区间精确刻画。 -/
theorem art58_individual_ordinary_iff (fineFen : Nat) :
    art58FineInRange .individual false fineFen = true ↔ 10_000 ≤ fineFen ∧ fineFen ≤ 50_000 := by
  simp [art58FineInRange]

/-- 第58条个人情节严重罚款区间精确刻画。 -/
theorem art58_individual_serious_iff (fineFen : Nat) :
    art58FineInRange .individual true fineFen = true ↔ 50_000 ≤ fineFen ∧ fineFen ≤ 1_000_000 := by
  simp [art58FineInRange]

/-- 第58条单位罚款区间不因 `serious` 布尔值变化，恒为 5 万元至 50 万元。 -/
theorem art58_unit_fine_iff (serious : Bool) (fineFen : Nat) :
    art58FineInRange .unit serious fineFen = true ↔ 5_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000 := by
  cases serious <;> simp [art58FineInRange]

/-- 第58条个人两档在 500 元（`50_000` 分）处共享闭端点（有意留白/立法惯例，非缺陷）；
`49_999` 分仅落入一般情节档，`50_001` 分仅落入情节严重档。 -/
theorem art58_individual_500yuan_boundary_overlap :
    art58FineInRange .individual false 50_000 = true ∧
    art58FineInRange .individual true 50_000 = true ∧
    art58FineInRange .individual false 49_999 = true ∧
    art58FineInRange .individual true 49_999 = false ∧
    art58FineInRange .individual false 50_001 = false ∧
    art58FineInRange .individual true 50_001 = true := by
  decide

/-- 第58条单位法定最低罚款（5万元）恒达到个人情节严重最高罚款（1万元）的5倍以上。 -/
theorem art58_unit_min_strictly_above_individual_max (s1 s2 : Bool) (fInd fUnit : Nat)
    (hInd : art58FineInRange .individual s1 fInd = true)
    (hUnit : art58FineInRange .unit s2 fUnit = true) :
    5 * fInd ≤ fUnit := by
  cases s1 <;> cases s2 <;> simp only [art58FineInRange, decide_eq_true_eq] at hInd hUnit <;> omega

/-! ## 五、七类法定从重处罚情形（第54条） -/

@[legal_source] def srcArt54 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_023", "2023-04-26", 54, "1"⟩
  quotation := "违反本法规定，在青藏高原有下列行为之一的，依照有关法律法规的规定从重处罚：（一）在国家公园内从事资源开发利用活动造成生态破坏；（二）在星宿海、扎陵湖、鄂陵湖、若尔盖等泥炭沼泽湿地开采泥炭或者开（围）垦、排干自然湿地；（三）在水土流失严重、生态脆弱的区域开展可能造成水土流失的生产建设活动；（四）采集或者采伐国家重点保护的天然种质资源；（五）擅自引进、释放或者丢弃外来物种；（六）破坏自然景观或者草原植被；（七）猎捕、采集国家或者地方重点保护野生动植物。"

/-- 第54条明列的七项从重处罚违法情形。 -/
@[legal_model, legal_non_action] inductive AggravatedGround where
  | nationalParkEcoDamage
  | peatlandOrNaturalWetlandDestruction
  | erosionProneProductionConstruction
  | protectedGermplasmCollectionOrFelling
  | unauthorizedAlienSpeciesIntroduction
  | landscapeOrGrasslandVegetationDamage
  | protectedWildlifeHuntingOrCollection
  deriving DecidableEq, Repr

/-- 第54条从重处罚触发条件：同时满足在青藏高原地域范围内（`inPlateau`）、
违反本法规定（`violatesLaw`，已取得第32条第2款、第39条第2款、第40条第2款等法定批准时为 `negated`）、
且实施了七项明列行为之一（`groundOccurred`）。 -/
@[legal_model] def art54AggravatedTriggered
    (inPlateau violatesLaw groundOccurred : FactStatus) : FactStatus :=
  FactStatus.all [inPlateau, violatesLaw, groundOccurred]

@[legal_model] def art54AggravatedModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt54
     methods := [.literal, .systematic]
     conclusion := "在青藏高原地域范围内违反本法规定并实施第54条七项明列行为之一的，转致有关法律法规从重处罚；未违反本法规定（如依法取得第32条第2款、第39条第2款、第40条第2款审批）时不触发本条从重处罚。"
     scopeNote := "仅判定第54条从重处罚触发前提与七项明列范围；具体适用哪一部单行法律法规及从重幅度须另行结合对应法律核定。"
     externalFacts := ["行为是否位于青藏高原、是否违反本法规定（含是否具备法定审批例外）、以及具体实施了哪一项明列行为。"] },
   art54AggravatedTriggered⟩

@[legal_model] def listedAggravatedGrounds : LegalModel (List AggravatedGround) :=
  LegalModel.mk art54AggravatedModel.reading
    [ .nationalParkEcoDamage
    , .peatlandOrNaturalWetlandDestruction
    , .erosionProneProductionConstruction
    , .protectedGermplasmCollectionOrFelling
    , .unauthorizedAlienSpeciesIntroduction
    , .landscapeOrGrasslandVegetationDamage
    , .protectedWildlifeHuntingOrCollection ]

@[legal_model] def listedAggravatedGroundsMapping : LegalModel.EnumerationMapping listedAggravatedGrounds :=
  { entries :=
      [ ("在国家公园内从事资源开发利用活动造成生态破坏", [.nationalParkEcoDamage])
      , ("在星宿海、扎陵湖、鄂陵湖、若尔盖等泥炭沼泽湿地开采泥炭或者开（围）垦、排干自然湿地", [.peatlandOrNaturalWetlandDestruction])
      , ("在水土流失严重、生态脆弱的区域开展可能造成水土流失的生产建设活动", [.erosionProneProductionConstruction])
      , ("采集或者采伐国家重点保护的天然种质资源", [.protectedGermplasmCollectionOrFelling])
      , ("擅自引进、释放或者丢弃外来物种", [.unauthorizedAlienSpeciesIntroduction])
      , ("破坏自然景观或者草原植被", [.landscapeOrGrasslandVegetationDamage])
      , ("猎捕、采集国家或者地方重点保护野生动植物", [.protectedWildlifeHuntingOrCollection]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第54条从重处罚成立当且仅当地域、违法性与明列行为三项前提均已核定成立。 -/
theorem art54_aggravated_iff (p v g : FactStatus) :
    art54AggravatedTriggered p v g = .established ↔
      p = .established ∧ v = .established ∧ g = .established := by
  cases p <;> cases v <;> cases g <;> decide

/-- 若行为因具备法定审批例外而不违反本法规定（`violatesLaw = .negated`），则不触发第54条从重处罚。 -/
theorem art54_lawful_exception_negates (p g : FactStatus) :
    art54AggravatedTriggered p .negated g = .negated := by
  cases p <;> cases g <;> decide

/-! ## 六、临界端点与未定状态回归例（匿名 example） -/

-- 第2条第2款：四川某县未核定名录时保持 undetermined，不能推定适用或排除。
example : inPlateauScope .sichuan .undetermined = .undetermined := by decide

-- 第55条：5万元与50万元闭端点在内，±1分在外。
example :
    art55FineInRange 4_999_999 = false ∧
    art55FineInRange 5_000_000 = true ∧
    art55FineInRange 50_000_000 = true ∧
    art55FineInRange 50_000_001 = false := by decide

-- 第55条：限期未届满时，即使尚未拆除也不触发强制拆除。
example : art55EnforcementTriggered .negated .negated .negated = .negated := by decide

-- 第45条第2款析取读法下，居民用电需要未核定且边防需要被否定时，禁令保持 undetermined。
example : smallHydroProhibited .established .established .undetermined .negated = .undetermined := by decide

-- 第57条：总投资额 100 万元（100,000,000 分）时，1 万元与 5 万元端点在内，±1 分在外。
example :
    art57FineInRange 100_000_000 999_999 = false ∧
    art57FineInRange 100_000_000 1_000_000 = true ∧
    art57FineInRange 100_000_000 5_000_000 = true ∧
    art57FineInRange 100_000_000 5_000_001 = false := by decide

-- 第58条：个人一般/严重与单位全部端点 ±1 分校验。
example :
    art58FineInRange .individual false 9_999 = false ∧
    art58FineInRange .individual false 10_000 = true ∧
    art58FineInRange .individual true 1_000_000 = true ∧
    art58FineInRange .individual true 1_000_001 = false ∧
    art58FineInRange .unit false 4_999_999 = false ∧
    art58FineInRange .unit false 5_000_000 = true ∧
    art58FineInRange .unit true 50_000_000 = true ∧
    art58FineInRange .unit true 50_000_001 = false := by decide

-- 第2条、第58条：明列词项解码核验（明列词组可解码，未列词组返回 none）。
example :
    listedPlateauProvincesMapping.decode "西藏自治区" = some [.tibet] ∧
    listedPlateauProvincesMapping.decode "北京市" = none ∧
    listedLitterActorsMapping.decode "个人" = some [.individual] ∧
    listedLitterActorsMapping.decode "未列主体" = none := by
  decide

end CnLaw.Semantics.Ecology.QinghaiTibetPlateau.Liability
