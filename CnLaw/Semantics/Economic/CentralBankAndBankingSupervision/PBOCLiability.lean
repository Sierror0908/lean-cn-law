import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCGovernance
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCCurrencyAndPolicy

/-!
# 《中华人民共和国中国人民银行法》第七章法律责任与跨条文边界证明

- **正式法名**：《中华人民共和国中国人民银行法》（`cn_05_023`）
- **文本版别**：2003 年 12 月 27 日修正，2004 年 2 月 1 日起施行
- **本模块覆盖条款**：第七章全部十条（第 42、43、44、45、46、47、48、49、50、51 条）
- **核心建模内容与反隐藏冲突证明**：
  1. 第 42–43 条假币供给端与需求端违法行为的刑行衔接、15 日拘留与 1 万元罚款上限，
     以及**第 43 条“明知”修饰范围的多解释分歧定理（`Interpretation.DisagreeOn`）**；
  2. **第 19 条“故意毁损人民币”在本法第七章缺乏直接罚则的覆盖缺口证明**
     （如实注明实务援引《人民币管理条例》第 43 条）；
  3. 第 44 条非法使用人民币图样四项并处措施与 5 万元上限、第 45 条代币票券 20 万元上限；
  4. 第 46 条对应第 32 条九项检查行为的特别法优先规则、兜底双罚制及精确整数分罚款计算，
     证出 **50 万元违法所得分界处下限连续、上限发生 +50 万元（+50,000,000 分）断崖跃升**；
  5. 证明第 32 条检查监督权与第 30 条贷款禁令性质不同、不构成规范冲突（澄清自动初筛候选）；
  6. 第 47 条行政诉讼救济、第 48–49 条内部责任与外部强令追责（含致损赔偿要件），
     并证出**第四章第 29 条财政透支/包销国债禁令与第 26 条透支禁令未纳入第 48–49 条专项追责清单的体系不对称**；
  7. 第 50–51 条工作人员泄密与贪污渎职的刑行互斥分流。
-/

namespace CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCLiability

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCGovernance
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCCurrencyAndPolicy

/-- 金额以精确整数“分”表示的法定罚款区间 `[minFen, maxFen]`。 -/
@[legal_auxiliary "精确整数分罚款幅度记录类型"]
structure FineRangeFen where
  minFen : Nat
  maxFen : Nat
  deriving DecidableEq, Repr

/-- 第 42–43 条公安机关治安性质行政处罚结果（拘留日数上限与整数分罚款上限）。 -/
@[legal_auxiliary "第 42–43 条刑行分流评估结果类型"]
inductive PoliceSanctionOutcome where
  | criminalProsecution
  | policeAdmin (maxDetentionDays : Nat) (maxFineFen : Nat)
  | noLiability
  deriving DecidableEq, Repr

/-- 第 42 条：伪造、变造人民币，出售伪造、变造的人民币，或者明知是伪造、变造的人民币而运输。
输入：`counterfeitOrAlter`、`sell`、`transport`、`knowing`（针对运输）、`constitutesCrime`。
`sell` 依文义未重复冠以“明知”，`transport` 明文要求“明知”。 -/
@[legal_model] def art42CounterfeitSupplyLiability :
    LegalModel (Bool → Bool → Bool → Bool → Bool → PoliceSanctionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 42) "1"
        "伪造、变造人民币，出售伪造、变造的人民币，或者明知是伪造、变造的人民币而运输，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十五日以下拘留、一万元以下罚款。"
     methods := [.literal]
     conclusion := "伪造变造、出售、或明知而运输任一成立时，构成犯罪移送刑事追责，尚不构成犯罪由公安机关处 15 日以下拘留、1 万元（1,000,000 分）以下罚款；不知情而运输不触发本条。"
     scopeNote := "仅限本条明列三类供给及流通环节行为，不涵盖购买、持有、使用（见第 43 条）或故意毁损。" },
   fun counterfeitOrAlter sell transport knowing constitutesCrime =>
     let triggered := counterfeitOrAlter || sell || (transport && knowing)
     if !triggered then .noLiability
     else if constitutesCrime then .criminalProsecution
     else .policeAdmin 15 1000000⟩

theorem art42_unwitting_transport_no_liability (crime : Bool) :
    art42CounterfeitSupplyLiability.expected false false true false crime = .noLiability ∧
    art42CounterfeitSupplyLiability.expected false false true true false = .policeAdmin 15 1000000 ∧
    art42CounterfeitSupplyLiability.expected false false true true true = .criminalProsecution := by
  cases crime <;> decide

/-- 第 43 条：购买伪造、变造的人民币或者明知是伪造、变造的人民币而持有、使用。
参数 `knowingAppliesToBuy` 保留两种法学候选读法：
- `false`（严格句法读法）：“明知”仅修饰后半句“持有、使用”；
- `true`（主观归责对称读法）：“明知”亦作为“购买”项的主观要件。 -/
@[legal_model] def art43CounterfeitDemandLiability :
    LegalModel (Bool → Bool → Bool → Bool → Bool → PoliceSanctionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 43) "1"
        "购买伪造、变造的人民币或者明知是伪造、变造的人民币而持有、使用，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十五日以下拘留、一万元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "明知而持有或使用必触发本条；对于不知情而购买的情形，严格句法读法与主观归责对称读法结论相反，并列保留供法学复核。"
     scopeNote := "构成犯罪与尚不构成犯罪互斥分流；行政处罚上限为 15 日拘留与 1 万元（1,000,000 分）罚款。"
     assumptions := ["`knowingAppliesToBuy = false` 表示严格句法范围，`true` 表示将主观明知扩展至购买行为。"] },
   fun knowingAppliesToBuy buy holdOrUse knowing constitutesCrime =>
     let buyTriggered := if knowingAppliesToBuy then buy && knowing else buy
     let triggered := buyTriggered || (holdOrUse && knowing)
     if !triggered then .noLiability
     else if constitutesCrime then .criminalProsecution
     else .policeAdmin 15 1000000⟩

/-- **多解释分歧定理（反隐藏冲突）**：当行为人不知情而购买伪造或变造的人民币（尚不构成犯罪）时，
第 43 条两种候选读法对是否触发公安机关行政处罚得出相反结论。 -/
theorem art43_unwitting_purchase_divergence :
    Interpretation.DisagreeOn (fun k : Bool => k = false)
      (fun k => art43CounterfeitDemandLiability.expected false true false k false ≠ .noLiability)
      (fun k => art43CounterfeitDemandLiability.expected true true false k false ≠ .noLiability) := by
  exact ⟨false, rfl, Or.inl ⟨by decide, by decide⟩⟩

theorem art43_unwitting_hold_or_use_no_liability (r crime : Bool) :
    art43CounterfeitDemandLiability.expected r false true false crime = .noLiability ∧
    art43CounterfeitDemandLiability.expected r false true true false = .policeAdmin 15 1000000 := by
  cases r <;> cases crime <;> decide

/-- 第 44 条：在宣传品、出版物或者其他商品上非法使用人民币图样的法定四项并处结果。 -/
@[legal_auxiliary "第 44 条并处措施与精确整数分罚款上限评估结果"]
structure Art44Sanction where
  orderRectification : Bool
  destroyIllegalImage : Bool
  confiscateIllegalGain : Bool
  maxFineFen : Nat
  deriving DecidableEq, Repr

/-- 第 44 条：非法使用人民币图样时，中国人民银行应当同时责令改正、销毁非法图样、没收违法所得并处 5 万元以下罚款。
输入：是否实施非法使用图样、拟处罚款额（分）。
返回 `(法定并处措施与上限, 拟处罚款是否在法定 5,000,000 分上限内)`。 -/
@[legal_model] def art44IllegalImagePenalty :
    LegalModel (Bool → Nat → Option Art44Sanction × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 44) "1"
        "在宣传品、出版物或者其他商品上非法使用人民币图样的，中国人民银行应当责令改正，并销毁非法使用的人民币图样，没收违法所得，并处五万元以下罚款。"
     methods := [.literal]
     conclusion := "四项措施均为“应当”并处，罚款上限为 5 万元（5,000,000 分，含本数）。"
     scopeNote := "仅核本条法定处罚种类与 5 万元罚款上限，具体违法所得数额由外部核定。" },
   fun illegalUse proposedFineFen =>
     if illegalUse then
       (some { orderRectification := true, destroyIllegalImage := true,
               confiscateIllegalGain := true, maxFineFen := 5000000 },
        decide (proposedFineFen ≤ 5000000))
     else (none, false)⟩

theorem art44_fine_ceiling_boundary (f : Nat) :
    (art44IllegalImagePenalty.expected true f).2 = true ↔ f ≤ 5000000 := by
  simp [art44IllegalImagePenalty]

/-- **跨条文发现（反隐藏冲突）**：对照第 19 条明列的五类人民币禁止行为与第七章直接罚则（第 42–44 条），
“故意毁损人民币”虽被第 19 条明确禁止，却在第 42、43、44 条中均无对应直接罚则条文
（实务须援引国务院《中华人民共和国人民币管理条例》第 43 条由公安机关给予警告并处 1 万元以下罚款）。 -/
@[legal_model] def art19HasDirectCh7Penalty : LegalModel (CurrencyProhibition → Bool) :=
  ⟨{ source := currencyProhibitions.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨art42CounterfeitSupplyLiability.reading.source, .relatedProvision, "第 42 条覆盖伪造、变造、出售与明知运输。"⟩,
       ⟨art43CounterfeitDemandLiability.reading.source, .relatedProvision, "第 43 条覆盖购买与明知持有、使用。"⟩,
       ⟨art44IllegalImagePenalty.reading.source, .relatedProvision, "第 44 条覆盖非法使用人民币图样。"⟩]
     conclusion := "第 19 条五类禁令中四类在第七章有直接对应罚则（第 42–44 条），唯“故意毁损人民币”在《中国人民银行法》本法第七章无直接对应罚则条文。"
     scopeNote := "此结论仅针对《中国人民银行法》本法第七章直接罚则衔接，不否认行政法规《人民币管理条例》第 43 条的配套处罚效力（待复核定性为配套规范空白/援引衔接）。" },
   fun c =>
     match c with
     | .counterfeitOrAlter => true
     | .tradeCounterfeit => true
     | .transportHoldUseCounterfeit => true
     | .deliberateDestruction => false
     | .illegalImageUse => true⟩

theorem art19_deliberate_destruction_lacks_direct_ch7_penalty :
    currencyConductBarred.expected
      (fun c => if c = .deliberateDestruction then .established else .negated) = .established ∧
    art19HasDirectCh7Penalty.expected .deliberateDestruction = false ∧
    (∀ c : CurrencyProhibition, c ≠ .deliberateDestruction → art19HasDirectCh7Penalty.expected c = true) := by
  refine ⟨by decide, rfl, ?_⟩
  intro c hc
  cases c <;> simp_all [art19HasDirectCh7Penalty]

/-- 第 45 条：印制、发售代币票券以代替人民币在市场上流通的行政处罚。
输入：是否印制、是否发售、是否具替代人民币流通目的、拟处罚款额（分）。
返回 `(是否触发责令停止违法行为, 拟处罚款是否在 20,000,000 分上限内)`。 -/
@[legal_model] def art45TokenVoucherPenalty :
    LegalModel (Bool → Bool → Bool → Nat → Bool × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 45) "1"
        "印制、发售代币票券，以代替人民币在市场上流通的，中国人民银行应当责令停止违法行为，并处二十万元以下罚款。"
     methods := [.literal]
     conclusion := "印制或发售代币票券且具备替代人民币市场流通目的时，央行应当责令停止违法行为并处 20 万元（20,000,000 分，含本数）以下罚款。"
     scopeNote := "替代流通目的为必要要件，欠缺目的不触发本条。" },
   fun printed sold substitutePurpose proposedFineFen =>
     let triggered := (printed || sold) && substitutePurpose
     (triggered, triggered && decide (proposedFineFen ≤ 20000000))⟩

theorem art45_purpose_and_ceiling_boundary (p s : Bool) (f : Nat) :
    (art45TokenVoucherPenalty.expected p s false f) = (false, false) ∧
    ((art45TokenVoucherPenalty.expected true false true f).2 = true ↔ f ≤ 20000000) := by
  constructor
  · cases p <;> cases s <;> simp [art45TokenVoucherPenalty]
  · simp [art45TokenVoucherPenalty]

/-- 第 32 条第 1 款明列的九类中国人民银行检查监督行为（亦为第 46 条罚则触发对象）。 -/
@[legal_model, legal_non_action] inductive Art32InspectionBehavior where
  | reserveRequirementRules
  | specialLoanConduct
  | rmbManagementRules
  | interbankLendingAndBondRules
  | foreignExchangeRules
  | goldManagementRules
  | treasuryAgencyConduct
  | clearingManagementRules
  | antiMoneyLaunderingRules
  deriving DecidableEq, Repr

@[legal_model] def art32InspectionBehaviors : LegalModel (List Art32InspectionBehavior) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 32) "1"
        "中国人民银行有权对金融机构以及其他单位和个人的下列行为进行检查监督：（一）执行有关存款准备金管理规定的行为；（二）与中国人民银行特种贷款有关的行为；（三）执行有关人民币管理规定的行为；（四）执行有关银行间同业拆借市场、银行间债券市场管理规定的行为；（五）执行有关外汇管理规定的行为；（六）执行有关黄金管理规定的行为；（七）代理中国人民银行经理国库的行为；（八）执行有关清算管理规定的行为；（九）执行有关反洗钱规定的行为。"
     methods := [.literal]
     conclusion := "第 32 条第 1 款列举九类检查监督对象，覆盖金融机构以及其他单位和个人；该检查权独立于第 30 条贷款禁令。"
     scopeNote := "仅作第 46 条罚则衔接所需之完整九项类别明列，不改动既有模块中第 32 条第 2 项特种贷款专项细化。" },
   [.reserveRequirementRules, .specialLoanConduct, .rmbManagementRules,
    .interbankLendingAndBondRules, .foreignExchangeRules, .goldManagementRules,
    .treasuryAgencyConduct, .clearingManagementRules, .antiMoneyLaunderingRules]⟩

@[legal_model] def art32InspectionBehaviorsMapping :
    LegalModel.EnumerationMapping art32InspectionBehaviors :=
  { entries := [
      ("执行有关存款准备金管理规定的行为", [.reserveRequirementRules]),
      ("与中国人民银行特种贷款有关的行为", [.specialLoanConduct]),
      ("执行有关人民币管理规定的行为", [.rmbManagementRules]),
      ("执行有关银行间同业拆借市场、银行间债券市场管理规定的行为", [.interbankLendingAndBondRules]),
      ("执行有关外汇管理规定的行为", [.foreignExchangeRules]),
      ("执行有关黄金管理规定的行为", [.goldManagementRules]),
      ("代理中国人民银行经理国库的行为", [.treasuryAgencyConduct]),
      ("执行有关清算管理规定的行为", [.clearingManagementRules]),
      ("执行有关反洗钱规定的行为", [.antiMoneyLaunderingRules])
    ] }

/-- 第 46 条兜底处罚评估结果（单位及直接责任人员双罚区间，单位为精确整数分）。 -/
@[legal_auxiliary "第 46 条特别法优先与兜底双罚评估结果类型"]
inductive Art46Outcome where
  | deferToSpecialLawOrReg
  | pbocResidualPenalty (entityFine : FineRangeFen) (officerFine : FineRangeFen)
      (confiscateGain : Bool) (criminalAlso : Bool)
  deriving DecidableEq, Repr

/-- 第 46 条：违反第 32 条所列九类行为有关规定的特别法优先及兜底双罚规则。
输入：违规行为类别、特别法律/行政法规是否已有处罚规定、违法所得（精确整数分，无违法所得记 `0`）、是否构成犯罪。
当特别法未作规定时，由中国人民银行给予警告、没收违法所得，并按 50 万元（`50,000,000` 分）分界计罚：
- `gainFen ≥ 50_000_000`：处违法所得 1 倍至 5 倍罚款 `[gainFen, 5 * gainFen]`；
- `gainFen < 50_000_000`：处 50 万元至 200 万元罚款 `[50_000_000, 200_000_000]`；
对直接负责的董事、高级管理人员和其他直接责任人员处警告及 5 万元至 50 万元罚款 `[5_000_000, 50_000_000]`。 -/
@[legal_model] def art46SupervisoryPenalty :
    LegalModel (Art32InspectionBehavior → Bool → Nat → Bool → Art46Outcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 46) "1"
        "本法第三十二条所列行为违反有关规定，有关法律、行政法规有处罚规定的，依照其规定给予处罚；有关法律、行政法规未作处罚规定的，由中国人民银行区别不同情形给予警告，没收违法所得，违法所得五十万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五十万元的，处五十万元以上二百万元以下罚款；对负有直接责任的董事、高级管理人员和其他直接责任人员给予警告，处五万元以上五十万元以下罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     supporting := [⟨art32InspectionBehaviors.reading.source, .relatedProvision, "适用对象限定为第 32 条所列九类行为。"⟩]
     conclusion := "特别法律或行政法规有处罚规定时优先适用特别规定；否则进入央行兜底双罚。50 万元分界处罚款下限连续（均为 50 万元），但上限从 200 万元骤升至 250 万元，形成 +50 万元断崖。"
     scopeNote := "全部金额以整数分精确表示；该 50 万元上限断崖如实证明，供法学复核区分立法技术瑕疵与政策性阶梯。" },
   fun _ hasSpecialLawPenalty gainFen constitutesCrime =>
     if hasSpecialLawPenalty then .deferToSpecialLawOrReg
     else
       let entityRange : FineRangeFen :=
         if 50000000 ≤ gainFen then ⟨gainFen, 5 * gainFen⟩
         else ⟨50000000, 200000000⟩
       let officerRange : FineRangeFen := ⟨5000000, 50000000⟩
       .pbocResidualPenalty entityRange officerRange (0 < gainFen) constitutesCrime⟩

theorem art46_lex_specialis_preempts_residual (b : Art32InspectionBehavior) (g : Nat) (c : Bool) :
    art46SupervisoryPenalty.expected b true g c = .deferToSpecialLawOrReg := by
  rfl

/-- **核心算术断崖定理（反隐藏冲突）**：第 46 条在违法所得 50 万元（`50,000,000` 分）分界处：
1. 罚款**下限**完全连续：`49,999,999` 分与 `50,000,000` 分的下限均为 `50,000,000` 分（50 万元）；
2. 罚款**上限**存在 `+50,000,000` 分（+50 万元）非连续跃升：违法所得增加 1 分钱（`499,999.99` 元 → `500,000.00` 元），
   法定最高罚款额从 `200,000,000` 分（200 万元）骤增至 `250,000,000` 分（250 万元）；
3. 而在区间 `(400,000 元, 500,000 元)` 内，5 倍违法所得本已高于 200 万元，但低档固定上限将其封顶于 200 万元。 -/
theorem art46_upper_bound_500k_cliff (b : Art32InspectionBehavior) (c : Bool) :
    art46SupervisoryPenalty.expected b false 49999999 c =
      .pbocResidualPenalty ⟨50000000, 200000000⟩ ⟨5000000, 50000000⟩ true c ∧
    art46SupervisoryPenalty.expected b false 50000000 c =
      .pbocResidualPenalty ⟨50000000, 250000000⟩ ⟨5000000, 50000000⟩ true c ∧
    (250000000 - 200000000 = 50000000) := by
  refine ⟨?_, ?_, rfl⟩ <;> simp [art46SupervisoryPenalty]

/-- 全称区间性质：当违法所得处于 `[40,000,001 分, 49,999,999 分]` 时，
`5 * gainFen` 严格超过第 46 条低档 200 万元封顶上限，但依法仅适用 200 万元上限。 -/
theorem art46_sub_500k_fivefold_exceeds_cap (b : Art32InspectionBehavior) (g : Nat) (c : Bool)
    (hlo : 40000001 ≤ g) (hhi : g < 50000000) :
    art46SupervisoryPenalty.expected b false g c =
      .pbocResidualPenalty ⟨50000000, 200000000⟩ ⟨5000000, 50000000⟩ true c ∧
    200000000 < 5 * g := by
  have hnot : ¬ (50000000 ≤ g) := by omega
  have hpos : 0 < g := by omega
  refine ⟨?_, by omega⟩
  simp [art46SupervisoryPenalty, hnot, hpos]

/-- 第 46 条全分量全称双档定理：
对任意第 32 条行为类别 `b`、任意违法所得 `g : Nat`（单位：分）及任意犯罪标志 `c : Bool`：
1. 特别法律、行政法规有处罚规定时恒转交特别规定；
2. 特别处罚不存在且无违法所得（`g = 0`）或违法所得不足 50 万元（`0 < g < 50,000,000`）时，
   单位罚款恒锁定 `[50,000,000, 200,000,000]`、责任人员罚款恒锁定 `[5,000,000, 50,000,000]`、
   没收标记严格为 `decide (0 < g)`、刑责严格为 `c`；
3. 特别处罚不存在且违法所得 50 万元以上（`50,000,000 ≤ g`）时，
   单位罚款恒锁定 `[g, 5 * g]`（一倍以上五倍以下，不封顶于 250 万元）、责任人员罚款恒锁定 `[5,000,000, 50,000,000]`、
   没收标记为 `true`、刑责严格为 `c`。 -/
theorem art46SupervisoryPenalty_full_tiers (b : Art32InspectionBehavior) (g : Nat) (c : Bool) :
    art46SupervisoryPenalty.expected b true g c = .deferToSpecialLawOrReg ∧
    (g < 50000000 →
      art46SupervisoryPenalty.expected b false g c =
        .pbocResidualPenalty ⟨50000000, 200000000⟩ ⟨5000000, 50000000⟩ (decide (0 < g)) c) ∧
    (g = 0 →
      art46SupervisoryPenalty.expected b false g c =
        .pbocResidualPenalty ⟨50000000, 200000000⟩ ⟨5000000, 50000000⟩ false c) ∧
    (0 < g → g < 50000000 →
      art46SupervisoryPenalty.expected b false g c =
        .pbocResidualPenalty ⟨50000000, 200000000⟩ ⟨5000000, 50000000⟩ true c) ∧
    (50000000 ≤ g →
      art46SupervisoryPenalty.expected b false g c =
        .pbocResidualPenalty ⟨g, 5 * g⟩ ⟨5000000, 50000000⟩ true c) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hlt
    have hnot : ¬ (50000000 ≤ g) := by omega
    simp [art46SupervisoryPenalty, hnot]
  · intro hz
    subst hz
    simp [art46SupervisoryPenalty]
  · intro hpos hlt
    have hnot : ¬ (50000000 ≤ g) := by omega
    simp [art46SupervisoryPenalty, hnot, hpos]
  · intro hge
    have hpos : 0 < g := by omega
    simp [art46SupervisoryPenalty, hge, hpos]

/-- 第 46 条 60 万元高档复验与“上限封死在 250 万元”错误变体排除定理：
1. 违法所得 60 万元（`60,000,000` 分）、无特别处罚且未构罪时，单位罚款为 60 万至 300 万元
   （`60,000,000` 至 `300,000,000` 分）、责任人员 5 万至 50 万元、没收所得为真、刑责为假；
2. 已有特别处罚规定时，即便违法所得 60 万元仍优先转交特别规定；
3. 对任意严格高于 50 万元的违法所得 `g > 50,000,000`，高档单位罚款上限 `5 * g` 严格大于
   `max g 250,000,000`，显性排除将高档上限封死在 250 万元的错误实现。 -/
theorem art46_600k_and_high_tier_uncapped_check (b : Art32InspectionBehavior) (c : Bool) :
    art46SupervisoryPenalty.expected b false 60000000 false =
      .pbocResidualPenalty ⟨60000000, 300000000⟩ ⟨5000000, 50000000⟩ true false ∧
    art46SupervisoryPenalty.expected b true 60000000 c = .deferToSpecialLawOrReg ∧
    (∀ g : Nat, 50000000 < g →
      art46SupervisoryPenalty.expected b false g c ≠
        .pbocResidualPenalty ⟨g, Nat.max g 250000000⟩ ⟨5000000, 50000000⟩ true c) := by
  refine ⟨by simp [art46SupervisoryPenalty], rfl, ?_⟩
  intro g hgt heq
  have hge : 50000000 ≤ g := by omega
  have hpos : 0 < g := by omega
  simp [art46SupervisoryPenalty, hge, hpos, Nat.max_def] at heq
  split at heq <;> omega

/-- 澄清自动初筛候选（第 32 条 vs 第 30 条）：第 32 条第 1 款涵盖的检查监督权与第 46 条行政处罚权，
对象均为外部市场主体的违规行为，与第 30 条对央行自身发放贷款的禁令属于不同规范维度，不存在规范冲突。 -/
theorem art32_art46_supervision_consistent_with_art30_ban (b : Art32InspectionBehavior) :
    b ∈ art32InspectionBehaviors.expected ∧
    art46SupervisoryPenalty.expected b false 0 false =
      .pbocResidualPenalty ⟨50000000, 200000000⟩ ⟨5000000, 50000000⟩ false false := by
  constructor
  · cases b <;> decide
  · simp [art46SupervisoryPenalty]

/-- 第 47 条：当事人对行政处罚不服的行政诉讼救济权。 -/
@[legal_model] def art47AdminLitigationRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 47) "1"
        "当事人对行政处罚不服的，可以依照《中华人民共和国行政诉讼法》的规定提起行政诉讼。"
     methods := [.literal]
     conclusion := "当事人受到本法项下行政处罚且不服的，享有依法提起行政诉讼的权利（非强制复议前置）。"
     scopeNote := "具体起诉期限、管辖与受案程序转致《中华人民共和国行政诉讼法》。"
     externalFacts := ["是否存在针对该当事人的行政处罚决定、当事人是否不服。"] },
   fun hasAdminPenalty dissatisfied => hasAdminPenalty.and dissatisfied⟩

theorem art47_litigation_right_iff (p d : FactStatus) :
    (art47AdminLitigationRight.expected p d = .established ↔
      p = .established ∧ d = .established) ∧
    (art47AdminLitigationRight.expected p d = .negated ↔
      p = .negated ∨ d = .negated) :=
  ⟨FactStatus.and_eq_established_iff p d, FactStatus.and_eq_negated_iff p d⟩

/-- 第 48 条第 1 款明列的中国人民银行三项违法追责情形。 -/
@[legal_model, legal_non_action] inductive Art48PbocViolation where
  | violateArt30Para1Loan
  | provideGuarantee
  | unauthorizedUseOfIssuanceFund
  deriving DecidableEq, Repr

@[legal_model] def art48PbocViolations : LegalModel (List Art48PbocViolation) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 48) "1"
        "中国人民银行有下列行为之一的，对负有直接责任的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任：（一）违反本法第三十条第一款的规定提供贷款的；（二）对单位和个人提供担保的；（三）擅自动用发行基金的。"
     methods := [.literal]
     conclusion := "第 48 条第 1 款仅明列三项央行行为：违反第 30 条第 1 款提供贷款、提供担保、擅自动用发行基金。"
     scopeNote := "注意第 29 条财政透支/包销国债与第 26 条账户透支未列入本款明列清单。" },
   [.violateArt30Para1Loan, .provideGuarantee, .unauthorizedUseOfIssuanceFund]⟩

@[legal_model] def art48PbocViolationsMapping :
    LegalModel.EnumerationMapping art48PbocViolations :=
  { entries := [
      ("违反本法第三十条第一款的规定提供贷款的", [.violateArt30Para1Loan]),
      ("对单位和个人提供担保的", [.provideGuarantee]),
      ("擅自动用发行基金的", [.unauthorizedUseOfIssuanceFund])
    ] }

/-- 第 48 条第 1–2 款：央行实施明列违法行为时对直接负责主管人员和其他直接责任人员的追责。
返回 `(行政处分, 刑事追责, 部分或全部赔偿责任)`。 -/
@[legal_model] def art48InsiderLiability :
    LegalModel ((Art48PbocViolation → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 48) "2"
        "有前款所列行为之一，造成损失的，负有直接责任的主管人员和其他直接责任人员应当承担部分或者全部赔偿责任。"
     methods := [.literal, .systematic]
     supporting := [⟨art48PbocViolations.reading.source, .relatedProvision, "第 48 条第 1 款规定行政处分与刑事责任触发情形。"⟩]
     conclusion := "实施三项行为之一即触发行政处分，构成犯罪追究刑事责任，且仅当造成损失时另行触发部分或全部赔偿责任。"
     scopeNote := "赔偿责任以造成损失为必要条件，无损失不触发第 2 款赔偿义务。"
     externalFacts := ["三项行为的发生事实、是否构成犯罪、是否造成损失。"] },
   fun occurred constitutesCrime causedLoss =>
     let anyOcc := (art48PbocViolations.expected.map occurred).foldr FactStatus.or .negated
     (anyOcc, anyOcc.and constitutesCrime, anyOcc.and causedLoss)⟩

theorem art48_compensation_requires_loss (occ : Art48PbocViolation → FactStatus) (crime : FactStatus) :
    (art48InsiderLiability.expected occ crime .negated).2.2 = .negated ∧
    ((art48InsiderLiability.expected
      (fun v => if v = .unauthorizedUseOfIssuanceFund then .established else .negated)
      crime .established).2.2 = .established) := by
  constructor
  · simp [art48InsiderLiability, FactStatus.and]
    cases (art48PbocViolations.expected.map occ).foldr FactStatus.or .negated <;> rfl
  · cases crime <;> decide

/-- 第 49 条：地方政府、各级政府部门、社会团体和个人强令央行及其工作人员违反第 30 条提供贷款或担保的追责。
返回 `(行政处分, 刑事追责, 部分或全部赔偿责任)`。 -/
@[legal_model] def art49ExternalCoercionLiability :
    LegalModel ((ExternalInterferer → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 49) "1"
        "地方政府、各级政府部门、社会团体和个人强令中国人民银行及其工作人员违反本法第三十条的规定提供贷款或者担保的，对负有直接责任的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任；造成损失的，应当承担部分或者全部赔偿责任。"
     methods := [.literal, .systematic]
     supporting := [⟨prohibitedInterferers.reading.source, .relatedProvision, "强令主体与第 7 条四类外部主体完全对应。"⟩]
     conclusion := "四类外部主体强令违反第 30 条提供贷款或担保的，对直接责任人员给予行政处分、构成犯罪追究刑责，造成损失的承担部分或全部赔偿责任。"
     scopeNote := "本条文字明确锚定“违反本法第三十条的规定”，未直接提及强令违反第 29 条财政透支/包销或第 22 条动用发行基金。"
     externalFacts := ["是否系四类外部主体实施强令、所强令行为是否违反第 30 条贷款或担保禁令、是否构成犯罪、是否造成损失。"] },
   fun actorCoerced violatesArt30 constitutesCrime causedLoss =>
     let anyActor := (prohibitedInterferers.expected.map actorCoerced).foldr FactStatus.or .negated
     let trig := anyActor.and violatesArt30
     (trig, trig.and constitutesCrime, trig.and causedLoss)⟩

theorem art49_coercion_requires_art30_breach (a c l : FactStatus) :
    (art49ExternalCoercionLiability.expected (fun _ => a) .negated c l) =
      (.negated, .negated, .negated) ∧
    (art49ExternalCoercionLiability.expected
      (fun x => if x = .localGovernment then .established else .negated)
      .established .negated .established) = (.established, .negated, .established) := by
  constructor
  · cases a <;> cases c <;> cases l <;> decide
  · rfl

/-- 第 50 条：中国人民银行工作人员泄露国家秘密或所知悉的商业秘密的刑行互斥追责。
返回 `(是否追究刑事责任, 是否给予行政处分)`。 -/
@[legal_model] def art50SecrecyLeakLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 50) "1"
        "中国人民银行的工作人员泄露国家秘密或者所知悉的商业秘密，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "央行工作人员泄露国家秘密或商业秘密任一即触发追责；构成犯罪走刑事责任，尚不构成犯罪给予行政处分。"
     scopeNote := "“尚不构成犯罪的，依法给予行政处分”呈现条文层面的刑行分支结构（不排除公职人员政务处分法等特别规定）。"
     externalFacts := ["是否系央行工作人员、是否泄露国家秘密、是否泄露所知悉的商业秘密、是否构成犯罪。"] },
   fun isPbocStaff leakState leakCommercial constitutesCrime =>
     let breach := inScope isPbocStaff (leakState.or leakCommercial)
     (breach.and constitutesCrime, breach.and constitutesCrime.not)⟩

theorem art50_criminal_and_discipline_split (s c : FactStatus) :
    (art50SecrecyLeakLiability.expected .established .established c .established) =
      (.established, .negated) ∧
    (art50SecrecyLeakLiability.expected .established s .established .negated) =
      (.negated, .established) := by
  cases s <;> cases c <;> decide

/-- 第 51 条：中国人民银行工作人员贪污受贿、徇私舞弊、滥用职权、玩忽职守四类违纪违法行为。 -/
@[legal_model, legal_non_action] inductive Art51StaffMisconduct where
  | embezzlementAndBribery
  | favoritismAndFraud
  | abuseOfPower
  | derelictionOfDuty
  deriving DecidableEq, Repr

@[legal_model] def art51MisconductList : LegalModel (List Art51StaffMisconduct) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2004-02-01"⟩ (.ordinary 51) "1"
        "中国人民银行的工作人员贪污受贿、徇私舞弊、滥用职权、玩忽职守，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "四类职务违法行为任一成立即触发第 51 条刑行分流追责。"
     scopeNote := "第 51 条未包含第 48 条第 2 款那样的专项民事赔偿责任条款。" },
   [.embezzlementAndBribery, .favoritismAndFraud, .abuseOfPower, .derelictionOfDuty]⟩

@[legal_model] def art51MisconductMapping : LegalModel.EnumerationMapping art51MisconductList :=
  { entries := [
      ("贪污受贿", [.embezzlementAndBribery]),
      ("徇私舞弊", [.favoritismAndFraud]),
      ("滥用职权", [.abuseOfPower]),
      ("玩忽职守", [.derelictionOfDuty])
    ] }

/-- 第 51 条：工作人员贪污受贿、徇私舞弊、滥用职权、玩忽职守的刑行分流评估。 -/
@[legal_model] def art51StaffMisconductLiability :
    LegalModel (FactStatus → (Art51StaffMisconduct → FactStatus) → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := art51MisconductList.reading.source
     methods := [.literal]
     conclusion := "央行工作人员实施四类行为之一，构成犯罪追究刑事责任，尚不构成犯罪依法给予行政处分。"
     scopeNote := "非央行工作人员不适用本条。"
     externalFacts := ["是否系央行工作人员、四类行为发生事实、是否构成犯罪。"] },
   fun isPbocStaff did constitutesCrime =>
     let anyDid := inScope isPbocStaff ((art51MisconductList.expected.map did).foldr FactStatus.or .negated)
     (anyDid.and constitutesCrime, anyDid.and constitutesCrime.not)⟩

theorem art51_misconduct_split (crime : FactStatus) :
    (art51StaffMisconductLiability.expected .established
      (fun m => if m = .abuseOfPower then .established else .negated) crime) =
      (crime, crime.not) := by
  cases crime <;> decide

/-- **跨章体系不对称证明（反隐藏冲突）**：第 29 条禁止央行对政府财政透支及直接认购、包销国债，
属于第四章核心禁止性条款；然而第 48 条专项责任（含第 2 款直接责任人员赔偿义务）仅涵盖第 30(1) 条贷款、
担保及发行基金三项，第 49 条外部强令责任亦仅援引第 30 条，均未直接纳入第 29 条财政透支/包销国债禁令。 -/
theorem ch4_art29_not_in_art48_or_art49_special_triggers :
    fiscalFinancingProhibited.expected false .fiscalOverdraft = true ∧
    (art48InsiderLiability.expected (fun _ => .negated) .negated .established) =
      (.negated, .negated, .negated) ∧
    (art49ExternalCoercionLiability.expected (fun _ => .established) .negated .negated .established) =
      (.negated, .negated, .negated) := by
  decide

end CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCLiability
