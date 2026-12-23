import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国粮食安全保障法》供粮保障中的主体与义务
2023-12-29 通过，2024-06-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_a42c9f9bfd5c4cdb9b7a4823a204f015.html

第13条管控与报告，第30、31条承储，第29、67条动用与记录，
第39、42条库存及加工，第50、51条应急。每次核对同一主体和事项。
身份不符或待核时不对该主体下结论。事实相互冲突时将争议事实记为未定。
-/

namespace CnLaw.Semantics.FoodSecurity.Supply
open CnLaw CnLaw.Organization

/-- 仅在适用主体已确认时读出判断，不从身份缺失推出免责。 -/
@[legal_auxiliary "通用三值投影，前提未确证时屏蔽结果"] def scopedFact
    (scope result : FactStatus) : FactStatus :=
  match scope with
  | .established => result
  | _ => .undetermined

/-- 按本地保供目标核对三项工作，首参为县级以上地方人民政府身份。 -/
@[legal_model] def landControl :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 13 "1"
       "县级以上地方人民政府应当根据粮食和重要农产品保供目标任务，加强耕地种植用途管控，落实耕地利用优先序，调整优化种植结构。"
     methods := [.literal]
     conclusion := "保供目标任务是依据，种植用途管控、优先序落实和结构调整优化均须核对。"
     scopeNote := "不据单一作物推定违反优先序，也不设种粮比例。"
     externalFacts := ["政府身份、是否依据当地保供目标、管控、优先序和结构调整的落实情况。"] },
   fun gov targets control priority structureAdjusted =>
     scopedFact gov (.all [targets, control, priority, structureAdjusted])⟩

theorem priority_needed (g t c p s : FactStatus) :
    landControl.expected g t c p s = .established ↔ g = .established ∧
      t = .established ∧ c = .established ∧ p = .established ∧ s = .established := by
  cases g <;> simp [landControl, scopedFact, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 政策中点名的谷物。 -/
@[legal_model, legal_non_action] inductive Cereal where
  | rice
  | wheat
  | maize
  deriving DecidableEq, Repr

@[legal_model] def cereals : LegalModel (List Cereal) :=
  ⟨{ source := ⟨⟨.pending "guobanfa-2020-44" "国务院办公厅关于防止耕地“非粮化”稳定粮食生产的意见",
       "2020-11-04", .body, "4"⟩, "稻谷、小麦、玉米"⟩
     methods := [.literal]
     conclusion := "列出意见特别保障种植面积的三大谷物。"
     scopeNote := "不定义本法全部粮食品种。" }, [.rice, .wheat, .maize]⟩

@[legal_model] def cerealMapping : LegalModel.EnumerationMapping cereals :=
  { entries := [("稻谷", [.rice]), ("小麦", [.wheat]), ("玉米", [.maize])] }

/-- 国办发〔2020〕44号第（四）项给出的政策检查，不能代替第13条完整判断。
https://app.www.gov.cn/govdata/gov/202011/17/464992/article.html -/
@[legal_model] def permanentPriority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "guobanfa-2020-44" "国务院办公厅关于防止耕地“非粮化”稳定粮食生产的意见",
       "2020-11-04", .body, "4"⟩,
       "永久基本农田是依法划定的优质耕地，要重点用于发展粮食生产，特别是保障稻谷、小麦、玉米三大谷物的种植面积。"⟩
     supporting := [⟨landControl.reading.source, .relatedProvision, "区分法定管控任务与政策中的具体重点。"⟩]
     methods := [.literal]
     conclusion := "对永久基本农田核对粮食生产重点及三大谷物面积保障。"
     scopeNote := "按区域核对政策落实，不要求每块地同时种三种作物，不推出排他用途。"
     externalFacts := ["永久基本农田范围、粮食生产重点、稻谷、小麦和玉米面积保障情况。"] },
   fun permanent focusGrain rice wheat maize =>
     let areas := cereals.expected.map fun
       | .rice => rice
       | .wheat => wheat
       | .maize => maize
     scopedFact permanent (.all (focusGrain :: areas))⟩

theorem area_safeguards (p g r w m : FactStatus) :
    permanentPriority.expected p g r w m = .established ↔ p = .established ∧
      g = .established ∧ r = .established ∧ w = .established ∧ m = .established := by
  cases p <;> simp [permanentPriority, cereals, scopedFact, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 报告主体为村民委员会或农村集体经济组织。两条去向各自核对及时性。
输出发现后义务是否触发、是否触发且未及时报告。 -/
@[legal_model] def landReport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 13 "2"
       "村民委员会、农村集体经济组织发现违反耕地种植用途管控要求行为的，应当及时向乡镇人民政府或者县级人民政府农业农村主管部门报告。"
     methods := [.literal]
     conclusion := "发现违规触发报告，两条途径任一及时即可。"
     scopeNote := "不把管控部门的日常监督职责移给报告人。"
     externalFacts := ["报告人身份、发现违规、及时报乡镇政府、及时报县级政府农业农村主管部门。"] },
   fun actor found township county =>
     (scopedFact actor found, scopedFact actor (found.and (township.or county).not))⟩

theorem report_omission (a f t c : FactStatus) :
    (landReport.expected a f t c).2 = .established ↔ a = .established ∧
      f = .established ∧ t = .negated ∧ c = .negated := by
  cases a <;> cases f <;> cases t <;> cases c <;> decide

/-- 在企业或其他组织范围内逐级核定实际承储关系，可同时承储多个层级。
enterprise 为否表示其他组织。 -/
@[legal_model] structure Keeper where
  organization : FactStatus
  enterprise : FactStatus
  central : FactStatus
  provincial : FactStatus
  otherLocal : FactStatus

/-- 第一款分开义务覆盖所有政府储备层级。 -/
@[legal_model] def separation : LegalModel (Keeper → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 30 "1"
       "承储政府粮食储备的企业或者其他组织应当遵守法律、法规和国家有关规定，实行储备与商业性经营业务分开，"
     supporting := [⟨.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 29 "1" "政府粮食储备分为中央政府储备和地方政府储备。",
       .relatedProvision, "地方再按第二款的省级界线拆分。"⟩]
     methods := [.literal, .systematic]
     conclusion := "组织承储任一层级的政府储备即须分开。"
     scopeNote := "仅判断义务触发。没有政府承储关系时不评价商业业务。"
     externalFacts := ["组织身份及各层级承储关系。"] },
   fun k => scopedFact k.organization
     (scopedFact (k.central.or (k.provincial.or k.otherLocal)) .established)⟩

/-- 第二款中的两类承储对象。 -/
@[legal_model, legal_non_action] inductive Tier where
  | central
  | provincial
  deriving DecidableEq, Repr

@[legal_model] def tiers : LegalModel (List Tier) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 30 "2" "中央政府粮食储备和省级地方政府粮食储备"
     methods := [.literal]
     conclusion := "只列中央与省级地方两类储备。"
     scopeNote := "不将其他地方政府储备列入本款。" }, [.central, .provincial]⟩

@[legal_model] def tierMapping : LegalModel.EnumerationMapping tiers :=
  { entries := [("中央政府粮食储备", [.central]), ("省级地方政府粮食储备", [.provincial])] }

/-- 用布尔值枚举两种读法。false 分列适用，true 同时承储（待核对照）。
否定只表示第二款触发条件不齐。 -/
@[legal_model] def divest : LegalModel (Bool → Keeper → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 30 "2" "承储中央政府粮食储备和省级地方政府粮食储备的企业应当剥离商业性经营业务。"
     supporting := [⟨separation.reading.source, .relatedProvision, "前款同时涵盖其他组织。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第二款另限企业。比较将和理解为并列对象或要求同一企业兼储两类的后果。"
     scopeNote := "不把兼储假设当作已确认的限制，不判实际剥离是否完成。"
     externalFacts := ["企业资格与各层级承储关系。"] },
   fun both k =>
     let held := tiers.expected.map fun
       | .central => k.central
       | .provincial => k.provincial
     scopedFact (separation.expected k) (k.enterprise.and
       (if both then .all held else held.foldr FactStatus.or .negated))⟩

theorem separation_iff (k : Keeper) :
    separation.expected k = .established ↔ k.organization = .established ∧
      (k.central = .established ∨ k.provincial = .established ∨ k.otherLocal = .established) := by
  obtain ⟨o, e, c, p, l⟩ := k
  cases o <;> cases c <;> cases p <;> cases l <;> simp [separation, scopedFact, FactStatus.or]

theorem divest_iff (k : Keeper) (both : Bool) :
    divest.expected both k = .established ↔ separation.expected k = .established ∧
      k.enterprise = .established ∧
      (if both then k.central = .established ∧ k.provincial = .established
       else k.central = .established ∨ k.provincial = .established) := by
  simp only [divest, tiers, List.map, List.foldr]
  cases separation.expected k <;> cases both <;> cases k.central <;> cases k.provincial <;>
    simp [scopedFact, FactStatus.and_eq_established_iff, FactStatus.all, FactStatus.or]

/-- 仅省级承储时，两读法的差异不受其他地方承储关系影响。 -/
theorem provincial_split (l : FactStatus) :
    let k : Keeper := ⟨.established, .established, .negated, .established, l⟩
    separation.expected k = .established ∧ divest.expected false k = .established ∧
      divest.expected true k = .negated := by cases l <;> decide

theorem other_organization (both : Bool) (p l : FactStatus) :
    let k : Keeper := ⟨.established, .negated, .established, p, l⟩
    separation.expected k = .established ∧ divest.expected both k = .negated := by
  exact ⟨rfl, rfl⟩

example : divest.expected false ⟨.established, .established, .undetermined,
    .negated, .established⟩ = .undetermined := by decide

/-- 每一种报告对象分别核对虚报和瞒报。 -/
@[legal_model, legal_non_action] inductive Detail where
  | quantity
  | quality
  | variety
  deriving DecidableEq, Repr

@[legal_model] def details : LegalModel (List Detail) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 31 "1" "数量、质量、品种"
     methods := [.literal]
     conclusion := "三类信息均受虚报和瞒报禁令约束。"
     scopeNote := "限于政府粮食储备。" }, [.quantity, .quality, .variety]⟩

@[legal_model] def detailMapping : LegalModel.EnumerationMapping details :=
  { entries := [("数量", [.quantity]), ("质量", [.quality]), ("品种", [.variety])] }

@[legal_model] def misreport :
    LegalModel (Keeper → (Detail → FactStatus) → (Detail → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 31 "1" "承储政府粮食储备的企业或者其他组织应当保证政府粮食储备账实相符、账账相符，实行专仓储存、专人保管、专账记载，不得虚报、瞒报政府粮食储备数量、质量、品种。"
     supporting := [⟨separation.reading.source, .relatedProvision, "沿用相同承储主体范围。"⟩]
     methods := [.literal]
     conclusion := "任一对象有虚报或瞒报即触及报告禁令，不以账实不符为前提。"
     scopeNote := "只查本款末段，不据此判断专仓等义务。"
     externalFacts := ["对每类信息分别认定虚报和瞒报。"] },
   fun k falseReport conceal => scopedFact (separation.expected k)
     (details.expected.foldr (fun d acc => ((falseReport d).or (conceal d)).or acc) .negated)⟩

theorem clean_report_iff (k : Keeper) (f h : Detail → FactStatus) :
    misreport.expected k f h = .negated ↔ separation.expected k = .established ∧
      ∀ d, f d = .negated ∧ h d = .negated := by
  have expand (P : Detail → Prop) : (∀ d, P d) ↔ P .quantity ∧ P .quality ∧ P .variety :=
    ⟨fun u => ⟨u _, u _, u _⟩, fun ⟨a,b,c⟩ d => by cases d <;> assumption⟩
  simp only [misreport, details, List.foldr, expand]
  cases separation.expected k <;> simp [scopedFact, FactStatus.or_eq_negated_iff]

theorem one_false_report (k : Keeper) (f h : Detail → FactStatus) (d : Detail)
    (hk : separation.expected k = .established) (hd : f d = .established ∨ h d = .established) :
    misreport.expected k f h = .established := by
  have yes (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  simp [misreport, hk, scopedFact, details, yes]
  cases d <;> simp [hd]

/-- 中央储备粮的动用。国务院批准单独取证，不从启动应急响应推定。
配套条例 https://xzfg.moj.gov.cn/front/law/detail?LawID=29 -/
@[legal_model] def unauthorized : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 29 "3" "政府粮食储备的收购、销售、轮换、动用等应当严格按照国家有关规定执行。"
     supporting := [⟨⟨⟨.pending "moj-xzfg-29" "中央储备粮管理条例", "2016-02-06", 5, "2"⟩,
        "未经国务院批准，任何单位和个人不得擅自动用中央储备粮。"⟩,
        .companionNorm, "中央储备粮动用所适用的具体批准要求。"⟩]
     methods := [.systematic]
     conclusion := "任何单位和个人动用中央储备粮，核对是否未经国务院批准。"
     scopeNote := "不推及地方储备，不以有批准推定其他程序合规。"
     externalFacts := ["对象为中央储备粮、实际动用、国务院批准。"] },
   fun central used approved => scopedFact central (used.and approved.not)⟩

theorem unauthorized_iff (c u a : FactStatus) :
    unauthorized.expected c u a = .established ↔
      c = .established ∧ u = .established ∧ a = .negated := by
  cases c <;> cases u <;> cases a <;> decide

/-- 同一承储者动用其承储的中央储备粮，仅核对第一项中的违规动用和第二项中的缺记录。
两个分支之外的事由仍须另查。 -/
@[legal_model] def referral :
    LegalModel (Keeper → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 67 "1" "违反本法规定，承储政府粮食储备的企业或者其他组织有下列行为之一的，依照有关行政法规的规定处罚："
     supporting := [⟨.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 67 "1.1" "（一）拒不执行或者违反政府粮食储备的收购、销售、轮换、动用等规定；", .relatedProvision, "违规动用。"⟩,
       ⟨.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 67 "1.2" "（二）未对政府粮食储备的收购、销售、轮换、动用等进行全过程记录；", .relatedProvision, "动用未全过程记录。"⟩,
       ⟨.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 30 "3" "政府粮食储备的收购、销售、轮换、动用等应当进行全过程记录，实现政府粮食储备信息实时采集、处理、传输、共享，确保可查询、可追溯。", .relatedProvision, "动用的记录义务。"⟩,
       ⟨unauthorized.reading.source, .relatedProvision, "动用须遵守国家规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未获批准动用或动用未全过程记录，任一成立即进入相应处罚转致。"
     scopeNote := "限承储组织自身动用中央储备粮，不决定处罚种类、幅度或免责。"
     externalFacts := ["承储关系、实际动用、国务院批准、全过程记录。"] },
   fun k used approved recorded =>
     scopedFact (k.organization.and k.central)
       ((unauthorized.expected k.central used approved).or (used.and recorded.not))⟩

theorem referral_iff (k : Keeper) (u a r : FactStatus) :
    referral.expected k u a r = .established ↔ k.organization = .established ∧
      k.central = .established ∧ u = .established ∧ (a = .negated ∨ r = .negated) := by
  simp only [referral, unauthorized]
  cases k.organization <;> cases k.central <;> cases u <;> cases a <;> cases r <;> decide

theorem outsider_pending (k : Keeper) (u a r : FactStatus)
    (h : k.organization ≠ .established ∨ k.central ≠ .established) :
    referral.expected k u a r = .undetermined := by
  have hn : k.organization.and k.central ≠ .established := by
    intro eq
    obtain ⟨ho, hc⟩ := (FactStatus.and_eq_established_iff _ _).mp eq
    exact h.elim (fun n => n ho) (fun n => n hc)
  simp only [referral]
  cases he : k.organization.and k.central <;> simp_all [scopedFact]

example :
    let check := referral.expected ⟨.established, .undetermined, .established,
      .undetermined, .undetermined⟩ .established
    check .negated .established = .established ∧
    check .established .negated = .established ∧
    check .undetermined .established = .undetermined := by decide

/-- 规模以上（含本数）按适用标准外部认定。收购限粮食收购。 -/
@[legal_model] structure Business where
  operatorStatus : FactStatus
  purchase : FactStatus
  processing : FactStatus
  sales : FactStatus
  atScale : FactStatus

/-- 第39条划分经营者范围所用的业务类别。 -/
@[legal_model, legal_non_action] inductive Sector where
  | purchasing
  | processing
  | selling
  deriving DecidableEq, Repr

@[legal_model] def sectors : LegalModel (List Sector) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 39 "1" "粮食收购、加工、销售"
     methods := [.literal]
     conclusion := "按三类业务识别经营者，不因仅从事储存而列入。"
     scopeNote := "仅为本条库存义务的业务范围。" }, [.purchasing, .processing, .selling]⟩

@[legal_model] def sectorMapping : LegalModel.EnumerationMapping sectors :=
  { entries := [("粮食收购", [.purchasing]), ("加工", [.processing]), ("销售", [.selling])] }

/-- 首项查主体业务和规模，次项再查当地省级规定的特定情况。
不从当地规定缺证推断没有库存义务。 -/
@[legal_model] def stock :
    LegalModel (Business → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 39 "1" "从事粮食收购、加工、销售的规模以上经营者，应当按照所在地省、自治区、直辖市人民政府的规定，执行特定情况下的粮食库存量。"
     methods := [.literal]
     conclusion := "粮食收购、加工、销售任一业务与规模条件并用，实际执行还须落入所在地省级规定的特定情况。"
     scopeNote := "只查触发，不设置全国统一库存量。"
     externalFacts := ["经营者身份、三类业务、规模认定及所在地省级规定所指情形。"] },
   fun b situation =>
     let activities := sectors.expected.map fun
       | .purchasing => b.purchase
       | .processing => b.processing
       | .selling => b.sales
     let covered := b.atScale.and (activities.foldr FactStatus.or .negated)
     (covered, scopedFact (b.operatorStatus.and covered) situation)⟩

theorem stock_scope (b : Business) (s : FactStatus) :
    (stock.expected b s).1 = .established ↔ b.atScale = .established ∧
      (b.purchase = .established ∨ b.processing = .established ∨ b.sales = .established) := by
  simp only [stock, sectors, List.map, List.foldr, FactStatus.and_eq_established_iff]
  cases b.purchase <;> cases b.processing <;> cases b.sales <;> simp [FactStatus.or]

theorem stock_trigger (b : Business) (s : FactStatus) :
    (stock.expected b s).2 = .established ↔ b.operatorStatus = .established ∧
      (stock.expected b s).1 = .established ∧ s = .established := by
  generalize hx : (stock.expected b s).1 = x
  change scopedFact (b.operatorStatus.and (stock.expected b s).1) s = _ ↔ _
  rw [hx]
  cases b.operatorStatus <;> cases x <;> cases s <;> decide

/-- 加工禁令不沿用库存规模门槛。 -/
@[legal_model] def processingBan :
    LegalModel (Business → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 42 "2" "粮食加工经营者应当执行国家有关标准，不得掺杂使假、以次充好，对其加工的粮食质量安全负责，接受监督。"
     methods := [.literal]
     conclusion := "粮食加工经营者掺杂使假、以次充好任一成立即触及禁令。"
     scopeNote := "不从承储身份推定加工，不判其他质量责任。"
     externalFacts := ["加工经营身份、掺杂使假、以次充好。"] },
   fun b adulterate inferior =>
     scopedFact (b.operatorStatus.and b.processing) (adulterate.or inferior)⟩

theorem processing_iff (b : Business) (a i : FactStatus) :
    processingBan.expected b a i = .established ↔ b.operatorStatus = .established ∧
      b.processing = .established ∧ (a = .established ∨ i = .established) := by
  simp only [processingBan]
  cases b.operatorStatus <;> cases b.processing <;> cases a <;> cases i <;> decide

theorem small_processor (p s localRule : FactStatus) :
    let b : Business := ⟨.established, p, .established, s, .negated⟩
    (stock.expected b localRule).1 = .negated ∧
      (stock.expected b localRule).2 = .undetermined ∧
      processingBan.expected b .negated .established = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 同一次应急事件的启动阶段。首参为县级以上人民政府身份。
分别输出及时启动义务的触发、触发而未及时启动。 -/
@[legal_model] def response :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 50 "1" "县级以上人民政府按照权限确认出现粮食应急状态的，应当及时启动应急响应，可以依法采取下列应急处置措施："
     methods := [.literal]
     conclusion := "按权限确认出现应急状态后必须及时响应。具体处置措施另有授权条件。"
     scopeNote := "只查启动，不把任一可选措施设为必选。"
     externalFacts := ["政府身份和层级、确认权限、实际确认出现应急状态、及时启动。"] },
   fun gov power confirmed timely =>
     let trigger := scopedFact gov (power.and confirmed)
     (trigger, scopedFact gov ((power.and confirmed).and timely.not))⟩

theorem response_iff (g p c t : FactStatus) :
    (response.expected g p c t).1 = .established ↔
      g = .established ∧ p = .established ∧ c = .established := by
  simp only [response]
  cases g <;> cases p <;> cases c <;> decide

theorem late_response (g p c t : FactStatus) :
    (response.expected g p c t).2 = .established ↔
      (response.expected g p c t).1 = .established ∧ t = .negated := by
  cases g <;> cases p <;> cases c <;> cases t <;> decide

/-- 消除后的阶段。分别输出义务触发、触发且两项已履行。
及时性只修饰终止措施，恢复能力单独取证。 -/
@[legal_model] def recovery :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_065", "2023-12-29"⟩ 51 "1" "粮食应急状态消除后，县级以上人民政府应当及时终止实施应急处置措施，并恢复应对粮食应急状态的能力。"
     methods := [.literal]
     conclusion := "应急状态消除触发县级以上人民政府及时终止实施处置措施及恢复应对能力的义务。"
     scopeNote := "不推导宣布状态消除的权限，不额外要求曾由本机关启动。"
     externalFacts := ["政府身份和层级、状态消除、及时终止实施措施、能力恢复。"] },
   fun gov ended stopped restored =>
     (scopedFact gov ended, scopedFact gov (.all [ended, stopped, restored]))⟩

theorem recovery_iff (g e s r : FactStatus) :
    (recovery.expected g e s r).2 = .established ↔ g = .established ∧
      e = .established ∧ s = .established ∧ r = .established := by
  cases g <;> simp [recovery, scopedFact, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 启动阶段确认权限未明，仍可独立核对消除后的工作。 -/
theorem separate_stages (t r : FactStatus) :
    (response.expected .established .undetermined .established t).1 = .undetermined ∧
    recovery.expected .established .established .established r = (.established, r) := by
  cases r <;> exact ⟨rfl, rfl⟩

example : recovery.expected .negated .established .established .established =
    (.undetermined, .undetermined) := by decide

-- 交叉引用容易错挂，逐项核对主引与承储转致所依的条款位置。
example :
    let position := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    [landControl.reading.source, landReport.reading.source, separation.reading.source,
      tiers.reading.source, divest.reading.source, details.reading.source, misreport.reading.source,
      unauthorized.reading.source, referral.reading.source, sectors.reading.source,
      stock.reading.source, processingBan.reading.source, response.reading.source,
      recovery.reading.source].map position =
      [(13, "1"), (13, "2"), (30, "1"), (30, "2"), (30, "2"), (31, "1"), (31, "1"),
       (29, "3"), (67, "1"), (39, "1"), (39, "1"), (42, "2"), (50, "1"), (51, "1")] ∧
    separation.reading.supporting.map (fun x => position x.source) = [(29, "1")] ∧
    unauthorized.reading.supporting.map (fun x => position x.source) = [(5, "2")] ∧
    referral.reading.supporting.map (fun x => position x.source) =
      [(67, "1.1"), (67, "1.2"), (30, "3"), (29, "3")] := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive SupplyClause where
  | art13p1CroplandUse
  | art13p1GovControl
  | art13p1RulesByAgri
  | art13p2Supervision
  | art13p2VillageReport
  | art29p1ReserveSystem
  | art29p2ScaleLayout
  | art29p3Operations
  | art30p1KeeperDuties
  | art30p2DivestCommercial
  | art30p3FullRecord
  | art31p1AccountingStorage
  | art31p1NoMisreport
  | art31p2QualityTesting
  | art39p1LeadSubject
  | art39p1InventoryDuty
  | art42p1ProcessingSupport
  | art42p2ProcessorDuties
  | art50p1EmergencyLaunch
  | art50p1Item1
  | art50p1Item2
  | art50p1Item3
  | art50p1Item4
  | art50p1Item5
  | art50p2StateCouncilPrice
  | art50p3PublicCooperation
  | art50p4Compensation
  | art51p1TerminateRecover
  | art67p1KeeperPenalty
  | art67p1Item1
  | art67p1Item2
  | art67p1Item3
  | art67p2OperatorPenalty
  deriving DecidableEq, Repr

@[legal_model] def art13p1S1Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 13 "1" "耕地应当主要用于粮食和棉、油、糖、蔬菜等农产品及饲草饲料生产。").literalModel
    "耕地应当主要用于粮食和棉、油、糖、蔬菜等农产品及饲草饲料生产。"
    "仅核对第 13 条第 1 款第 1 句。"
    [.art13p1CroplandUse]
@[legal_model] def art13p1S1Map : LegalModel.EnumerationMapping art13p1S1Model :=
  art13p1S1Model.mapSingleExplicit "耕地应当主要用于粮食和棉、油、糖、蔬菜等农产品及饲草饲料生产" [.art13p1CroplandUse]
@[norm_projection] def art13p1S1Projection : LegalModel.EnumerationProjection art13p1S1Model :=
  art13p1S1Map.statement .duty "耕地"
    (decode := art13p1S1Map.decodeExact
      "主要用于粮食和棉、油、糖、蔬菜等农产品及饲草饲料生产"
      "耕地应当主要用于粮食和棉、油、糖、蔬菜等农产品及饲草饲料生产")

@[legal_model] def art13p1S2Model : LegalModel (List SupplyClause) :=
  landControl.reading.source.literalModel
    "县级以上地方人民政府应当根据粮食和重要农产品保供目标任务，加强耕地种植用途管控，落实耕地利用优先序，调整优化种植结构。"
    "仅核对第 13 条第 1 款第 2 句。"
    [.art13p1GovControl]
@[legal_model] def art13p1S2Map : LegalModel.EnumerationMapping art13p1S2Model :=
  art13p1S2Model.mapSingleExplicit "县级以上地方人民政府应当根据粮食和重要农产品保供目标任务，加强耕地种植用途管控，落实耕地利用优先序，调整优化种植结构" [.art13p1GovControl]
@[norm_projection] def art13p1S2Projection : LegalModel.EnumerationProjection art13p1S2Model :=
  art13p1S2Map.statement .duty "县级以上地方人民政府"
    (decode := art13p1S2Map.decodeExact
      "加强耕地种植用途管控，落实耕地利用优先序，调整优化种植结构"
      "县级以上地方人民政府应当根据粮食和重要农产品保供目标任务，加强耕地种植用途管控，落实耕地利用优先序，调整优化种植结构")
    (prerequisites := ["根据粮食和重要农产品保供目标任务"])

@[legal_model] def art13p1S3Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 13 "1" "具体办法由国务院农业农村主管部门制定。").literalModel
    "具体办法由国务院农业农村主管部门制定。"
    "仅核对第 13 条第 1 款第 3 句。"
    [.art13p1RulesByAgri]
@[legal_model] def art13p1S3Map : LegalModel.EnumerationMapping art13p1S3Model :=
  art13p1S3Model.mapSingleExplicit "具体办法由国务院农业农村主管部门制定" [.art13p1RulesByAgri]
@[norm_projection] def art13p1S3Projection : LegalModel.EnumerationProjection art13p1S3Model :=
  art13p1S3Map.statement .authority "国务院农业农村主管部门"
    (decode := art13p1S3Map.decodeExact
      "制定具体办法"
      "具体办法由国务院农业农村主管部门制定")

@[legal_model] def art13p2S1Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 13 "2" "县级以上地方人民政府农业农村主管部门应当加强耕地种植用途管控日常监督。").literalModel
    "县级以上地方人民政府农业农村主管部门应当加强耕地种植用途管控日常监督。"
    "仅核对第 13 条第 2 款第 1 句。"
    [.art13p2Supervision]
@[legal_model] def art13p2S1Map : LegalModel.EnumerationMapping art13p2S1Model :=
  art13p2S1Model.mapSingleExplicit "县级以上地方人民政府农业农村主管部门应当加强耕地种植用途管控日常监督" [.art13p2Supervision]
@[norm_projection] def art13p2S1Projection : LegalModel.EnumerationProjection art13p2S1Model :=
  art13p2S1Map.statement .duty "县级以上地方人民政府农业农村主管部门"
    (decode := art13p2S1Map.decodeExact
      "加强耕地种植用途管控日常监督"
      "县级以上地方人民政府农业农村主管部门应当加强耕地种植用途管控日常监督")

@[legal_model] def art13p2S2Model : LegalModel (List SupplyClause) :=
  landReport.reading.source.literalModel
    "村民委员会、农村集体经济组织发现违反耕地种植用途管控要求行为的，应当及时报告。"
    "仅核对第 13 条第 2 款第 2 句。"
    [.art13p2VillageReport]
@[legal_model] def art13p2S2Map : LegalModel.EnumerationMapping art13p2S2Model :=
  art13p2S2Model.mapSingleExplicit "村民委员会、农村集体经济组织发现违反耕地种植用途管控要求行为的，应当及时向乡镇人民政府或者县级人民政府农业农村主管部门报告"
  [.art13p2VillageReport]
@[norm_projection] def art13p2S2Projection : LegalModel.EnumerationProjection art13p2S2Model :=
  art13p2S2Map.statement .duty "村民委员会、农村集体经济组织"
    (decode := art13p2S2Map.decodeExact
      "及时向乡镇人民政府或者县级人民政府农业农村主管部门报告"
      "村民委员会、农村集体经济组织发现违反耕地种植用途管控要求行为的，应当及时向乡镇人民政府或者县级人民政府农业农村主管部门报告")
    (prerequisites := ["发现违反耕地种植用途管控要求行为"])
    (proceduralTiming := some "及时")

@[legal_model] def art29p1Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 29 "1" "国家建立政府粮食储备体系。政府粮食储备分为中央政府储备和地方政府储备。政府粮食储备用于调节粮食供求、稳定粮食市场、应对突发事件等。").literalModel
    "国家建立政府粮食储备体系，分为中央和地方储备，用于调节供求、稳定市场和应对突发事件。"
    "仅核对第 29 条第 1 款。"
    [.art29p1ReserveSystem]
@[legal_model] def art29p1Map : LegalModel.EnumerationMapping art29p1Model :=
  art29p1Model.mapSingleExplicit "国家建立政府粮食储备体系。政府粮食储备分为中央政府储备和地方政府储备。政府粮食储备用于调节粮食供求、稳定粮食市场、应对突发事件等"
  [.art29p1ReserveSystem]
@[norm_projection] def art29p1Projection : LegalModel.EnumerationProjection art29p1Model :=
  art29p1Map.statement .composition "国家"
    (decode := art29p1Map.decodeExact
      "建立政府粮食储备体系；政府粮食储备分为中央政府储备和地方政府储备；用于调节粮食供求、稳定粮食市场、应对突发事件等"
      "国家建立政府粮食储备体系。政府粮食储备分为中央政府储备和地方政府储备。政府粮食储备用于调节粮食供求、稳定粮食市场、应对突发事件等")

@[legal_model] def art29p2Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 29 "2" "中央政府粮食储备规模和地方政府粮食储备总量规模由国务院确定并实行动态调整。政府粮食储备的品种结构、区域布局按照国务院有关规定确定。").literalModel
    "中央和地方政府粮食储备规模由国务院确定并动态调整，品种结构和区域布局按国务院有关规定确定。"
    "仅核对第 29 条第 2 款。"
    [.art29p2ScaleLayout]
@[legal_model] def art29p2Map : LegalModel.EnumerationMapping art29p2Model :=
  art29p2Model.mapSingleExplicit "中央政府粮食储备规模和地方政府粮食储备总量规模由国务院确定并实行动态调整。政府粮食储备的品种结构、区域布局按照国务院有关规定确定"
  [.art29p2ScaleLayout]
@[norm_projection] def art29p2Projection : LegalModel.EnumerationProjection art29p2Model :=
  art29p2Map.statement .authority "国务院"
    (decode := art29p2Map.decodeExact
      "确定中央政府粮食储备规模和地方政府粮食储备总量规模并实行动态调整；按照有关规定确定政府粮食储备的品种结构、区域布局"
      "中央政府粮食储备规模和地方政府粮食储备总量规模由国务院确定并实行动态调整。政府粮食储备的品种结构、区域布局按照国务院有关规定确定")

@[legal_model] def art29p3Model : LegalModel (List SupplyClause) :=
  unauthorized.reading.source.literalModel
    "政府粮食储备的收购、销售、轮换、动用等应当严格按照国家有关规定执行。"
    "仅核对第 29 条第 3 款。"
    [.art29p3Operations]
@[legal_model] def art29p3Map : LegalModel.EnumerationMapping art29p3Model :=
  art29p3Model.mapSingleExplicit "政府粮食储备的收购、销售、轮换、动用等应当严格按照国家有关规定执行" [.art29p3Operations]
@[norm_projection] def art29p3Projection : LegalModel.EnumerationProjection art29p3Model :=
  art29p3Map.statement .duty "政府粮食储备的收购、销售、轮换、动用等主体"
    (decode := art29p3Map.decodeExact
      "严格按照国家有关规定执行"
      "政府粮食储备的收购、销售、轮换、动用等应当严格按照国家有关规定执行")

@[legal_model] def art30p1Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 30 "1" "承储政府粮食储备的企业或者其他组织应当遵守法律、法规和国家有关规定，实行储备与商业性经营业务分开，建立健全内部管理制度，落实安全生产责任和消防安全责任，对承储粮食数量、质量负责，实施粮食安全风险事项报告制度，确保政府粮食储备安全。").literalModel
    "承储政府粮食储备的企业或者其他组织应当遵守规定、实行储备与商业性经营业务分开并确保储备安全。"
    "仅核对第 30 条第 1 款。"
    [.art30p1KeeperDuties]
@[legal_model] def art30p1Map : LegalModel.EnumerationMapping art30p1Model :=
  art30p1Model.mapSingleExplicit "承储政府粮食储备的企业或者其他组织应当遵守法律、法规和国家有关规定，实行储备与商业性经营业务分开，建立健全内部管理制度，落实安全生产责任和消防安全责任，对承储粮食数量、质量负责，实施粮食安全风险事项报告制度，确保政府粮食储备安全"
  [.art30p1KeeperDuties]
@[norm_projection] def art30p1Projection : LegalModel.EnumerationProjection art30p1Model :=
  art30p1Map.statement .duty "承储政府粮食储备的企业或者其他组织"
    (decode := art30p1Map.decodeExact
      "遵守法律、法规和国家有关规定，实行储备与商业性经营业务分开，建立健全内部管理制度，落实安全生产责任和消防安全责任，对承储粮食数量、质量负责，实施粮食安全风险事项报告制度，确保政府粮食储备安全"
      "承储政府粮食储备的企业或者其他组织应当遵守法律、法规和国家有关规定，实行储备与商业性经营业务分开，建立健全内部管理制度，落实安全生产责任和消防安全责任，对承储粮食数量、质量负责，实施粮食安全风险事项报告制度，确保政府粮食储备安全")

@[legal_model] def art30p2Model : LegalModel (List SupplyClause) :=
  divest.reading.source.literalModel
    "承储中央政府粮食储备和省级地方政府粮食储备的企业应当剥离商业性经营业务。"
    "仅核对第 30 条第 2 款。"
    [.art30p2DivestCommercial]
@[legal_model] def art30p2Map : LegalModel.EnumerationMapping art30p2Model :=
  art30p2Model.mapSingleExplicit "承储中央政府粮食储备和省级地方政府粮食储备的企业应当剥离商业性经营业务" [.art30p2DivestCommercial]
@[norm_projection] def art30p2Projection : LegalModel.EnumerationProjection art30p2Model :=
  art30p2Map.statement .duty "承储中央政府粮食储备和省级地方政府粮食储备的企业"
    (decode := art30p2Map.decodeExact
      "剥离商业性经营业务"
      "承储中央政府粮食储备和省级地方政府粮食储备的企业应当剥离商业性经营业务")

@[legal_model] def art30p3Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 30 "3" "政府粮食储备的收购、销售、轮换、动用等应当进行全过程记录，实现政府粮食储备信息实时采集、处理、传输、共享，确保可查询、可追溯。").literalModel
    "政府粮食储备的收购、销售、轮换、动用等应当进行全过程记录并确保可查询、可追溯。"
    "仅核对第 30 条第 3 款。"
    [.art30p3FullRecord]
@[legal_model] def art30p3Map : LegalModel.EnumerationMapping art30p3Model :=
  art30p3Model.mapSingleExplicit "政府粮食储备的收购、销售、轮换、动用等应当进行全过程记录，实现政府粮食储备信息实时采集、处理、传输、共享，确保可查询、可追溯" [.art30p3FullRecord]
@[norm_projection] def art30p3Projection : LegalModel.EnumerationProjection art30p3Model :=
  art30p3Map.statement .duty "政府粮食储备的收购、销售、轮换、动用等主体"
    (decode := art30p3Map.decodeExact
      "进行全过程记录，实现政府粮食储备信息实时采集、处理、传输、共享，确保可查询、可追溯"
      "政府粮食储备的收购、销售、轮换、动用等应当进行全过程记录，实现政府粮食储备信息实时采集、处理、传输、共享，确保可查询、可追溯")

@[legal_model] def art31p1S1Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 31 "1" "承储政府粮食储备的企业或者其他组织应当保证政府粮食储备账实相符、账账相符，实行专仓储存、专人保管、专账记载").literalModel
    "承储政府粮食储备的企业或者其他组织应当保证账实相符、账账相符，实行专仓、专人、专账管理。"
    "仅核对第 31 条第 1 款前段。"
    [.art31p1AccountingStorage]
@[legal_model] def art31p1S1Map : LegalModel.EnumerationMapping art31p1S1Model :=
  art31p1S1Model.mapSingleExplicit "承储政府粮食储备的企业或者其他组织应当保证政府粮食储备账实相符、账账相符，实行专仓储存、专人保管、专账记载" [.art31p1AccountingStorage]
@[norm_projection] def art31p1S1Projection : LegalModel.EnumerationProjection art31p1S1Model :=
  art31p1S1Map.statement .duty "承储政府粮食储备的企业或者其他组织"
    (decode := art31p1S1Map.decodeExact
      "保证政府粮食储备账实相符、账账相符，实行专仓储存、专人保管、专账记载"
      "承储政府粮食储备的企业或者其他组织应当保证政府粮食储备账实相符、账账相符，实行专仓储存、专人保管、专账记载")

@[legal_model] def art31p1S2Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 31 "1" "不得虚报、瞒报政府粮食储备数量、质量、品种。").literalModel
    "不得虚报、瞒报政府粮食储备数量、质量、品种。"
    "仅核对第 31 条第 1 款后段。"
    [.art31p1NoMisreport]
@[legal_model] def art31p1S2Map : LegalModel.EnumerationMapping art31p1S2Model :=
  art31p1S2Model.mapSingleExplicit "不得虚报、瞒报政府粮食储备数量、质量、品种" [.art31p1NoMisreport]
@[norm_projection] def art31p1S2Projection : LegalModel.EnumerationProjection art31p1S2Model :=
  art31p1S2Map.statement .prohibition "承储政府粮食储备的企业或者其他组织"
    (decode := art31p1S2Map.decodeExact
      "虚报、瞒报政府粮食储备数量、质量、品种"
      "不得虚报、瞒报政府粮食储备数量、质量、品种")

@[legal_model] def art31p2Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 31 "2" "承储政府粮食储备的企业或者其他组织应当执行储备粮食质量安全检验监测制度，保证政府粮食储备符合规定的质量安全标准、达到规定的质量等级。").literalModel
    "承储政府粮食储备的企业或者其他组织应当执行质量安全检验监测制度并保证达标。"
    "仅核对第 31 条第 2 款。"
    [.art31p2QualityTesting]
@[legal_model] def art31p2Map : LegalModel.EnumerationMapping art31p2Model :=
  art31p2Model.mapSingleExplicit "承储政府粮食储备的企业或者其他组织应当执行储备粮食质量安全检验监测制度，保证政府粮食储备符合规定的质量安全标准、达到规定的质量等级"
  [.art31p2QualityTesting]
@[norm_projection] def art31p2Projection : LegalModel.EnumerationProjection art31p2Model :=
  art31p2Map.statement .duty "承储政府粮食储备的企业或者其他组织"
    (decode := art31p2Map.decodeExact
      "执行储备粮食质量安全检验监测制度，保证政府粮食储备符合规定的质量安全标准、达到规定的质量等级"
      "承储政府粮食储备的企业或者其他组织应当执行储备粮食质量安全检验监测制度，保证政府粮食储备符合规定的质量安全标准、达到规定的质量等级")

@[legal_model] def art39p1LeadModel : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 39 "1"
    "从事粮食收购、加工、销售的规模以上经营者，").literalModel
    "第 39 条第 1 款主语范围（从事粮食收购、加工、销售的规模以上经营者）。"
    "补齐上游抽取记录截断的主语前缀原文。"
    [.art39p1LeadSubject]
@[legal_model] def art39p1LeadMap : LegalModel.EnumerationMapping art39p1LeadModel :=
  art39p1LeadModel.mapSingleExplicit "从事粮食收购、加工、销售的规模以上经营者" [.art39p1LeadSubject]

@[legal_model] def art39p1Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 39 "1"
    "应当按照所在地省、自治区、直辖市人民政府的规定，执行特定情况下的粮食库存量。").literalModel
    "从事粮食收购、加工、销售的规模以上经营者应当执行所在地省级人民政府规定的特定情况下的粮食库存量。"
    "仅核对第 39 条第 1 款行为部分。"
    [.art39p1InventoryDuty]
@[legal_model] def art39p1Map : LegalModel.EnumerationMapping art39p1Model :=
  art39p1Model.mapSingleExplicit "应当按照所在地省、自治区、直辖市人民政府的规定，执行特定情况下的粮食库存量" [.art39p1InventoryDuty]
@[norm_projection] def art39p1Projection : LegalModel.EnumerationProjection art39p1Model :=
  art39p1Map.statement .duty "从事粮食收购、加工、销售的规模以上经营者"
    (decode := art39p1Map.decodeExact
      "按照所在地省、自治区、直辖市人民政府的规定，执行特定情况下的粮食库存量"
      "应当按照所在地省、自治区、直辖市人民政府的规定，执行特定情况下的粮食库存量")
    (proceduralTiming := some "特定情况下")

@[legal_model] def art42p1Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 42 "1" "国家鼓励和引导粮食加工业发展，重点支持在粮食生产功能区和重要农产品生产保护区发展粮食加工业，协调推进粮食初加工、精深加工、综合利用加工，保障粮食加工产品有效供给和质量安全。").literalModel
    "国家鼓励和引导粮食加工业发展，重点支持两区加工业并保障有效供给和质量安全。"
    "仅核对第 42 条第 1 款。"
    [.art42p1ProcessingSupport]
@[legal_model] def art42p1Map : LegalModel.EnumerationMapping art42p1Model :=
  art42p1Model.mapSingleExplicit "国家鼓励和引导粮食加工业发展，重点支持在粮食生产功能区和重要农产品生产保护区发展粮食加工业，协调推进粮食初加工、精深加工、综合利用加工，保障粮食加工产品有效供给和质量安全"
  [.art42p1ProcessingSupport]
@[norm_projection] def art42p1Projection : LegalModel.EnumerationProjection art42p1Model :=
  art42p1Map.statement .purpose "国家"
    (decode := art42p1Map.decodeExact
      "鼓励和引导粮食加工业发展，重点支持在粮食生产功能区和重要农产品生产保护区发展粮食加工业，协调推进粮食初加工、精深加工、综合利用加工，保障粮食加工产品有效供给和质量安全"
      "国家鼓励和引导粮食加工业发展，重点支持在粮食生产功能区和重要农产品生产保护区发展粮食加工业，协调推进粮食初加工、精深加工、综合利用加工，保障粮食加工产品有效供给和质量安全")

@[legal_model] def art42p2Model : LegalModel (List SupplyClause) :=
  processingBan.reading.source.literalModel
    "粮食加工经营者应当执行国家有关标准，不得掺杂使假、以次充好，对质量安全负责并接受监督。"
    "仅核对第 42 条第 2 款。"
    [.art42p2ProcessorDuties]
@[legal_model] def art42p2Map : LegalModel.EnumerationMapping art42p2Model :=
  art42p2Model.mapSingleExplicit "粮食加工经营者应当执行国家有关标准，不得掺杂使假、以次充好，对其加工的粮食质量安全负责，接受监督" [.art42p2ProcessorDuties]
@[norm_projection] def art42p2Projection : LegalModel.EnumerationProjection art42p2Model :=
  art42p2Map.statement .duty "粮食加工经营者"
    (decode := art42p2Map.decodeExact
      "执行国家有关标准，不得掺杂使假、以次充好，对其加工的粮食质量安全负责，接受监督"
      "粮食加工经营者应当执行国家有关标准，不得掺杂使假、以次充好，对其加工的粮食质量安全负责，接受监督")

@[legal_model] def art50p1Model : LegalModel (List SupplyClause) :=
  response.reading.source.literalModel
    "县级以上人民政府按照权限确认出现粮食应急状态的，应当及时启动应急响应，可以依法采取应急处置措施。"
    "仅核对第 50 条第 1 款统领句。"
    [.art50p1EmergencyLaunch]
@[legal_model] def art50p1Map : LegalModel.EnumerationMapping art50p1Model :=
  art50p1Model.mapSingleExplicit "县级以上人民政府按照权限确认出现粮食应急状态的，应当及时启动应急响应，可以依法采取下列应急处置措施：" [.art50p1EmergencyLaunch]
@[norm_projection] def art50p1Projection : LegalModel.EnumerationProjection art50p1Model :=
  art50p1Map.statement .authority "县级以上人民政府"
    (decode := art50p1Map.decodeExact
      "确认出现粮食应急状态，及时启动应急响应，依法采取应急处置措施"
      "县级以上人民政府按照权限确认出现粮食应急状态的，应当及时启动应急响应，可以依法采取下列应急处置措施：")
    (prerequisites := ["按照权限确认出现粮食应急状态"])
    (proceduralTiming := some "确认出现粮食应急状态时")

@[legal_model] def art50p1ItemsModel : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 50 "1" "（一）本法第四十条规定的措施；\n（二）增设应急供应网点；\n（三）组织进行粮食加工、运输和供应；\n（四）征用粮食、仓储设施、场地、交通工具以及保障粮食供应的其他物资；\n（五）其他必要措施。").literalModel
    "第 50 条第 1 款列举的五项粮食应急处置措施。"
    "覆盖第 50 条第 1 款全部五项子目原文。"
    [.art50p1Item1, .art50p1Item2, .art50p1Item3, .art50p1Item4, .art50p1Item5]
@[legal_model] def art50p1ItemsMap : LegalModel.EnumerationMapping art50p1ItemsModel :=
  art50p1ItemsModel.mapAtoms [
    ("（一）本法第四十条规定的措施；", .art50p1Item1),
    ("（二）增设应急供应网点；", .art50p1Item2),
    ("（三）组织进行粮食加工、运输和供应；", .art50p1Item3),
    ("（四）征用粮食、仓储设施、场地、交通工具以及保障粮食供应的其他物资；", .art50p1Item4),
    ("（五）其他必要措施。", .art50p1Item5)]

@[legal_model] def art50p2Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 50 "2" "必要时，国务院可以依照《中华人民共和国价格法》的规定采取相应措施。").literalModel
    "必要时，国务院可以依照价格法规定采取相应措施。"
    "仅核对第 50 条第 2 款。"
    [.art50p2StateCouncilPrice]
@[legal_model] def art50p2Map : LegalModel.EnumerationMapping art50p2Model :=
  art50p2Model.mapSingleExplicit "必要时，国务院可以依照《中华人民共和国价格法》的规定采取相应措施" [.art50p2StateCouncilPrice]
@[norm_projection] def art50p2Projection : LegalModel.EnumerationProjection art50p2Model :=
  art50p2Map.statement .authority "国务院"
    (decode := art50p2Map.decodeExact
      "依照《中华人民共和国价格法》的规定采取相应措施"
      "必要时，国务院可以依照《中华人民共和国价格法》的规定采取相应措施")
    (prerequisites := ["必要时"])
    (proceduralTiming := some "必要时")

@[legal_model] def art50p3Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 50 "3" "出现粮食应急状态时，有关单位和个人应当服从县级以上人民政府的统一指挥和调度，配合采取应急处置措施，协助维护粮食市场秩序。").literalModel
    "出现粮食应急状态时，有关单位和个人应当服从统一指挥调度、配合处置并协助维护市场秩序。"
    "仅核对第 50 条第 3 款。"
    [.art50p3PublicCooperation]
@[legal_model] def art50p3Map : LegalModel.EnumerationMapping art50p3Model :=
  art50p3Model.mapSingleExplicit "出现粮食应急状态时，有关单位和个人应当服从县级以上人民政府的统一指挥和调度，配合采取应急处置措施，协助维护粮食市场秩序"
  [.art50p3PublicCooperation]
@[norm_projection] def art50p3Projection : LegalModel.EnumerationProjection art50p3Model :=
  art50p3Map.statement .duty "有关单位和个人"
    (decode := art50p3Map.decodeExact
      "服从县级以上人民政府的统一指挥和调度，配合采取应急处置措施，协助维护粮食市场秩序"
      "出现粮食应急状态时，有关单位和个人应当服从县级以上人民政府的统一指挥和调度，配合采取应急处置措施，协助维护粮食市场秩序")
    (prerequisites := ["出现粮食应急状态"])
    (proceduralTiming := some "出现粮食应急状态时")

@[legal_model] def art50p4Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 50 "4" "因执行粮食应急处置措施给他人造成损失的，县级以上人民政府应当按照规定予以公平、合理补偿。").literalModel
    "因执行粮食应急处置措施给他人造成损失的，县级以上人民政府应当按照规定予以公平、合理补偿。"
    "仅核对第 50 条第 4 款。"
    [.art50p4Compensation]
@[legal_model] def art50p4Map : LegalModel.EnumerationMapping art50p4Model :=
  art50p4Model.mapSingleExplicit "因执行粮食应急处置措施给他人造成损失的，县级以上人民政府应当按照规定予以公平、合理补偿" [.art50p4Compensation]
@[norm_projection] def art50p4Projection : LegalModel.EnumerationProjection art50p4Model :=
  art50p4Map.statement .duty "县级以上人民政府"
    (decode := art50p4Map.decodeExact
      "按照规定予以公平、合理补偿"
      "因执行粮食应急处置措施给他人造成损失的，县级以上人民政府应当按照规定予以公平、合理补偿")
    (prerequisites := ["因执行粮食应急处置措施给他人造成损失"])
    (proceduralTiming := some "造成损失后")

@[legal_model] def art51p1Model : LegalModel (List SupplyClause) :=
  recovery.reading.source.literalModel
    "粮食应急状态消除后，县级以上人民政府应当及时终止实施应急处置措施，并恢复应对粮食应急状态的能力。"
    "仅核对第 51 条第 1 款。"
    [.art51p1TerminateRecover]
@[legal_model] def art51p1Map : LegalModel.EnumerationMapping art51p1Model :=
  art51p1Model.mapSingleExplicit "粮食应急状态消除后，县级以上人民政府应当及时终止实施应急处置措施，并恢复应对粮食应急状态的能力" [.art51p1TerminateRecover]
@[norm_projection] def art51p1Projection : LegalModel.EnumerationProjection art51p1Model :=
  art51p1Map.statement .duty "县级以上人民政府"
    (decode := art51p1Map.decodeExact
      "及时终止实施应急处置措施，并恢复应对粮食应急状态的能力"
      "粮食应急状态消除后，县级以上人民政府应当及时终止实施应急处置措施，并恢复应对粮食应急状态的能力")
    (prerequisites := ["粮食应急状态消除后"])
    (proceduralTiming := some "粮食应急状态消除后")

@[legal_model] def art67p1Model : LegalModel (List SupplyClause) :=
  referral.reading.source.literalModel
    "违反本法规定，承储政府粮食储备的企业或者其他组织有法定情形之一的，依照有关行政法规的规定处罚。"
    "仅核对第 67 条第 1 款统领句。"
    [.art67p1KeeperPenalty]
@[legal_model] def art67p1Map : LegalModel.EnumerationMapping art67p1Model :=
  art67p1Model.mapSingleExplicit "违反本法规定，承储政府粮食储备的企业或者其他组织有下列行为之一的，依照有关行政法规的规定处罚：" [.art67p1KeeperPenalty]
@[norm_projection] def art67p1Projection : LegalModel.EnumerationProjection art67p1Model :=
  art67p1Map.statement .penalty "承储政府粮食储备的企业或者其他组织"
    (decode := art67p1Map.decodeExact
      "依照有关行政法规的规定处罚"
      "违反本法规定，承储政府粮食储备的企业或者其他组织有下列行为之一的，依照有关行政法规的规定处罚：")
    (prerequisites := [
      "违反本法规定",
      "有拒不执行或者违反政府粮食储备的收购、销售、轮换、动用等规定，未对政府粮食储备的收购、销售、轮换、动用等进行全过程记录，未按照规定保障政府粮食储备数量、质量安全行为之一"])

@[legal_model] def art67p1ItemsModel : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 67 "1" "（一）拒不执行或者违反政府粮食储备的收购、销售、轮换、动用等规定；\n（二）未对政府粮食储备的收购、销售、轮换、动用等进行全过程记录；\n（三）未按照规定保障政府粮食储备数量、质量安全。").literalModel
    "第 67 条第 1 款列举的三项承储违规情形。"
    "覆盖第 67 条第 1 款全部三项子目原文。"
    [.art67p1Item1, .art67p1Item2, .art67p1Item3]
@[legal_model] def art67p1ItemsMap : LegalModel.EnumerationMapping art67p1ItemsModel :=
  art67p1ItemsModel.mapAtoms [
    ("（一）拒不执行或者违反政府粮食储备的收购、销售、轮换、动用等规定；", .art67p1Item1),
    ("（二）未对政府粮食储备的收购、销售、轮换、动用等进行全过程记录；", .art67p1Item2),
    ("（三）未按照规定保障政府粮食储备数量、质量安全。", .art67p1Item3)]

@[legal_model] def art67p2Model : LegalModel (List SupplyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ 67 "2" "从事粮食收购、储存、加工、销售的经营者以及饲料、工业用粮企业未按照规定建立粮食经营台账，或者报送粮食基本数据和有关情况的，依照前款规定处罚。").literalModel
    "粮食经营者及饲料、工业用粮企业未按规定建台账或报送数据的，依照前款规定处罚。"
    "仅核对第 67 条第 2 款。"
    [.art67p2OperatorPenalty]
@[legal_model] def art67p2Map : LegalModel.EnumerationMapping art67p2Model :=
  art67p2Model.mapSingleExplicit "从事粮食收购、储存、加工、销售的经营者以及饲料、工业用粮企业未按照规定建立粮食经营台账，或者报送粮食基本数据和有关情况的，依照前款规定处罚"
  [.art67p2OperatorPenalty]
@[norm_projection] def art67p2Projection : LegalModel.EnumerationProjection art67p2Model :=
  art67p2Map.statement .penalty "从事粮食收购、储存、加工、销售的经营者以及饲料、工业用粮企业"
    (decode := art67p2Map.decodeExact
      "依照前款规定处罚"
      "从事粮食收购、储存、加工、销售的经营者以及饲料、工业用粮企业未按照规定建立粮食经营台账，或者报送粮食基本数据和有关情况的，依照前款规定处罚")
    (prerequisites := ["未按照规定建立粮食经营台账，或者报送粮食基本数据和有关情况"])

end CnLaw.Semantics.FoodSecurity.Supply
