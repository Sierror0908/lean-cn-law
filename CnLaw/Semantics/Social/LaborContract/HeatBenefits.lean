import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
《防暑降温措施管理办法》（安监总安健〔2012〕89号，2012-06-29 印发）
第三、十一、十七、二十四条。仅处理已确认适用本办法的同一劳动者、工作场所和作业期间。
原文 https://www.bjdch.gov.cn/zwgk/tzgg/202208/t20220802_3000518.html
-/
namespace CnLaw.Semantics.HeatBenefits
open CnLaw CnLaw.Organization

@[legal_source] def art11p1 : LawSource.SourceText where
  provision := ⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 11, "1"⟩
  quotation := "用人单位应当为高温作业、高温天气作业的劳动者供给足够的、符合卫生标准的防暑降温饮料及必需的药品。"

@[legal_source] def art17p2 : LawSource.SourceText where
  provision := ⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 17, "2"⟩
  quotation := "用人单位安排劳动者在35℃以上高温天气从事室外露天作业以及不能采取有效措施将工作场所温度降低到33℃以下的，应当向劳动者发放高温津贴，并纳入工资总额。高温津贴标准由省级人力资源社会保障行政部门会同有关部门制定，并根据社会经济发展状况适时调整。"

/-- 两项均须按实际岗位认定，不能由气象公告或普通温度计读数推断。 -/
@[legal_model] def hotWork : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 3, "1"⟩,
       "高温作业是指有高气温、或有强烈的热辐射、或伴有高气湿(相对湿度≥80%RH)相结合的异常作业条件、湿球黑球温度指数(WBGT指数)超过规定限值的作业。"⟩
     methods := [.literal]
     conclusion := "异常作业条件与湿球黑球温度指数超过适用限值共同构成高温作业。"
     scopeNote := "异常条件整体认定，测量方法与职业接触限值依第三条第四款另核。"
     externalFacts := ["异常作业条件", "按适用标准核验的 WBGT 指数超限事实"] },
   FactStatus.and⟩

/-- 只输入符合第三条第二款的公开日最高气温，单位为十分之一摄氏度。 -/
@[legal_model] def weather : LegalModel (Option Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 3, "2"⟩,
       "高温天气是指地市级以上气象主管部门所属气象台站向公众发布的日最高气温35℃以上的天气。"⟩
     methods := [.literal, .systematic]
     conclusion := "按第二十四条，日最高气温恰达35℃即属高温天气。"
     scopeNote := "台站资格、发布日期与内容未核实则传 none。"
     externalFacts := ["地市级以上气象主管部门所属气象台站向公众发布的日最高气温"] },
   fun t => match t with
     | none => .undetermined
     | some x => if 350 ≤ x then .established else .negated⟩

@[legal_model] def weatherWork : LegalModel (Option Int → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 3, "3"⟩,
       "高温天气作业是指用人单位在高温天气期间安排劳动者在高温自然气象环境下进行的作业。"⟩
     methods := [.literal]
     conclusion := "高温天气期间由单位安排在高温自然气象环境下作业，属于高温天气作业。"
     scopeNote := "不移入第十七条的室外露天条件。"
     externalFacts := ["公告气温", "单位安排在高温自然气象环境下作业的事实"] },
   fun t natural => (weather.expected t).and natural⟩

/-- 已核定采取有效措施所能达到的最低场所温度时，换算能否降至目标。
未核定最低值时仍可直接提交能否降温的认定，不要求存在最低值。 -/
@[legal_model] def canCoolAtBest : LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 24, "1"⟩,
       "本办法所称\"以上\"摄氏度(℃)含本数，\"以下\"摄氏度(℃)不含本数。"⟩
     methods := [.systematic, .literal]
     conclusion := "第十七条第二款的33℃以下严格排除33℃。"
     scopeNote := "仅供有能力评估结果时换算，输入单位为十分之一摄氏度。"
     externalFacts := ["单位采取有效措施可达到的最低温度，单次实测不足以认定"] },
   fun x => if x < 330 then .established else .negated⟩

@[legal_model] def postAllowance : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 17, "1"⟩,
       "劳动者从事高温作业的，依法享受岗位津贴。"⟩
     methods := [.literal]
     conclusion := "从事高温作业的劳动者依法享受岗位津贴。"
     scopeNote := "仅核本款依据，不计算金额。"
     externalFacts := ["第三条第一款的高温作业认定"] }, fun hot => hot⟩

/-- 第十七条第二款中气温前提的作用范围与“以及”的连接方式。 -/
@[legal_model, legal_non_action] inductive Reading where
  | separate
  | sharedWeather
  | cumulative
  deriving DecidableEq, Repr

@[legal_model] def readings : LegalModel (List Reading) :=
  ⟨{ source := art17p2
     methods := [.literal, .systematic]
     conclusion := "对照并列、共用高温天气前提、条件累积三种解释。"
     scopeNote := "同一句的待核解释，未声称穷尽所有读法。" },
   [.separate, .sharedWeather, .cumulative]⟩

@[legal_model] def readingTerms : LegalModel.EnumerationMapping readings :=
  { entries := [("在35℃以上高温天气从事室外露天作业以及",
      [.separate, .sharedWeather, .cumulative])] }

/-- 三种读法的输出均表示发放高温津贴并纳入工资总额这一组义务。
canCool 指单位能采取有效措施将该劳动者工作场所温度降至严格低于33℃。 -/
@[legal_model] def allowance :
    LegalModel (Reading → Option Int → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art17p2
     methods := [.systematic, .literal]
     conclusion := "并列读法允许两条路径独立成立。共用天气前提时，先核高温天气，再核露天安排或降温能力。累积读法要求两项同时满足。"
     scopeNote := "三种读法均待复核。场所路径不附加室内条件。省级标准和适用范围另核。"
     externalFacts := ["公告气温", "单位安排室外露天作业", "单位有效降温能力"] },
   fun reading t outdoor canCool =>
     let hot := weather.expected t
     match reading with
     | .separate => (hot.and outdoor).or canCool.not
     | .sharedWeather => hot.and (outdoor.or canCool.not)
     | .cumulative => (hot.and outdoor).and canCool.not⟩

/-- 适用范围由外部核实。气象、露天安排与降温能力均可保留未知。 -/
@[legal_model] structure WorkFacts where
  covered : FactStatus
  published : Option Int
  outdoor : FactStatus
  canCool : FactStatus

/-- 候选只记录能否肯定该款义务。未能肯定时仍须回看三值结果。 -/
@[legal_model] def payCandidate (reading : Reading) : Interpretation.Candidate WorkFacts where
  id := match reading with
    | .separate => "heat.art17.alternatives"
    | .sharedWeather => "heat.art17.sharedWeather"
    | .cumulative => "heat.art17.cumulative"
  provisionId := "heat_prevention_measures#17.2"
  methods := match reading with
    | .cumulative => [.literal]
    | _ => [.systematic, .literal]
  basis := {
    kind := .adminNormative
    sourceTitle := "防暑降温措施管理办法"
    documentNumber := "安监总安健〔2012〕89号"
    effectiveDate := some 20120629
    scopeNote := match reading with
      | .separate => "两项并列，只有露天作业路径以高温天气为前提。"
      | .sharedWeather => "高温天气是共同前提，露天作业或不能有效降温满足其一。"
      | .cumulative => "将以及理解为条件累积，限于文义对照，不据此拒付。"
  }
  status := .unverified
  applies := fun f => f.covered = .established
  holds := fun f => allowance.expected reading f.published f.outdoor f.canCool = .established

@[legal_model] def candidateRule : LegalModel (Reading → Interpretation.Candidate WorkFacts) :=
  ⟨{ source := art17p2
     methods := [.systematic, .literal]
     conclusion := "并列、共用天气前提和累积三种候选均待核。"
     scopeNote := "候选状态未表示任何读法已获有权确认。" }, payCandidate⟩

@[legal_model] def supplyDue : LegalModel (FactStatus → Option Int → FactStatus → FactStatus) :=
  ⟨{ source := art11p1
     methods := [.literal, .systematic]
     conclusion := "高温作业或高温天气作业均要求供给足量合规饮料及必需药品。"
     scopeNote := "不以任何津贴的认定或支付为前提。"
     externalFacts := ["高温作业认定", "公告气温", "单位安排在高温自然气象环境下作业"] },
   fun hot t natural => hot.or (weatherWork.expected t natural)⟩

/-- 核查实物缺项，是否负有供给义务由 supplyDue 另判。药品项指全部必需药品已供给。 -/
@[legal_model] def missingSupplies : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art11p1
     methods := [.literal]
     conclusion := "饮料数量不足、不符合卫生标准或缺少必需药品，任一项即构成供给不足。"
     scopeNote := "仅核实物，不因另发津贴改变结论。"
     externalFacts := ["饮料足量", "饮料符合卫生标准", "必需药品供给"] },
   fun enough sanitary medicine => (enough.and (sanitary.and medicine)).not⟩

@[legal_model] def supplyBreach :
    LegalModel (FactStatus → Option Int → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art11p1
     methods := [.literal, .systematic]
     conclusion := "供给义务成立且实物有缺项时，认定未按本款供给。"
     scopeNote := "义务待查时，即使已经确认缺项，也不能直接认定违反本款。"
     externalFacts := ["高温作业认定、公告气温及自然环境下作业安排", "饮料数量、卫生标准和药品供给"] },
   fun hot t natural q h m => (supplyDue.expected hot t natural).and (missingSupplies.expected q h m)⟩

@[legal_model] def prohibitions : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 11, "2"⟩,
       "不得以发放钱物替代提供防暑降温饮料。防暑降温饮料不得充抵高温津贴。"⟩
     methods := [.literal]
     conclusion := "钱物替代饮料与饮料充抵高温津贴分别违反两项禁令。"
     scopeNote := "直接核查替代、充抵行为。并发钱物或同时提供饮料本身不足以认定。"
     externalFacts := ["已查明以钱物替代饮料的事实状态", "以饮料充抵高温津贴的事实状态"] },
   fun substitution offset => (substitution, offset)⟩

@[legal_auxiliary "三值析取的成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值取反的成立条件"]
private theorem denied (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

theorem published_iff (t : Option Int) :
    (weather.expected t = .established ↔ ∃ x, t = some x ∧ 350 ≤ x) ∧
    (weather.expected t = .undetermined ↔ t = none) := by
  cases t with
  | none => simp [weather]
  | some x => by_cases h : 350 ≤ x <;> simp [weather, h]

theorem post_iff (abnormal exceeded : FactStatus) :
    postAllowance.expected (hotWork.expected abnormal exceeded) = .established ↔
      abnormal = .established ∧ exceeded = .established :=
  FactStatus.and_eq_established_iff _ _

theorem separate_iff (t : Option Int) (outdoor canCool : FactStatus) :
    allowance.expected .separate t outdoor canCool = .established ↔
      ((∃ x, t = some x ∧ 350 ≤ x) ∧ outdoor = .established) ∨ canCool = .negated := by
  simp only [allowance, either, FactStatus.and_eq_established_iff, (published_iff t).1, denied]

theorem shared_weather_iff (t : Option Int) (outdoor canCool : FactStatus) :
    allowance.expected .sharedWeather t outdoor canCool = .established ↔
      (∃ x, t = some x ∧ 350 ≤ x) ∧ (outdoor = .established ∨ canCool = .negated) := by
  simp only [allowance, either, FactStatus.and_eq_established_iff, (published_iff t).1, denied]

/-- 分别保留明确未达天气门槛和气温待核时的差别。 -/
theorem weather_scope_difference (t : Option Int) (outdoor canCool : FactStatus) :
    allowance.expected .separate t outdoor canCool ≠
      allowance.expected .sharedWeather t outdoor canCool ↔
      (weather.expected t = .negated ∧ canCool ≠ .established) ∨
      (weather.expected t = .undetermined ∧ canCool = .negated) := by
  simp only [allowance]
  cases weather.expected t <;> cases outdoor <;> cases canCool <;> decide

theorem cooling_boundary (t : Option Int) (best : Int) :
    allowance.expected .separate t .negated (canCoolAtBest.expected best) = .established ↔
      330 ≤ best := by
  rw [separate_iff]
  by_cases h : best < 330 <;> simp [canCoolAtBest, h] <;> omega

/-- 无论气象资料是否齐全，只要露天路径已排除，能力待查就不能拒付或认定应付。 -/
theorem pending_cooling (t : Option Int) :
    allowance.expected .separate t .negated .undetermined = .undetermined := by
  change ((weather.expected t).and .negated).or .undetermined = _
  cases weather.expected t <;> rfl

theorem readings_differ_iff (t : Option Int) (outdoor canCool : FactStatus) :
    allowance.expected .separate t outdoor canCool ≠ allowance.expected .cumulative t outdoor canCool ↔
      (weather.expected t).and outdoor ≠ canCool.not := by
  simp only [allowance]
  cases (weather.expected t).and outdoor <;> cases canCool <;> decide

theorem opposite_results_iff (t : Option Int) (outdoor canCool : FactStatus) :
    let exposed := (weather.expected t).and outdoor
    allowance.expected .separate t outdoor canCool = .established ∧
      allowance.expected .cumulative t outdoor canCool = .negated ↔
      (exposed = .established ∧ canCool = .established) ∨
      (exposed = .negated ∧ canCool = .negated) := by
  simp only [allowance]
  cases (weather.expected t).and outdoor <;> cases canCool <;> decide

/-- 对同一适用对象，累积读法肯定的义务在并列读法下也成立，反向并不总成立。 -/
theorem cumulative_implies_separate (f : WorkFacts)
    (h : (payCandidate .cumulative).holds f) : (payCandidate .separate).holds f := by
  change ((weather.expected f.published).and f.outdoor).and f.canCool.not = .established at h
  change ((weather.expected f.published).and f.outdoor).or f.canCool.not = .established
  exact (either _ _).mpr (.inl ((FactStatus.and_eq_established_iff _ _).mp h).1)

theorem candidate_chain (f : WorkFacts) :
    ((payCandidate .cumulative).holds f → (payCandidate .sharedWeather).holds f) ∧
    ((payCandidate .sharedWeather).holds f → (payCandidate .separate).holds f) := by
  simp only [payCandidate, allowance, either, FactStatus.and_eq_established_iff, denied]
  constructor
  · rintro ⟨⟨hw, ho⟩, _⟩
    exact ⟨hw, .inl ho⟩
  · rintro ⟨hw, ho | hc⟩
    · exact .inl ⟨hw, ho⟩
    · exact .inr hc

theorem all_candidates_unverified (r : Reading) :
    r ∈ readings.expected ∧ (candidateRule.expected r).status = .unverified := by
  cases r <;> decide

theorem supplies_iff (abnormal exceeded natural : FactStatus) (t : Option Int) :
    supplyDue.expected (hotWork.expected abnormal exceeded) t natural = .established ↔
      (abnormal = .established ∧ exceeded = .established) ∨
      ((∃ x, t = some x ∧ 350 ≤ x) ∧ natural = .established) := by
  simp only [supplyDue, weatherWork, hotWork, either, FactStatus.and_eq_established_iff,
    (published_iff t).1]

theorem shortage_iff (q h m : FactStatus) :
    missingSupplies.expected q h m = .established ↔
      q = .negated ∨ h = .negated ∨ m = .negated := by
  cases q <;> cases h <;> cases m <;> decide

/-- 已确定应供给且实物不足时，即使两项替代行为都未发生，仍有独立的供给问题。 -/
theorem supply_breach_iff (hot natural q h m : FactStatus) (t : Option Int) :
    supplyBreach.expected hot t natural q h m = .established ↔
      (hot = .established ∨ ((∃ x, t = some x ∧ 350 ≤ x) ∧ natural = .established)) ∧
      (q = .negated ∨ h = .negated ∨ m = .negated) := by
  simp only [supplyBreach, FactStatus.and_eq_established_iff, shortage_iff, supplyDue, weatherWork,
    either, (published_iff t).1]

theorem unresolved_shortage (hot natural q h m : FactStatus) (t : Option Int)
    (pending : supplyDue.expected hot t natural = .undetermined)
    (short : missingSupplies.expected q h m = .established) :
    supplyBreach.expected hot t natural q h m = .undetermined := by
  simp only [supplyBreach, pending, short, FactStatus.and_established]

theorem prohibitions_substitution (substitution offset : FactStatus) :
    (prohibitions.expected substitution offset).1 = substitution := rfl

theorem prohibitions_offset (substitution offset : FactStatus) :
    (prohibitions.expected substitution offset).2 = offset := rfl

-- 第十一条第二款。只替代、只充抵，以及另一项事实待核。
example : prohibitions.expected .established .negated = (.established, .negated) := by decide
example : prohibitions.expected .negated .established = (.negated, .established) := by decide
example : prohibitions.expected .established .undetermined = (.established, .undetermined) := by decide
example : prohibitions.expected .undetermined .established = (.undetermined, .established) := by decide

example : supplyBreach.expected .established none .negated .established .established .negated =
    .established ∧ prohibitions.expected .negated .negated = (.negated, .negated) := by decide
example : (candidateRule.expected .sharedWeather).status = .unverified ∧
    allowance.expected .sharedWeather (some 349) .negated .negated = .negated ∧
    allowance.expected .sharedWeather none .negated .negated = .undetermined ∧
    allowance.expected .sharedWeather (some 350) .negated .negated = .established := by decide
example : (candidateRule.expected .separate).status = .unverified ∧
    (candidateRule.expected .cumulative).status = .unverified ∧
    allowance.expected .separate (some 350) .established .established = .established ∧
    allowance.expected .cumulative (some 350) .established .established = .negated := by decide
example : allowance.expected .separate (some 349) .negated (canCoolAtBest.expected 330) = .established ∧
    allowance.expected .separate (some 349) .negated (canCoolAtBest.expected 329) = .negated := by decide
example : allowance.expected .separate none .established .established = .undetermined ∧
    allowance.expected .separate none .established .negated = .established := by decide
example : supplyDue.expected .negated (some 350) .established = .established ∧
    postAllowance.expected .negated = .negated ∧
    allowance.expected .separate (some 350) .negated .established = .negated := by decide
example : missingSupplies.expected .established .established .undetermined = .undetermined ∧
    missingSupplies.expected .established .negated .undetermined = .established := by decide

/-- 第十七条第二款。公开候选须使用所选读法的原始事实，适用范围另核。 -/
theorem candidate_expected (r : Reading) (f : WorkFacts) :
    ((candidateRule.expected r).holds f ↔
      allowance.expected r f.published f.outdoor f.canCool = .established) ∧
    ((candidateRule.expected r).applies f ↔ f.covered = .established) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem public_candidate_chain (f : WorkFacts) :
    ((candidateRule.expected .cumulative).holds f →
      (candidateRule.expected .sharedWeather).holds f) ∧
    ((candidateRule.expected .sharedWeather).holds f →
      (candidateRule.expected .separate).holds f) :=
  candidate_chain f

/-- 第十一条第一款。已排除高温作业且确认自然环境作业安排时，缺少气象公告
仍需核查供给义务。即便已知实物有缺，也不能据此直接确认或排除违反。 -/
theorem missing_report (hot natural q h m : FactStatus)
    (excluded : hot = .negated) (assigned : natural = .established) :
    supplyDue.expected hot none natural = .undetermined ∧
    (missingSupplies.expected q h m = .established →
      supplyBreach.expected hot none natural q h m = .undetermined) := by
  subst hot
  subst natural
  exact ⟨rfl, unresolved_shortage .negated .established q h m none rfl⟩

end CnLaw.Semantics.HeatBenefits
