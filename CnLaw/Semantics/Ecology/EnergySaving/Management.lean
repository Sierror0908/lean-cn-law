import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国节约能源法》项目建设与重点用能单位管理
2018-10-26 第二次修正并施行。第15、68条查同一固定资产投资项目，
第27、52、53、55、82条查同一用能单位。未核实或相互冲突的单项证据记为未定。
https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673623.shtml
另列国家发展改革委第31号令第3条的程序限制（2025-09-01 起）。
https://zfxxgk.ndrc.gov.cn/web/iteminfo.jsp?id=20529
-/

namespace CnLaw.Semantics.EnergySaving.Management
open CnLaw CnLaw.Organization

/-- 分别查建设单位开工、建成后投产使用、法定审批机关批准建设的禁令。 -/
@[legal_model] structure Bars where
  start : FactStatus
  operate : FactStatus
  approve : FactStatus
  deriving DecidableEq

@[legal_model] def standards : LegalModel (FactStatus → FactStatus → FactStatus → Bars) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 15, "1"⟩,
       "不符合强制性节能标准的项目，建设单位不得开工建设；已经建成的，不得投入生产、使用。政府投资项目不符合强制性节能标准的，依法负责项目审批的机关不得批准建设。"⟩
     methods := [.literal]
     conclusion := "不达标贯穿三个禁令，建成限定投用，政府投资限定审批。"
     scopeNote := "开工项查开工时应遵守的规则。否定某项不授予许可。"
     externalFacts := ["强制性节能标准不符合、已建成、政府投资。"] },
   fun fails built gov => ⟨fails, fails.and built, fails.and gov⟩⟩

theorem standards_stages (b g : FactStatus) :
    standards.expected .established b g = ⟨.established, b, g⟩ ∧
    standards.expected .negated b g = ⟨.negated, .negated, .negated⟩ := by
  cases b <;> cases g <;> decide

/-- 依办法第2条核定适用范围后，分别返回开工及建成投用的程序禁令。 -/
@[legal_model] def review : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "ndrc-order-31-2025" "固定资产投资项目节能审查和碳排放评价办法",
       "2025-09-01", 3, "1"⟩,
       "未按本办法规定进行节能审查，或节能审查未通过的项目，建设单位不得开工建设，已经建成的不得投入生产、使用。"⟩
     supporting := [⟨⟨⟨.pending "ndrc-order-31-2025" "固定资产投资项目节能审查和碳排放评价办法",
       "2025-09-01", 8, "2"⟩,
       "相关项目应按照相关节能标准、规范建设，节能审查机关对项目不再单独进行节能审查，不再出具节能审查意见。"⟩,
       .companionNorm, "不单独审查不等于违反审查要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "应审而未按规定审或审查未通过均触发。无需该审查却有未通过记录时保留冲突。"
     scopeNote := "只核本次应否审查与程序禁令，不判整改后恢复。"
     externalFacts := ["是否须审、未按规定审查、审查未通过、建成。"] },
   fun required omitted failed built =>
     if required = .negated ∧ (omitted = .established ∨ failed = .established) then
       (.undetermined, .undetermined)
     else
       let barred := required.and (omitted.or failed)
       (barred, barred.and built)⟩

theorem review_alternatives (b x : FactStatus) :
    review.expected .established .established x b = (.established, b) ∧
    review.expected .established x .established b = (.established, b) ∧
    review.expected .negated .negated .negated b = (.negated, .negated) ∧
    review.expected .negated x .established b = (.undetermined, .undetermined) := by
  cases b <;> cases x <;> decide

/-- 合成对照。技术标准达标仍可能违反审查程序。 -/
theorem distinct_grounds (g : FactStatus) :
    (standards.expected .negated .established g).operate = .negated ∧
    (review.expected .established .established .negated .established).2 = .established := by
  cases g <;> decide

/-- 首项为停建或停产停用并限期改造的触发条件，次项为报请关闭条件。 -/
@[legal_model] def enforcement : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 68, "2"⟩,
       "固定资产投资项目建设单位开工建设不符合强制性节能标准的项目或者将该项目投入生产、使用的，由管理节能工作的部门责令停止建设或者停止生产、使用，限期改造；不能改造或者逾期不改造的生产性项目，由管理节能工作的部门报请本级人民政府按照国务院规定的权限责令关闭。"⟩
     supporting := [⟨standards.reading.source, .relatedProvision, "沿用强制性标准事实。"⟩]
     methods := [.literal, .systematic]
     conclusion := "开工或投用任一即可。报请另须生产性且不能改造或逾期不改造。"
     scopeNote := "仅核节能主管部门的启动条件，不认定政府已决定关闭。"
     externalFacts := ["行为时不达标、建设单位已开工、已投产或使用、生产性、不能改造、经限改逾期未改造。"] },
   fun fails started used productive impossible overdue =>
     let trigger := fails.and (started.or used)
     (trigger, trigger.and (productive.and (impossible.or overdue)))⟩

theorem referral_iff (f s u p i d : FactStatus) :
    (enforcement.expected f s u p i d).2 = .established ↔
      f = .established ∧ (s = .established ∨ u = .established) ∧
      p = .established ∧ (i = .established ∨ d = .established) := by
  have alt (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  change (f.and (s.or u)).and (p.and (i.or d)) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff, alt, and_assoc]

theorem nonproductive (u i d : FactStatus) :
    enforcement.expected .established .established u .negated i d =
      (.established, .negated) := by
  cases u <;> cases i <;> cases d <;> decide

/-- 第27条第2款。两项制度、按能源类别计量和统计、数据质量分别取证。 -/
@[legal_model] structure Records where
  consumptionSystem : FactStatus
  analysisSystem : FactStatus
  meteredByKind : FactStatus
  countedByKind : FactStatus
  truthful : FactStatus
  complete : FactStatus

@[legal_model] def recordsDuty : LegalModel (Records → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 27, "2"⟩,
       "用能单位应当建立能源消费统计和能源利用状况分析制度，对各类能源的消费实行分类计量和统计，并确保能源消费统计数据真实、完整。"⟩
     methods := [.literal]
     conclusion := "制度、分类记录和数据质量均须满足，真实不能替代完整。"
     scopeNote := "适用于用能单位，不以重点身份为前提，不判断器具检定。" },
   fun r => .all [r.consumptionSystem, r.analysisSystem, r.meteredByKind,
     r.countedByKind, r.truthful, r.complete]⟩

theorem records_iff (r : Records) :
    recordsDuty.expected r = .established ↔
    r.consumptionSystem = .established ∧ r.analysisSystem = .established ∧
    r.meteredByKind = .established ∧ r.countedByKind = .established ∧
    r.truthful = .established ∧ r.complete = .established := by
  simp [recordsDuty, FactStatus.all_eq_established_iff]

/-- 年综合能源消费总量为分子除以正分母，单位为吨标准煤。缺证传 none。 -/
@[legal_model] structure UnitFacts where
  annual : Option (Nat × {d : Nat // 0 < d})
  /-- 国务院有关部门指定。 -/
  central : FactStatus
  /-- 省、自治区、直辖市人民政府管理节能工作的部门指定。 -/
  provincial : FactStatus

@[legal_model] def automatic : LegalModel (Nat → {d : Nat // 0 < d} → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 52, "2.1"⟩,
       "（一）年综合能源消费总量一万吨标准煤以上的用能单位；"⟩
     methods := [.literal]
     conclusion := "以上含本数，一万吨起无需指定。"
     scopeNote := "仅核第1项。分子同门槛乘正分母比较。" },
   fun n d => decide (10000 * d.val ≤ n)⟩

@[legal_model] def keyUnit : LegalModel (UnitFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 52, "2.2"⟩,
       "（二）国务院有关部门或者省、自治区、直辖市人民政府管理节能工作的部门指定的年综合能源消费总量五千吨以上不满一万吨标准煤的用能单位。"⟩
     supporting := [⟨automatic.reading.source, .relatedProvision, "第1项先覆盖一万吨以上。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以上含五千，不满排除一万。中间区间任一路有权指定即可。"
     scopeNote := "仅对用能单位核身份。指定事实独立于能耗，不能突破最低线。"
     externalFacts := ["同一年度总量及两类部门的有效指定证据。"] },
   fun u => match u.annual with
     | none => .undetermined
     | some (n,d) =>
       if automatic.expected n d then .established
       else if n < 5000 * d.val then .negated
       else u.central.or u.provincial⟩

theorem key_bands (n : Nat) (d : {d : Nat // 0 < d}) (c p : FactStatus) :
    let k := keyUnit.expected ⟨some (n,d), c, p⟩
    (n < 5000 * d.val → k = .negated) ∧
    (5000 * d.val ≤ n → n < 10000 * d.val → k = c.or p) ∧
    (10000 * d.val ≤ n → k = .established) := by
  simp [keyUnit, automatic]
  split <;> try split
  all_goals grind

theorem key_edges (c p : FactStatus) :
    let k := fun n => keyUnit.expected ⟨some (n, ⟨1, by decide⟩), c, p⟩
    k 4999 = .negated ∧ k 5000 = c.or p ∧ k 5001 = c.or p ∧
    k 9999 = c.or p ∧ k 10000 = .established ∧ k 10001 = .established := by
  cases c <;> cases p <;> decide

theorem designated (n : Nat) (h : 5000 ≤ n) (l : n < 10000) (c p : FactStatus) :
    keyUnit.expected ⟨some (n, ⟨1, by decide⟩), c, p⟩ = .established ↔
    c = .established ∨ p = .established := by
  rw [(key_bands n ⟨1, by decide⟩ c p).2.1 (by simpa) (by simpa)]
  cases c <;> cases p <;> decide

/-- 同一报送年度，分别核实是否在该年度向节能主管部门报送、所报是否覆盖上年度。
未报送时第二项无从核实，不妨碍判定未履行。 -/
@[legal_model] def annualReport : LegalModel (UnitFacts → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 53, "1"⟩,
       "重点用能单位应当每年向管理节能工作的部门报送上年度的能源利用状况报告。"⟩
     supporting := [⟨keyUnit.reading.source, .relatedProvision, "依第52条两项核定重点身份。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按年查报送对象和报告所属年度，两项同时满足才符合本句。"
     scopeNote := "仅在重点身份成立时评价履行。年度尚未结束且仍可报送时，尚未报送传未定。"
     externalFacts := ["年度内向法定部门报送、报告针对上一年度。"] },
   fun u filed prior => if keyUnit.expected u = .established then filed.and prior else .undetermined⟩

theorem annual_iff (u : UnitFacts) (f y : FactStatus) :
    annualReport.expected u f y = .established ↔
    keyUnit.expected u = .established ∧ f = .established ∧ y = .established := by
  by_cases h : keyUnit.expected u = .established <;> simp [annualReport, h, FactStatus.and_eq_established_iff]

/-- 对同一负责人逐项查资格与聘任，备案按两类收件部门分别核实。 -/
@[legal_model] structure Staffing where
  post : FactStatus
  expertise : FactStatus
  experience : FactStatus
  intermediateOrHigher : FactStatus
  appointed : FactStatus
  filedEnergy : FactStatus
  filedRelated : FactStatus

@[legal_model] def staffingDuty : LegalModel (UnitFacts → Staffing → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 55, "1"⟩,
       "重点用能单位应当设立能源管理岗位，在具有节能专业知识、实际经验以及中级以上技术职称的人员中聘任能源管理负责人，并报管理节能工作的部门和有关部门备案。"⟩
     supporting := [⟨keyUnit.reading.source, .relatedProvision, "沿用第52条身份判断。"⟩]
     methods := [.literal, .systematic]
     conclusion := "中级即满足职称条件。三项资格、设岗、聘任和两方备案均须核实。"
     scopeNote := "仅评价重点单位第一款履行，不推定备案生效或处罚。"
     externalFacts := ["实际岗位、受聘人的专业知识、经验和职称、聘任及两方收件情况。"] },
   fun u a => if keyUnit.expected u = .established then
       .all [a.post, a.expertise, a.experience, a.intermediateOrHigher,
         a.appointed, a.filedEnergy, a.filedRelated]
     else .undetermined⟩

theorem staffing_iff (u : UnitFacts) (a : Staffing) :
    staffingDuty.expected u a = .established ↔
    keyUnit.expected u = .established ∧ a.post = .established ∧
    a.expertise = .established ∧ a.experience = .established ∧
    a.intermediateOrHigher = .established ∧ a.appointed = .established ∧
    a.filedEnergy = .established ∧ a.filedRelated = .established := by
  by_cases h : keyUnit.expected u = .established <;> simp [staffingDuty, h, FactStatus.all_eq_established_iff]

theorem second_filing (u : UnitFacts) (h : keyUnit.expected u = .established) (other : FactStatus) :
    staffingDuty.expected u
      ⟨.established, .established, .established, .established, .established, .established, other⟩ =
      other := by
  cases other <;> simp [staffingDuty, h, FactStatus.all, FactStatus.established_and,
    FactStatus.and_established]

theorem outside_scope (u : UnitFacts) (h : keyUnit.expected u ≠ .established)
    (f y : FactStatus) (a : Staffing) :
    annualReport.expected u f y = .undetermined ∧
    staffingDuty.expected u a = .undetermined := by
  simp [annualReport, staffingDuty, h]

/-- 第82条。首项查应责令限改，次项查罚款的程序与行为条件。
其他报送瑕疵和不实内容分别核定，避免把第一句的履行等同于整份报告合格。 -/
@[legal_model] def reportResponse : LegalModel
    (UnitFacts → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 82, "1"⟩,
       "重点用能单位未按照本法规定报送能源利用状况报告或者报告内容不实的，由管理节能工作的部门责令限期改正；逾期不改正的，处一万元以上五万元以下罚款。"⟩
     supporting := [⟨annualReport.reading.source, .relatedProvision, "核对年度、收件部门及上年度报告。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未按规定报送或内容不实应限改。实际责令后逾期未改才满足本条罚款条件。"
     scopeNote := "身份未确证不评价。无责令却记逾期时仅后项未决。不计算金额或个案处罚。"
     externalFacts := ["年度报送、上年度、其他违反本法报送要求、内容不实、实际限改、该令逾期未改。"] },
   fun u filed prior other falseContent ordered overdue =>
     if keyUnit.expected u = .established then
       let breach := ((annualReport.expected u filed prior).not.or other).or falseContent
       (breach, if ordered = .negated ∧ overdue = .established then .undetermined
                else breach.and (ordered.and overdue))
     else (.undetermined, .undetermined)⟩

theorem response_steps (u : UnitFacts) (h : keyUnit.expected u = .established)
    (f y x z : FactStatus) :
    let breach := ((f.and y).not.or x).or z
    reportResponse.expected u f y x z .established .established = (breach, breach) ∧
    reportResponse.expected u f y x z .negated .negated = (breach, .negated) ∧
    reportResponse.expected u f y x z .negated .established = (breach, .undetermined) := by
  simp only [reportResponse, annualReport, h, ↓reduceIte, FactStatus.and_established]
  generalize ((f.and y).not.or x).or z = b
  cases b <;> decide

theorem inaccurate_report (u : UnitFacts) (h : keyUnit.expected u = .established)
    (x d : FactStatus) :
    reportResponse.expected u .established .established x .established .established d =
      (.established, d) := by
  cases x <;> cases d <;> simp only [reportResponse, annualReport, h, ↓reduceIte] <;> decide

theorem unknown_consumption (c p f y x z o d : FactStatus) (a : Staffing) :
    let u : UnitFacts := ⟨none, c, p⟩
    keyUnit.expected u = .undetermined ∧ annualReport.expected u f y = .undetermined ∧
    staffingDuty.expected u a = .undetermined ∧
    reportResponse.expected u f y x z o d = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : keyUnit.expected ⟨some (19999, ⟨2, by decide⟩), .negated, .negated⟩ = .negated := by decide

/-- 同一报告的罚款条件不因单有责令或逾期记录而成立。 -/
theorem fine_conditions (u : UnitFacts) (f y x z o d : FactStatus) :
    (reportResponse.expected u f y x z o d).2 = .established ↔
    keyUnit.expected u = .established ∧
    (((f.and y).not.or x).or z) = .established ∧ o = .established ∧ d = .established := by
  by_cases h : keyUnit.expected u = .established
  · cases o <;> cases d <;>
      simp [reportResponse, annualReport, h, FactStatus.and_eq_established_iff]
  · simp [reportResponse, h]

-- 同一条有不同款项，同一问题又跨越法律与规章，回归时逐一核定位。
example :
    ([standards.reading.source, enforcement.reading.source, recordsDuty.reading.source,
      automatic.reading.source, keyUnit.reading.source, annualReport.reading.source,
      staffingDuty.reading.source, reportResponse.reading.source].map
      (fun t => (t.provision.article, t.provision.paragraph))) =
      [(15,"1"), (68,"2"), (27,"2"), (52,"2.1"), (52,"2.2"), (53,"1"), (55,"1"), (82,"1")] ∧
    review.reading.source.provision.article = 3 ∧
    review.reading.supporting.map (fun s => s.source.provision.article) = [8] := by exact ⟨rfl, rfl, rfl⟩

/-! ## NormVerify 逐条原文—规则机器对照投影（第15、27、52、53、55、68、82条） -/

/-- 第15条第1款首句字符映射（补足上游抽取省略的制度总起句，诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art15p1LeadClause where
  | energyEvaluationReviewSystem
  deriving DecidableEq, Repr

@[legal_model] def art15p1LeadScope : LegalModel (List Art15p1LeadClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 15) "1"
    "国家实行固定资产投资项目节能评估和审查制度。").literalModel
    "国家实行固定资产投资项目节能评估和审查制度。"
    "仅补齐第15条第1款首句原文字符映射。"
    [.energyEvaluationReviewSystem]

@[legal_model] def art15p1LeadMapping : LegalModel.EnumerationMapping art15p1LeadScope :=
  art15p1LeadScope.mapSingle "国家实行固定资产投资项目节能评估和审查制度。"

/-- 第15条第1款第1抽取记录：不达标项目不得开工建设（上游抽取省略同句后段「已经建成的，不得投入生产、使用。」及首句制度声明，两处缺口均作无投影字符映射，第15条诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art15p1aClause where
  | banStartNonCompliant
  deriving DecidableEq, Repr

@[legal_model] def art15p1aScope : LegalModel (List Art15p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 15) "1"
    "不符合强制性节能标准的项目，建设单位不得开工建设；已经建成的，不得投入生产、使用。").literalModel
    "不符合强制性节能标准的项目建设单位不得开工建设（不含上游抽取省略的建成后禁投用分句）。"
    "仅核对第15条第1款第1抽取记录已提取的不得开工建设部分；「已经建成的，不得投入生产、使用。」单独映射且不附投影。"
    [.banStartNonCompliant]

@[legal_model] def art15p1aMapping : LegalModel.EnumerationMapping art15p1aScope :=
  art15p1aScope.mapSingle
    "不符合强制性节能标准的项目，建设单位不得开工建设；"

@[norm_projection] def art15p1aProjection :
    LegalModel.EnumerationProjection art15p1aScope :=
  art15p1aMapping.statement .prohibition "建设单位"
    (decode := art15p1aMapping.decodeExact
      "不得开工建设不符合强制性节能标准的项目"
      "不符合强制性节能标准的项目，建设单位不得开工建设；")
    (prerequisites := ["项目不符合强制性节能标准"])

/-- 第15条第1款建成后禁投用分句字符映射（上游第1抽取记录省略，不附投影以显性标示该缺口）。 -/
@[legal_model, legal_non_action] inductive Art15p1aBuiltGapClause where
  | banOperateCompletedNonCompliant
  deriving DecidableEq, Repr

@[legal_model] def art15p1aBuiltGapScope : LegalModel (List Art15p1aBuiltGapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 15) "1"
    "已经建成的，不得投入生产、使用。").literalModel
    "不符合强制性节能标准的项目已经建成的，不得投入生产、使用。"
    "仅补齐第15条第1款第1抽取记录省略的建成后禁投用分句原文字符映射，待复核且不计完整核验。"
    [.banOperateCompletedNonCompliant]

@[legal_model] def art15p1aBuiltGapMapping :
    LegalModel.EnumerationMapping art15p1aBuiltGapScope :=
  art15p1aBuiltGapScope.mapSingle "已经建成的，不得投入生产、使用。"

/-- 第15条第1款第2抽取记录：政府投资项目不达标不得批准建设。 -/
@[legal_model, legal_non_action] inductive Art15p1bClause where
  | banGovProjectApproval
  deriving DecidableEq, Repr

@[legal_model] def art15p1bScope : LegalModel (List Art15p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 15) "1"
    "政府投资项目不符合强制性节能标准的，依法负责项目审批的机关不得批准建设。").literalModel
    "政府投资项目不符合强制性节能标准的，依法负责项目审批的机关不得批准建设。"
    "对应第15条第1款第2抽取记录。"
    [.banGovProjectApproval]

@[legal_model] def art15p1bMapping : LegalModel.EnumerationMapping art15p1bScope :=
  art15p1bScope.mapSingle
    "政府投资项目不符合强制性节能标准的，依法负责项目审批的机关不得批准建设。"

@[norm_projection] def art15p1bProjection :
    LegalModel.EnumerationProjection art15p1bScope :=
  art15p1bMapping.statement .prohibition "依法负责项目审批的机关"
    (decode := art15p1bMapping.decodeExact
      "不得批准建设不符合强制性节能标准的政府投资项目"
      "政府投资项目不符合强制性节能标准的，依法负责项目审批的机关不得批准建设。")
    (prerequisites := ["政府投资项目不符合强制性节能标准"])

/-- 第15条第1款第3抽取记录：国务院管理节能工作的部门会同有关部门制定具体办法。 -/
@[legal_model, legal_non_action] inductive Art15p1cClause where
  | formulateReviewMeasures
  deriving DecidableEq, Repr

@[legal_model] def art15p1cScope : LegalModel (List Art15p1cClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 15) "1"
    "具体办法由国务院管理节能工作的部门会同国务院有关部门制定。").literalModel
    "固定资产投资项目节能评估和审查具体办法由国务院管理节能工作的部门会同国务院有关部门制定。"
    "对应第15条第1款第3抽取记录。"
    [.formulateReviewMeasures]

@[legal_model] def art15p1cMapping : LegalModel.EnumerationMapping art15p1cScope :=
  art15p1cScope.mapSingle "具体办法由国务院管理节能工作的部门会同国务院有关部门制定。"

@[norm_projection] def art15p1cProjection :
    LegalModel.EnumerationProjection art15p1cScope :=
  art15p1cMapping.statement .procedure "国务院管理节能工作的部门会同国务院有关部门"
    (decode := art15p1cMapping.decodeExact
      "制定固定资产投资项目节能评估和审查的具体办法"
      "具体办法由国务院管理节能工作的部门会同国务院有关部门制定。")

/-- 第27条第1款：用能单位加强能源计量管理与配备使用合格计量器具。 -/
@[legal_model, legal_non_action] inductive Art27p1Clause where
  | manageEnergyMetering
  deriving DecidableEq, Repr

@[legal_model] def art27p1Scope : LegalModel (List Art27p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 27) "1"
    "用能单位应当加强能源计量管理，按照规定配备和使用经依法检定合格的能源计量器具。").literalModel
    "用能单位应当加强能源计量管理并配备使用经依法检定合格的能源计量器具。"
    "对应第27条第1款。"
    [.manageEnergyMetering]

@[legal_model] def art27p1Mapping : LegalModel.EnumerationMapping art27p1Scope :=
  art27p1Scope.mapSingle "用能单位应当加强能源计量管理，按照规定配备和使用经依法检定合格的能源计量器具。"

@[norm_projection] def art27p1Projection :
    LegalModel.EnumerationProjection art27p1Scope :=
  art27p1Mapping.statement .duty "用能单位"
    (decode := art27p1Mapping.decodeExact
      "加强能源计量管理，按照规定配备和使用经依法检定合格的能源计量器具"
      "用能单位应当加强能源计量管理，按照规定配备和使用经依法检定合格的能源计量器具。")

/-- 第27条第2款：用能单位建立能源消费统计分析制度与确保数据真实完整。 -/
@[legal_model, legal_non_action] inductive Art27p2Clause where
  | maintainTrueCompleteStats
  deriving DecidableEq, Repr

@[legal_model] def art27p2Scope : LegalModel (List Art27p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 27) "2"
    "用能单位应当建立能源消费统计和能源利用状况分析制度，对各类能源的消费实行分类计量和统计，并确保能源消费统计数据真实、完整。").literalModel
    "用能单位应当建立统计分析制度、分类计量统计并确保数据真实完整。"
    "对应第27条第2款。"
    [.maintainTrueCompleteStats]

@[legal_model] def art27p2Mapping : LegalModel.EnumerationMapping art27p2Scope :=
  art27p2Scope.mapSingle
    "用能单位应当建立能源消费统计和能源利用状况分析制度，对各类能源的消费实行分类计量和统计，并确保能源消费统计数据真实、完整。"

@[norm_projection] def art27p2Projection :
    LegalModel.EnumerationProjection art27p2Scope :=
  art27p2Mapping.statement .duty "用能单位"
    (decode := art27p2Mapping.decodeExact
      "建立能源消费统计和能源利用状况分析制度，对各类能源的消费实行分类计量和统计，并确保能源消费统计数据真实、完整"
      "用能单位应当建立能源消费统计和能源利用状况分析制度，对各类能源的消费实行分类计量和统计，并确保能源消费统计数据真实、完整。")

/-- 第52条第1款：国家加强对重点用能单位的节能管理。 -/
@[legal_model, legal_non_action] inductive Art52p1Clause where
  | strengthenKeyUnitManagement
  deriving DecidableEq, Repr

@[legal_model] def art52p1Scope : LegalModel (List Art52p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 52) "1"
    "国家加强对重点用能单位的节能管理。").literalModel
    "国家加强对重点用能单位的节能管理。"
    "对应第52条第1款。"
    [.strengthenKeyUnitManagement]

@[legal_model] def art52p1Mapping : LegalModel.EnumerationMapping art52p1Scope :=
  art52p1Scope.mapSingle "国家加强对重点用能单位的节能管理。"

@[norm_projection] def art52p1Projection :
    LegalModel.EnumerationProjection art52p1Scope :=
  art52p1Mapping.statement .purpose "国家"
    (decode := art52p1Mapping.decodeExact
      "加强对重点用能单位的节能管理"
      "国家加强对重点用能单位的节能管理。")

/-- 第52条第2款：重点用能单位界定统领句（上游抽取记录省略两项列举原文，诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art52p2Clause where
  | defineKeyEnergyUnit
  deriving DecidableEq, Repr

@[legal_model] def art52p2Scope : LegalModel (List Art52p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 52) "2"
    "下列用能单位为重点用能单位：").literalModel
    "界定两类重点用能单位的年综合能源消费总量标准。"
    "对应第52条第2款统领句抽取记录。"
    [.defineKeyEnergyUnit]

@[legal_model] def art52p2Mapping : LegalModel.EnumerationMapping art52p2Scope :=
  art52p2Scope.mapSingle "下列用能单位为重点用能单位："

@[norm_projection] def art52p2Projection :
    LegalModel.EnumerationProjection art52p2Scope :=
  art52p2Mapping.statement .composition "重点用能单位"
    (decode := art52p2Mapping.decodeExact
      "年综合能源消费总量一万吨标准煤以上的用能单位；国务院有关部门或者省、自治区、直辖市人民政府管理节能工作的部门指定的年综合能源消费总量五千吨以上不满一万吨标准煤的用能单位"
      "下列用能单位为重点用能单位：")
    (quantityConstraint := some "一万吨标准煤以上；五千吨以上不满一万吨标准煤")

/-- 第52条第2款两项列举原文完整字符映射。 -/
@[legal_model, legal_non_action] inductive Art52p2ItemLabel where
  | item1 | item2
  deriving DecidableEq, Repr

@[legal_model] def art52p2Item1Scope : LegalModel (List Art52p2ItemLabel) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 52) "2.1"
    "（一）年综合能源消费总量一万吨标准煤以上的用能单位；").literalModel
    "第52条第2款第1项完整列举原文。"
    "仅补齐原文字符映射。"
    [.item1]

@[legal_model] def art52p2Item1Mapping : LegalModel.EnumerationMapping art52p2Item1Scope :=
  art52p2Item1Scope.mapSingleExplicit "（一）年综合能源消费总量一万吨标准煤以上的用能单位；" [.item1]

@[legal_model] def art52p2Item2Scope : LegalModel (List Art52p2ItemLabel) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 52) "2.2"
    "（二）国务院有关部门或者省、自治区、直辖市人民政府管理节能工作的部门指定的年综合能源消费总量五千吨以上不满一万吨标准煤的用能单位。").literalModel
    "第52条第2款第2项完整列举原文。"
    "仅补齐原文字符映射。"
    [.item2]

@[legal_model] def art52p2Item2Mapping : LegalModel.EnumerationMapping art52p2Item2Scope :=
  art52p2Item2Scope.mapSingleExplicit
    "（二）国务院有关部门或者省、自治区、直辖市人民政府管理节能工作的部门指定的年综合能源消费总量五千吨以上不满一万吨标准煤的用能单位。"
    [.item2]

/-- 第52条第3款：国务院管理节能工作的部门会同有关部门制定重点用能单位节能管理办法。 -/
@[legal_model, legal_non_action] inductive Art52p3Clause where
  | formulateKeyUnitRules
  deriving DecidableEq, Repr

@[legal_model] def art52p3Scope : LegalModel (List Art52p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 52) "3"
    "重点用能单位节能管理办法，由国务院管理节能工作的部门会同国务院有关部门制定。").literalModel
    "重点用能单位节能管理办法由国务院管理节能工作的部门会同国务院有关部门制定。"
    "对应第52条第3款。"
    [.formulateKeyUnitRules]

@[legal_model] def art52p3Mapping : LegalModel.EnumerationMapping art52p3Scope :=
  art52p3Scope.mapSingle "重点用能单位节能管理办法，由国务院管理节能工作的部门会同国务院有关部门制定。"

@[norm_projection] def art52p3Projection :
    LegalModel.EnumerationProjection art52p3Scope :=
  art52p3Mapping.statement .authority "国务院管理节能工作的部门会同国务院有关部门"
    (decode := art52p3Mapping.decodeExact
      "制定重点用能单位节能管理办法"
      "重点用能单位节能管理办法，由国务院管理节能工作的部门会同国务院有关部门制定。")

/-- 第53条第1款前句：重点用能单位每年报送上年度能源利用状况报告（上游抽取省略第2句内容定义，诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art53p1Clause where
  | submitAnnualEnergyReport
  deriving DecidableEq, Repr

@[legal_model] def art53p1Scope : LegalModel (List Art53p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 53) "1"
    "重点用能单位应当每年向管理节能工作的部门报送上年度的能源利用状况报告。").literalModel
    "重点用能单位应当每年向管理节能工作的部门报送上年度的能源利用状况报告。"
    "对应第53条第1款第1句。"
    [.submitAnnualEnergyReport]

@[legal_model] def art53p1Mapping : LegalModel.EnumerationMapping art53p1Scope :=
  art53p1Scope.mapSingle "重点用能单位应当每年向管理节能工作的部门报送上年度的能源利用状况报告。"

@[norm_projection] def art53p1Projection :
    LegalModel.EnumerationProjection art53p1Scope :=
  art53p1Mapping.statement .duty "重点用能单位"
    (decode := art53p1Mapping.decodeExact
      "每年向管理节能工作的部门报送上年度的能源利用状况报告"
      "重点用能单位应当每年向管理节能工作的部门报送上年度的能源利用状况报告。")
    (proceduralTiming := some "每年")

/-- 第53条第1款后句字符映射（补足上游抽取省略的报告内容列举句）。 -/
@[legal_model, legal_non_action] inductive Art53p1ContentClause where
  | energyReportContents
  deriving DecidableEq, Repr

@[legal_model] def art53p1ContentScope : LegalModel (List Art53p1ContentClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 53) "1"
    "能源利用状况包括能源消费情况、能源利用效率、节能目标完成情况和节能效益分析、节能措施等内容。").literalModel
    "能源利用状况报告包含的各项内容范围。"
    "仅补齐第53条第1款后句原文字符映射。"
    [.energyReportContents]

@[legal_model] def art53p1ContentMapping : LegalModel.EnumerationMapping art53p1ContentScope :=
  art53p1ContentScope.mapSingle
    "能源利用状况包括能源消费情况、能源利用效率、节能目标完成情况和节能效益分析、节能措施等内容。"

/-- 第55条第1款：重点用能单位设立能源管理岗位、聘任负责人并备案。 -/
@[legal_model, legal_non_action] inductive Art55p1Clause where
  | appointAndFileEnergyManager
  deriving DecidableEq, Repr

@[legal_model] def art55p1Scope : LegalModel (List Art55p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 55) "1"
    "重点用能单位应当设立能源管理岗位，在具有节能专业知识、实际经验以及中级以上技术职称的人员中聘任能源管理负责人，并报管理节能工作的部门和有关部门备案。").literalModel
    "重点用能单位应当设立能源管理岗位、聘任符合资格的能源管理负责人并报有关部门备案。"
    "对应第55条第1款。"
    [.appointAndFileEnergyManager]

@[legal_model] def art55p1Mapping : LegalModel.EnumerationMapping art55p1Scope :=
  art55p1Scope.mapSingle
    "重点用能单位应当设立能源管理岗位，在具有节能专业知识、实际经验以及中级以上技术职称的人员中聘任能源管理负责人，并报管理节能工作的部门和有关部门备案。"

@[norm_projection] def art55p1Projection :
    LegalModel.EnumerationProjection art55p1Scope :=
  art55p1Mapping.statement .duty "重点用能单位"
    (decode := art55p1Mapping.decodeExact
      "设立能源管理岗位，在具有节能专业知识、实际经验以及中级以上技术职称的人员中聘任能源管理负责人，并报管理节能工作的部门和有关部门备案"
      "重点用能单位应当设立能源管理岗位，在具有节能专业知识、实际经验以及中级以上技术职称的人员中聘任能源管理负责人，并报管理节能工作的部门和有关部门备案。")

/-- 第55条第2款：能源管理负责人分析评价、编写报告与组织实施节能改进措施。 -/
@[legal_model, legal_non_action] inductive Art55p2Clause where
  | leadEnergyAnalysisAndImprovement
  deriving DecidableEq, Repr

@[legal_model] def art55p2Scope : LegalModel (List Art55p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 55) "2"
    "能源管理负责人负责组织对本单位用能状况进行分析、评价，组织编写本单位能源利用状况报告，提出本单位节能工作的改进措施并组织实施。").literalModel
    "能源管理负责人负责分析评价、编写报告并提出和组织实施节能改进措施。"
    "对应第55条第2款。"
    [.leadEnergyAnalysisAndImprovement]

@[legal_model] def art55p2Mapping : LegalModel.EnumerationMapping art55p2Scope :=
  art55p2Scope.mapSingle
    "能源管理负责人负责组织对本单位用能状况进行分析、评价，组织编写本单位能源利用状况报告，提出本单位节能工作的改进措施并组织实施。"

@[norm_projection] def art55p2Projection :
    LegalModel.EnumerationProjection art55p2Scope :=
  art55p2Mapping.statement .duty "能源管理负责人"
    (decode := art55p2Mapping.decodeExact
      "组织对本单位用能状况进行分析、评价，组织编写本单位能源利用状况报告，提出本单位节能工作的改进措施并组织实施"
      "能源管理负责人负责组织对本单位用能状况进行分析、评价，组织编写本单位能源利用状况报告，提出本单位节能工作的改进措施并组织实施。")

/-- 第55条第3款：能源管理负责人应当接受节能培训。 -/
@[legal_model, legal_non_action] inductive Art55p3Clause where
  | receiveEnergyTraining
  deriving DecidableEq, Repr

@[legal_model] def art55p3Scope : LegalModel (List Art55p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 55) "3"
    "能源管理负责人应当接受节能培训。").literalModel
    "能源管理负责人应当接受节能培训。"
    "对应第55条第3款。"
    [.receiveEnergyTraining]

@[legal_model] def art55p3Mapping : LegalModel.EnumerationMapping art55p3Scope :=
  art55p3Scope.mapSingle "能源管理负责人应当接受节能培训。"

@[norm_projection] def art55p3Projection :
    LegalModel.EnumerationProjection art55p3Scope :=
  art55p3Mapping.statement .duty "能源管理负责人"
    (decode := art55p3Mapping.decodeExact
      "接受节能培训"
      "能源管理负责人应当接受节能培训。")

/-- 第68条第1款：政府投资项目审批机关违法批准建设的人员处分。 -/
@[legal_model, legal_non_action] inductive Art68p1Clause where
  | disciplineApprovalOfficials
  deriving DecidableEq, Repr

@[legal_model] def art68p1Scope : LegalModel (List Art68p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 68) "1"
    "负责审批政府投资项目的机关违反本法规定，对不符合强制性节能标准的项目予以批准建设的，对直接负责的主管人员和其他直接责任人员依法给予处分。").literalModel
    "负责审批政府投资项目的机关违法批准不达标项目建设的，对直接责任人员依法给予处分。"
    "对应第68条第1款。"
    [.disciplineApprovalOfficials]

@[legal_model] def art68p1Mapping : LegalModel.EnumerationMapping art68p1Scope :=
  art68p1Scope.mapSingle
    "负责审批政府投资项目的机关违反本法规定，对不符合强制性节能标准的项目予以批准建设的，对直接负责的主管人员和其他直接责任人员依法给予处分。"

@[norm_projection] def art68p1Projection :
    LegalModel.EnumerationProjection art68p1Scope :=
  art68p1Mapping.statement .penalty "负责审批政府投资项目的机关的直接负责的主管人员和其他直接责任人员"
    (decode := art68p1Mapping.decodeExact
      "依法给予处分"
      "负责审批政府投资项目的机关违反本法规定，对不符合强制性节能标准的项目予以批准建设的，对直接负责的主管人员和其他直接责任人员依法给予处分。")
    (prerequisites := ["违反本法规定，对不符合强制性节能标准的项目予以批准建设"])

/-- 第68条第2款：不达标固定资产投资项目的停建停产限期改造与报请关闭。 -/
@[legal_model, legal_non_action] inductive Art68p2Clause where
  | orderStopRetrofitOrClosure
  deriving DecidableEq, Repr

@[legal_model] def art68p2Scope : LegalModel (List Art68p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 68) "2"
    "固定资产投资项目建设单位开工建设不符合强制性节能标准的项目或者将该项目投入生产、使用的，由管理节能工作的部门责令停止建设或者停止生产、使用，限期改造；不能改造或者逾期不改造的生产性项目，由管理节能工作的部门报请本级人民政府按照国务院规定的权限责令关闭。").literalModel
    "建设单位开工或投用不达标项目的责令停止限期改造及生产性项目报请关闭。"
    "对应第68条第2款。"
    [.orderStopRetrofitOrClosure]

@[legal_model] def art68p2Mapping : LegalModel.EnumerationMapping art68p2Scope :=
  art68p2Scope.mapSingle
    "固定资产投资项目建设单位开工建设不符合强制性节能标准的项目或者将该项目投入生产、使用的，由管理节能工作的部门责令停止建设或者停止生产、使用，限期改造；不能改造或者逾期不改造的生产性项目，由管理节能工作的部门报请本级人民政府按照国务院规定的权限责令关闭。"

@[norm_projection] def art68p2Projection :
    LegalModel.EnumerationProjection art68p2Scope :=
  art68p2Mapping.statement .penalty "固定资产投资项目建设单位"
    (decode := art68p2Mapping.decodeExact
      "由管理节能工作的部门责令停止建设或者停止生产、使用，限期改造；不能改造或者逾期不改造的生产性项目，由管理节能工作的部门报请本级人民政府按照国务院规定的权限责令关闭"
      "固定资产投资项目建设单位开工建设不符合强制性节能标准的项目或者将该项目投入生产、使用的，由管理节能工作的部门责令停止建设或者停止生产、使用，限期改造；不能改造或者逾期不改造的生产性项目，由管理节能工作的部门报请本级人民政府按照国务院规定的权限责令关闭。")
    (prerequisites := ["开工建设不符合强制性节能标准的项目或者将该项目投入生产、使用"])

/-- 第82条第1款：重点用能单位未按规定报送报告或内容不实的责令限期改正与罚款。 -/
@[legal_model, legal_non_action] inductive Art82p1Clause where
  | penalizeReportBreach
  deriving DecidableEq, Repr

@[legal_model] def art82p1Scope : LegalModel (List Art82p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_011", "2018-10-26"⟩ (.ordinary 82) "1"
    "重点用能单位未按照本法规定报送能源利用状况报告或者报告内容不实的，由管理节能工作的部门责令限期改正；逾期不改正的，处一万元以上五万元以下罚款。").literalModel
    "重点用能单位未按规定报送报告或报告内容不实的责令限期改正与逾期罚款。"
    "对应第82条第1款。"
    [.penalizeReportBreach]

@[legal_model] def art82p1Mapping : LegalModel.EnumerationMapping art82p1Scope :=
  art82p1Scope.mapSingle
    "重点用能单位未按照本法规定报送能源利用状况报告或者报告内容不实的，由管理节能工作的部门责令限期改正；逾期不改正的，处一万元以上五万元以下罚款。"

@[norm_projection] def art82p1Projection :
    LegalModel.EnumerationProjection art82p1Scope :=
  art82p1Mapping.statement .penalty "未按照本法规定报送能源利用状况报告或者报告内容不实的重点用能单位"
    (decode := art82p1Mapping.decodeExact
      "由管理节能工作的部门责令限期改正；逾期不改正的，处一万元以上五万元以下罚款"
      "重点用能单位未按照本法规定报送能源利用状况报告或者报告内容不实的，由管理节能工作的部门责令限期改正；逾期不改正的，处一万元以上五万元以下罚款。")
    (prerequisites := ["未按照本法规定报送能源利用状况报告或者报告内容不实"])
    (proceduralTiming := some "逾期不改正的")
    (quantityConstraint := some "一万元以上五万元以下罚款")

end CnLaw.Semantics.EnergySaving.Management
