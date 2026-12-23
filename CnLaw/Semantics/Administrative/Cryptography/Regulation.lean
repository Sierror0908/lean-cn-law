import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Administrative.StateSecrets.Terms

/-!
# 《中华人民共和国密码法》保护对象与商用密码管理
2019-10-26 通过，2020-01-01 施行。第6–8、14条先核用途和上限，
第25–29条再分别核检测认证、设施保护、进出口和机构认定。
https://wb.flk.npc.gov.cn/flfg/PDF/ae21d83445074060a3228ae9c4ee528f.pdf

每次核同一对象、同一时点。未查明或证据相互冲突的单项用未定。
只判断相应要件，不作定密、许可、处罚或全面合规判断。
-/

namespace CnLaw.Semantics.Cryptography.Regulation
open CnLaw CnLaw.Organization
open CnLaw.Semantics.StateSecrets.Terms (Grade)

@[legal_auxiliary "将三值析取的肯定结果展开为命题析取"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 只在适用范围已经确认时评价履行情况。 -/
@[legal_model] def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

private theorem within_iff (a b : FactStatus) :
    withinScope a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 类别与保护对象 -/

/-- 依次为核心密码、普通密码和商用密码。 -/
@[legal_model, legal_non_action] inductive Kind where
  | core | ordinary | commercial
  deriving DecidableEq

@[legal_model] def kinds : LegalModel (List Kind) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 6 "2"
       "密码分为核心密码、普通密码和商用密码。"
     methods := [.literal]
     conclusion := "按法定三类逐一检查同一信息的保护用途。"
     scopeNote := "不从产品名称推断类别。" },
   [.core, .ordinary, .commercial]⟩

@[legal_model] def kindTerms : LegalModel.EnumerationMapping kinds where
  entries := [("核心密码", [.core]), ("普通密码", [.ordinary]), ("商用密码", [.commercial])]

/-- 复用已核定的国家秘密等级名称，不引入保密期限。 -/
@[legal_model] def ceilings : LegalModel (List (Kind × Grade)) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 7 "1"
       "核心密码保护信息的最高密级为绝密级，普通密码保护信息的最高密级为机密级。"
     methods := [.literal]
     conclusion := "最高密级包括本级，分别绑定类别和上限。"
     scopeNote := "不把两类密码自身的保密属性当成信息密级。" },
   [(.core, .top), (.ordinary, .confidential)]⟩

@[legal_model] def ceilingTerms : LegalModel.EnumerationMapping ceilings where
  entries := [("核心密码保护信息的最高密级为绝密级", [(.core, .top)]),
              ("普通密码保护信息的最高密级为机密级", [(.ordinary, .confidential)])]

/-- 涉密属性与密级分开记录。缺级时仍可判断核心密码的上限。 -/
@[legal_model] def secretFit : LegalModel (Kind → Option Grade → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 7 "1"
       "核心密码、普通密码用于保护国家秘密信息"
     methods := [.literal, .systematic]
     supporting := [⟨ceilings.reading.source, .relatedProvision, "同款的两个上限"⟩]
     conclusion := "已属国家秘密时，绝密上限覆盖三级，机密上限只覆盖机密和秘密。"
     externalFacts := ["已定密信息的密级，缺失时不假定最低级。"]
     scopeNote := "仅核国家秘密的类别及密级条件。" },
   fun k g =>
     if (k, Grade.top) ∈ ceilings.expected then .established
     else if (k, Grade.confidential) ∈ ceilings.expected then
       match g with
       | none => .undetermined
       | some .top => .negated
       | some _ => .established
     else .negated⟩

theorem secret_levels (g : Grade) :
    secretFit.expected .core (some g) = .established ∧
    (secretFit.expected .ordinary (some g) = .established ↔ g ≠ .top) ∧
    secretFit.expected .commercial (some g) = .negated := by
  cases g <;> decide

@[legal_model] def fit : LegalModel (Kind → FactStatus → Option Grade → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 8 "1"
       "商用密码用于保护不属于国家秘密的信息。"
     methods := [.systematic]
     supporting := [⟨kinds.reading.source, .relatedProvision, "三类密码"⟩,
                    ⟨secretFit.reading.source, .relatedProvision, "国家秘密用途"⟩,
                    ⟨ceilings.reading.source, .relatedProvision, "密级上限"⟩]
     conclusion := "按涉密属性分流，非国家秘密信息对应商用密码。"
     scopeNote := "涉密属性未核定或否定涉密却附有密级时退回复核。"
     externalFacts := ["密码类别、信息是否属于国家秘密、当时密级。"] },
   fun k secret g =>
     match secret, g with
     | .established, _ => secretFit.expected k g
     | .negated, none => .ofBool (decide (k = .commercial))
     | _, _ => .undetermined⟩

/-- 遍历第6条全集，核对绝密与非涉密两端各自唯一符合用途的类别。 -/
theorem category_partition (k : Kind) :
    k ∈ kinds.expected ∧
    (fit.expected k .established (some .top) = .established ↔ k = .core) ∧
    (fit.expected k .negated none = .established ↔ k = .commercial) := by
  cases k <;> decide

theorem uncertain_classification (k : Kind) (g : Grade) :
    fit.expected k .negated (some g) = .undetermined ∧
    fit.expected k .undetermined (some g) = .undetermined ∧
    fit.expected k .undetermined none = .undetermined ∧
    fit.expected k .established none =
      (match k with
       | .core => .established
       | .ordinary => .undetermined
       | .commercial => .negated) := by
  cases k <;> cases g <;> decide

/-- 通信传递、有存储或处理活动的信息系统分别核实。返回触发条件与两项措施的满足情况。 -/
@[legal_model] def protection :
    LegalModel (FactStatus → Option Grade → Kind → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 14 "1"
       "在有线、无线通信中传递的国家秘密信息，以及存储、处理国家秘密信息的信息系统，应当依照法律、行政法规和国家有关规定使用核心密码、普通密码进行加密保护、安全认证。"
     methods := [.literal, .systematic]
     supporting := [⟨ceilings.reading.source, .relatedProvision, "按密级限制类别"⟩]
     conclusion := "两类场景各自触发。所核密码须适合该密级，加密保护与安全认证均须具备。"
     scopeNote := "按同一保护安排核查，不推定其他技术标准已满足。"
     externalFacts := ["涉密属性、密级、密码类别、有线或无线传递、系统存储或处理、加密保护、安全认证。"] },
   fun secret grade k transmission system encryption authentication =>
     let scope := secret.and (transmission.or system)
     let valid := if secret = .negated ∧ grade.isSome then FactStatus.undetermined else scope
     (valid, withinScope valid ((fit.expected k secret grade).and (encryption.and authentication)))⟩

theorem protection_iff (g : Grade) (k : Kind) (t s e a : FactStatus) :
    (protection.expected .established (some g) k t s e a).2 = .established ↔
      (t = .established ∨ s = .established) ∧
      (k = .core ∨ (k = .ordinary ∧ g ≠ .top)) ∧ e = .established ∧ a = .established := by
  change withinScope (FactStatus.established.and (t.or s))
    ((secretFit.expected k (some g)).and (e.and a)) = .established ↔ _
  have h : secretFit.expected k (some g) = .established ↔
      k = .core ∨ (k = .ordinary ∧ g ≠ .top) := by cases k <;> cases g <;> decide
  rw [within_iff, FactStatus.established_and, either, FactStatus.and_eq_established_iff,
    h, FactStatus.and_eq_established_iff]

/-- 缺密级不影响涉密场景的触发。普通密码仍须核级，已知措施缺失则可否定。 -/
theorem missing_grade (k : Kind) (secret t s e a : FactStatus) :
    protection.expected secret none k t s e a =
      (secret.and (t.or s), withinScope (secret.and (t.or s))
        (match k with
         | .core => e.and a
         | .ordinary => FactStatus.undetermined.and (e.and a)
         | .commercial => .negated)) := by
  cases secret with
  | established =>
    cases k with
    | core =>
      change (_, withinScope _ (FactStatus.established.and (e.and a))) = _
      rw [FactStatus.established_and (e.and a)]
      rfl
    | ordinary => rfl
    | commercial => rfl
  | negated => rfl
  | undetermined => cases t <;> cases s <;> rfl

example (k : Kind) (g : Grade) (t s e a : FactStatus) :
    protection.expected .negated (some g) k t s e a = (.undetermined, .undetermined) := by
  rfl

/-! ## 检测认证：分别判断强制范围和履行情况 -/

/-- 商用密码产品涉及的三类利益。 -/
@[legal_model] structure Interests where
  nationalSecurity : FactStatus
  economyAndLivelihood : FactStatus
  publicInterest : FactStatus

@[legal_model] def coveredProduct (p : Interests) : FactStatus :=
  (p.nationalSecurity.or p.economyAndLivelihood).or p.publicInterest

/-- 资格与事前合格对应同一机构及同一次检测认证。 -/

@[legal_model] def productGate : LegalModel (Interests → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 26 "1"
       "涉及国家安全、国计民生、社会公共利益的商用密码产品，应当依法列入网络关键设备和网络安全专用产品目录，由具备资格的机构检测认证合格后，方可销售或者提供。"
     methods := [.literal]
     conclusion := "所列利益任一受涉即属应列目录范围。销售或提供前须经具备资格的机构检测认证合格。"
     scopeNote := "前项为应列范围，后项仅核事前合格条件。不推断已经列入目录或准予销售。"
     externalFacts := ["三类利益、机构资格、销售或提供前已检测认证合格。"] },
   fun p qualified passedBeforeSupply =>
     let applies := coveredProduct p
     (applies, withinScope applies (qualified.and passedBeforeSupply))⟩

theorem product_iff (n l i q p : FactStatus) :
    (productGate.expected ⟨n,l,i⟩ q p).2 = .established ↔
      ((n = .established ∨ l = .established) ∨ i = .established) ∧
      q = .established ∧ p = .established := by
  simp only [productGate, coveredProduct, within_iff, either, FactStatus.and_eq_established_iff]

/-- 只查同一项商用密码服务。单类使用是否落入强制范围须结合适用目录核定。
并用与均未使用时无须依赖该单类判断。 -/
@[legal_model] def serviceGate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 26 "2"
       "商用密码服务使用网络关键设备和网络安全专用产品的，应当经商用密码认证机构对该商用密码服务认证合格。"
     methods := [.literal, .systematic]
     conclusion := "分别检验两类并用和仅用其一的范围。须由商用密码认证机构认证该项服务。"
     assumptions := ["单类足够与必须并用是范围对照，未核定时只采两者一致的结果。"]
     externalFacts := ["使用网络关键设备、使用网络安全专用产品、单类是否足够、认证机构身份、服务本身认证合格。"]
     scopeNote := "不以设备合格替代服务认证，不认定哪种单类服务已进入强制范围。" },
   fun equipment special single agency passed =>
     let applies := (equipment.and special).or ((equipment.or special).and single)
     (applies, withinScope applies (agency.and passed))⟩

/-- 仅用一类时，两种范围假设给出不同触发结果。未核定时不作履行判断。 -/
theorem single_category (a p : FactStatus) :
    (serviceGate.expected .established .negated .established a p).1 = .established ∧
    (serviceGate.expected .established .negated .negated a p).1 = .negated ∧
    serviceGate.expected .established .negated .undetermined a p =
      (.undetermined, .undetermined) ∧
    serviceGate.expected .negated .established .undetermined a p =
      (.undetermined, .undetermined) := by
  cases a <;> cases p <;> decide

/-- 同一服务只用一类产品时，比较两种假设，不主张已有相抵触的有权解释。 -/
theorem scope_disagreement (a p : FactStatus) :
    Interpretation.DisagreeOn (fun x : FactStatus × FactStatus =>
        x.1 = .negated ∧ x.2 = .established)
      (fun x => (serviceGate.expected x.1 x.2 .established a p).1 = .established)
      (fun x => (serviceGate.expected x.1 x.2 .negated a p).1 = .established) := by
  exact ⟨(.negated, .established), ⟨rfl, rfl⟩, Or.inl ⟨rfl, by intro h; contradiction⟩⟩

theorem service_certification (s a p : FactStatus) :
    ((serviceGate.expected .established .established s a p).2 = .established ↔
      a = .established ∧ p = .established) ∧
    serviceGate.expected .negated .negated s a p = (.negated, .undetermined) := by
  cases s <;> cases a <;> cases p <;> decide

/-- 从业单位就同一产品能否仅按第25条的自愿途径处理。 -/
@[legal_model] def voluntaryProduct : LegalModel (FactStatus → Interests → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 25 "1"
       "鼓励商用密码从业单位自愿接受商用密码检测认证"
     methods := [.systematic]
     supporting := [⟨productGate.reading.source, .relatedProvision, "销售或提供前的特别要求"⟩]
     conclusion := "鼓励自愿接受不能解除产品强制要求，先核从业单位身份和应列范围。"
     scopeNote := "只比较这两条对产品的要求，未排除其他规范。"
     externalFacts := ["从业单位身份与同一产品涉及的利益。"] },
   fun operator p => withinScope operator (coveredProduct p).not⟩

theorem voluntary_iff (o n l i : FactStatus) :
    voluntaryProduct.expected o ⟨n,l,i⟩ = .established ↔
      o = .established ∧ (n = .negated ∧ l = .negated) ∧ i = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [voluntaryProduct, coveredProduct, within_iff, hn, FactStatus.or_eq_negated_iff]

theorem late_pass (l i : FactStatus) :
    productGate.expected ⟨.established,l,i⟩ .established .negated =
      (.established, .negated) ∧
    voluntaryProduct.expected .established ⟨.established,l,i⟩ =
      .negated := by cases l <;> cases i <;> decide

/-- 受鼓励的一方与受托实施检测认证的一方分开判断。 -/
@[legal_model] def agencyPractice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 25 "2"
       "商用密码检测、认证机构应当依法取得相关资质，并依照法律、行政法规的规定和商用密码检测认证技术规范、规则开展商用密码检测认证。"
     methods := [.literal]
     conclusion := "资质与开展活动时遵从法规、技术规范和规则须同时具备。"
     scopeNote := "仅核开展活动的检测或认证机构，不核保密义务。"
     externalFacts := ["机构开展该活动、相关资质、符合法律和行政法规、符合技术规范和规则。"] },
   fun agency qualified legal technical => withinScope agency (qualified.and (legal.and technical))⟩

theorem agency_iff (a q l t : FactStatus) :
    agencyPractice.expected a q l t = .established ↔
      a = .established ∧ q = .established ∧ l = .established ∧ t = .established := by
  simp only [agencyPractice, within_iff, FactStatus.and_eq_established_iff]

/-! ## 关键信息基础设施运营者 -/

@[legal_model] def assessment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 27 "1"
       "法律、行政法规和国家有关规定要求使用商用密码进行保护的关键信息基础设施，其运营者应当使用商用密码进行保护，自行或者委托商用密码检测机构开展商用密码应用安全性评估。"
     methods := [.literal]
     conclusion := "先核运营者与保护要求。使用商用密码和开展评估须并行满足，评估有两条途径。"
     scopeNote := "只核开展评估，不推断评估通过、测评衔接或采购审查。"
     externalFacts := ["该设施的运营者身份、适用规范要求、实际使用、自行开展、委托商用密码检测机构开展。"] },
   fun operator mandated used own delegated =>
     let duty := operator.and mandated
     (duty, withinScope duty (used.and (own.or delegated)))⟩

theorem assessment_iff (o m u a d : FactStatus) :
    (assessment.expected o m u a d).2 = .established ↔
      (o = .established ∧ m = .established) ∧ u = .established ∧
      (a = .established ∨ d = .established) := by
  simp only [assessment, within_iff, FactStatus.and_eq_established_iff, either]

theorem assessment_scope (u a d : FactStatus) :
    (assessment.expected .negated .established u a d).2 = .undetermined ∧
    assessment.expected .established .undetermined u a d = (.undetermined, .undetermined) ∧
    assessment.expected .established .established u .negated .negated =
      (.established, .negated) := by
  cases u <;> cases a <;> cases d <;> decide

/-! ## 进出口与政务服务 -/

/-- 同一商用密码的进口许可、出口管制范围，按此顺序返回。 -/
@[legal_model] def tradeCriteria :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 28 "1"
       "对涉及国家安全、社会公共利益且具有加密保护功能的商用密码实施进口许可，对涉及国家安全、社会公共利益或者中国承担国际义务的商用密码实施出口管制。"
     methods := [.literal]
     conclusion := "国家安全或社会公共利益构成共同事由。进口另须加密保护功能，出口另有中国承担国际义务这一独立事由。"
     scopeNote := "仅核第一款事由，不判清单归属、发证机关或实际许可。"
     externalFacts := ["国家安全、社会公共利益、加密保护功能、中国承担国际义务。"] },
   fun security publicInterest encryption treaty =>
     let shared := security.or publicInterest
     (shared.and encryption, shared.or treaty)⟩

@[legal_model] def trade :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 28 "2"
       "大众消费类产品所采用的商用密码不实行进口许可和出口管制制度。"
     methods := [.literal, .systematic]
     supporting := [⟨tradeCriteria.reading.source, .relatedProvision, "例外所作用的两项制度"⟩]
     conclusion := "同一消费类例外分别限制进口和出口。例外待核时不能肯定适用。"
     scopeNote := "仅限本条所列制度的范围，不能据此决定通关。"
     externalFacts := ["是否为大众消费类产品所采用及第一款各事由。"] },
   fun consumer n i e t =>
     let base := tradeCriteria.expected n i e t
     (consumer.not.and base.1, consumer.not.and base.2)⟩

theorem trade_iff (c n i e t : FactStatus) :
    ((trade.expected c n i e t).1 = .established ↔
      c = .negated ∧ (n = .established ∨ i = .established) ∧ e = .established) ∧
    ((trade.expected c n i e t).2 = .established ↔
      c = .negated ∧ ((n = .established ∨ i = .established) ∨ t = .established)) := by
  have hn : c.not = .established ↔ c = .negated := by cases c <;> decide
  simp only [trade, tradeCriteria, FactStatus.and_eq_established_iff, either, hn, and_self]

theorem consumer_override (n i e t : FactStatus) :
    trade.expected .established n i e t = (.negated, .negated) ∧
    trade.expected .undetermined .established i .established t =
      (.undetermined, .undetermined) := by
  cases i <;> cases t <;> constructor <;> rfl

theorem export_only (e t : FactStatus) :
    trade.expected .negated .negated .negated e .established = (.negated, .established) ∧
    trade.expected .negated .negated .established .negated t = (.negated, .established) := by
  cases e <;> cases t <;> decide

/-- 认定对象与认定机关分别核实，输入的机关须是作出该项认定的机关。 -/
@[legal_model] def recognition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_070", "2019-10-26"⟩ 29 "1"
       "国家密码管理部门对采用商用密码技术从事电子政务电子认证服务的机构进行认定"
     methods := [.literal]
     conclusion := "机构须将商用密码技术用于该项电子政务电子认证服务，认定机关限定为国家密码管理部门。"
     scopeNote := "只核对象和认定机关，不决定认定效力或一般电子认证资格。"
     externalFacts := ["机构身份、从事电子政务电子认证服务、该服务采用商用密码技术、国家密码管理部门作出认定。"] },
   fun institution service commercial national =>
     let target := institution.and (service.and commercial)
     (target, withinScope target national)⟩

theorem recognition_iff (i s c n : FactStatus) :
    (recognition.expected i s c n).2 = .established ↔
      (i = .established ∧ s = .established ∧ c = .established) ∧ n = .established := by
  simp only [recognition, within_iff, FactStatus.and_eq_established_iff]

theorem recognition_limits (n : FactStatus) :
    recognition.expected .established .negated .established n = (.negated, .undetermined) ∧
    recognition.expected .established .established .undetermined n =
      (.undetermined, .undetermined) ∧
    (recognition.expected .negated .established .established n).2 = .undetermined := by
  cases n <;> decide

-- 仅改变密级、认证先后或消费类属性，分别核对结果翻转。
example : fit.expected .ordinary .established (some .confidential) = .established ∧
    fit.expected .ordinary .established (some .top) = .negated := by decide

example : productGate.expected ⟨.negated,.established,.negated⟩ .established .established =
    (.established, .established) ∧
    productGate.expected ⟨.negated,.established,.negated⟩ .established .negated =
    (.established, .negated) := by decide

example : trade.expected .negated .established .negated .established .negated =
    (.established, .established) ∧
    trade.expected .established .established .negated .established .negated =
    (.negated, .negated) := by decide

-- 分开检查款次，防止相邻条款错引而计算仍然通过。
example :
    [kinds.reading.source, ceilings.reading.source, secretFit.reading.source,
     fit.reading.source, protection.reading.source, voluntaryProduct.reading.source,
     agencyPractice.reading.source, productGate.reading.source, serviceGate.reading.source,
     assessment.reading.source, tradeCriteria.reading.source, trade.reading.source,
     recognition.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(6,"2"), (7,"1"), (7,"1"), (8,"1"), (14,"1"), (25,"1"), (25,"2"),
     (26,"1"), (26,"2"), (27,"1"), (28,"1"), (28,"2"), (29,"1")] := by decide

/-! ## 逐条原文—规则机器核验投影（第 6–8、14、25–29 条） -/

/-- 第 6–8、14、25–29 条规范分句。 -/
@[legal_model, legal_non_action] inductive CryptographyRegClause where
  | art6Para1ClassifiedMgmt
  | art6Para2ThreeKinds
  | art7Para1StateSecretCeilings
  | art7Para2IsStateSecret
  | art7Para2StrictMgmt
  | art8Para1CommercialScope
  | art8Para2CommercialUse
  | art14Para1EncryptAndAuth
  | art25Para1VoluntarySystem
  | art25Para2AgencyQualAndRules
  | art25Para3AgencyConfidentiality
  | art26Para1ProductCertGate
  | art26Para1AvoidDuplicate
  | art26Para2ServiceCertGate
  | art27Para1CiiUseAndAssess
  | art27Para1AssessCoordination
  | art27Para2CiiSecurityReview
  | art28Para1ImportExportControl
  | art28Para1ControlLists
  | art28Para2ConsumerExemption
  | art29Para1EGovRecognition
  deriving DecidableEq, Repr

@[legal_model] def art6Para1Model : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 6) "1"
    "国家对密码实行分类管理。").literalModel
    "国家对密码实行分类管理。"
    "仅核对第 6 条第 1 款。"
    [.art6Para1ClassifiedMgmt]
@[legal_model] def art6Para1Map : LegalModel.EnumerationMapping art6Para1Model :=
  art6Para1Model.mapSingleExplicit "国家对密码实行分类管理" [.art6Para1ClassifiedMgmt]
@[norm_projection] def art6Para1Projection : LegalModel.EnumerationProjection art6Para1Model :=
  art6Para1Map.statement .other "国家"
    (decode := art6Para1Map.decodeExact "对密码实行分类管理" "国家对密码实行分类管理")

@[legal_model] def art6Para2Model : LegalModel (List CryptographyRegClause) :=
  kinds.reading.source.literalModel
    "密码分为核心密码、普通密码和商用密码。"
    "仅核对第 6 条第 2 款。"
    [.art6Para2ThreeKinds]
@[legal_model] def art6Para2Map : LegalModel.EnumerationMapping art6Para2Model :=
  art6Para2Model.mapSingleExplicit "密码分为核心密码、普通密码和商用密码" [.art6Para2ThreeKinds]
@[norm_projection] def art6Para2Projection : LegalModel.EnumerationProjection art6Para2Model :=
  art6Para2Map.statement .composition "密码"
    (decode := art6Para2Map.decodeExact "分为核心密码、普通密码和商用密码" "密码分为核心密码、普通密码和商用密码")

@[legal_model] def art7Para1Model : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 7) "1"
    "核心密码、普通密码用于保护国家秘密信息，核心密码保护信息的最高密级为绝密级，普通密码保护信息的最高密级为机密级。").literalModel
    "核心密码、普通密码用于保护国家秘密信息并分别对应绝密级、机密级上限。"
    "仅核对第 7 条第 1 款。"
    [.art7Para1StateSecretCeilings]
@[legal_model] def art7Para1Map : LegalModel.EnumerationMapping art7Para1Model :=
  art7Para1Model.mapSingleExplicit "核心密码、普通密码用于保护国家秘密信息，核心密码保护信息的最高密级为绝密级，普通密码保护信息的最高密级为机密级"
  [.art7Para1StateSecretCeilings]
@[norm_projection] def art7Para1Projection : LegalModel.EnumerationProjection art7Para1Model :=
  art7Para1Map.statement .composition "核心密码、普通密码"
    (decode := art7Para1Map.decodeExact
      "用于保护国家秘密信息，核心密码保护信息的最高密级为绝密级，普通密码保护信息的最高密级为机密级"
      "核心密码、普通密码用于保护国家秘密信息，核心密码保护信息的最高密级为绝密级，普通密码保护信息的最高密级为机密级")

@[legal_model] def art7Para2SecretModel : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 7) "2"
    "核心密码、普通密码属于国家秘密。").literalModel
    "核心密码、普通密码属于国家秘密。"
    "仅核对第 7 条第 2 款第 1 句。"
    [.art7Para2IsStateSecret]
@[legal_model] def art7Para2SecretMap : LegalModel.EnumerationMapping art7Para2SecretModel :=
  art7Para2SecretModel.mapSingleExplicit "核心密码、普通密码属于国家秘密" [.art7Para2IsStateSecret]
@[norm_projection] def art7Para2SecretProjection : LegalModel.EnumerationProjection art7Para2SecretModel :=
  art7Para2SecretMap.statement .composition "核心密码、普通密码"
    (decode := art7Para2SecretMap.decodeExact "属于国家秘密" "核心密码、普通密码属于国家秘密")

@[legal_model] def art7Para2MgmtModel : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 7) "2"
    "密码管理部门依照本法和有关法律、行政法规、国家有关规定对核心密码、普通密码实行严格统一管理。").literalModel
    "密码管理部门对核心密码、普通密码实行严格统一管理。"
    "仅核对第 7 条第 2 款第 2 句。"
    [.art7Para2StrictMgmt]
@[legal_model] def art7Para2MgmtMap : LegalModel.EnumerationMapping art7Para2MgmtModel :=
  art7Para2MgmtModel.mapSingleExplicit "密码管理部门依照本法和有关法律、行政法规、国家有关规定对核心密码、普通密码实行严格统一管理" [.art7Para2StrictMgmt]
@[norm_projection] def art7Para2MgmtProjection : LegalModel.EnumerationProjection art7Para2MgmtModel :=
  art7Para2MgmtMap.statement .authority "密码管理部门"
    (decode := art7Para2MgmtMap.decodeExact
      "依照本法和有关法律、行政法规、国家有关规定对核心密码、普通密码实行严格统一管理"
      "密码管理部门依照本法和有关法律、行政法规、国家有关规定对核心密码、普通密码实行严格统一管理")

@[legal_model] def art8Para1Model : LegalModel (List CryptographyRegClause) :=
  fit.reading.source.literalModel
    "商用密码用于保护不属于国家秘密的信息。"
    "仅核对第 8 条第 1 款。"
    [.art8Para1CommercialScope]
@[legal_model] def art8Para1Map : LegalModel.EnumerationMapping art8Para1Model :=
  art8Para1Model.mapSingleExplicit "商用密码用于保护不属于国家秘密的信息" [.art8Para1CommercialScope]
@[norm_projection] def art8Para1Projection : LegalModel.EnumerationProjection art8Para1Model :=
  art8Para1Map.statement .composition "商用密码"
    (decode := art8Para1Map.decodeExact "用于保护不属于国家秘密的信息" "商用密码用于保护不属于国家秘密的信息")

@[legal_model] def art8Para2Model : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 8) "2"
    "公民、法人和其他组织可以依法使用商用密码保护网络与信息安全。").literalModel
    "公民、法人和其他组织可以依法使用商用密码保护网络与信息安全。"
    "仅核对第 8 条第 2 款。"
    [.art8Para2CommercialUse]
@[legal_model] def art8Para2Map : LegalModel.EnumerationMapping art8Para2Model :=
  art8Para2Model.mapSingleExplicit "公民、法人和其他组织可以依法使用商用密码保护网络与信息安全" [.art8Para2CommercialUse]
@[norm_projection] def art8Para2Projection : LegalModel.EnumerationProjection art8Para2Model :=
  art8Para2Map.statement .permission "公民、法人和其他组织"
    (decode := art8Para2Map.decodeExact
      "可以依法使用商用密码保护网络与信息安全"
      "公民、法人和其他组织可以依法使用商用密码保护网络与信息安全")

@[legal_model] def art14Para1Model : LegalModel (List CryptographyRegClause) :=
  protection.reading.source.literalModel
    "通信传递国家秘密信息及存储处理国家秘密信息系统应当使用核心密码、普通密码进行加密保护和安全认证。"
    "仅核对第 14 条第 1 款。"
    [.art14Para1EncryptAndAuth]
@[legal_model] def art14Para1Map : LegalModel.EnumerationMapping art14Para1Model :=
  art14Para1Model.mapSingleExplicit "在有线、无线通信中传递的国家秘密信息，以及存储、处理国家秘密信息的信息系统，应当依照法律、行政法规和国家有关规定使用核心密码、普通密码进行加密保护、安全认证"
  [.art14Para1EncryptAndAuth]
@[norm_projection] def art14Para1Projection : LegalModel.EnumerationProjection art14Para1Model :=
  art14Para1Map.statement .duty "传递国家秘密信息的单位及存储、处理国家秘密信息的信息系统运营者"
    (decode := art14Para1Map.decodeExact
      "使用核心密码、普通密码进行加密保护、安全认证"
      "在有线、无线通信中传递的国家秘密信息，以及存储、处理国家秘密信息的信息系统，应当依照法律、行政法规和国家有关规定使用核心密码、普通密码进行加密保护、安全认证")
    (prerequisites := ["在有线、无线通信中传递的国家秘密信息，以及存储、处理国家秘密信息的信息系统"])

@[legal_model] def art25Para1Model : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 25) "1"
    "国家推进商用密码检测认证体系建设，制定商用密码检测认证技术规范、规则，鼓励商用密码从业单位自愿接受商用密码检测认证，提升市场竞争力。").literalModel
    "国家推进商用密码检测认证体系建设并鼓励从业单位自愿接受检测认证。"
    "仅核对第 25 条第 1 款。"
    [.art25Para1VoluntarySystem]
@[legal_model] def art25Para1Map : LegalModel.EnumerationMapping art25Para1Model :=
  art25Para1Model.mapSingleExplicit "国家推进商用密码检测认证体系建设，制定商用密码检测认证技术规范、规则，鼓励商用密码从业单位自愿接受商用密码检测认证，提升市场竞争力"
  [.art25Para1VoluntarySystem]
@[norm_projection] def art25Para1Projection : LegalModel.EnumerationProjection art25Para1Model :=
  art25Para1Map.statement .purpose "国家"
    (decode := art25Para1Map.decodeExact
      "推进商用密码检测认证体系建设，制定技术规范、规则，鼓励从业单位自愿接受检测认证"
      "国家推进商用密码检测认证体系建设，制定商用密码检测认证技术规范、规则，鼓励商用密码从业单位自愿接受商用密码检测认证，提升市场竞争力")

@[legal_model] def art25Para2Model : LegalModel (List CryptographyRegClause) :=
  agencyPractice.reading.source.literalModel
    "商用密码检测、认证机构应当依法取得资质并依照法规、技术规范和规则开展检测认证。"
    "仅核对第 25 条第 2 款。"
    [.art25Para2AgencyQualAndRules]
@[legal_model] def art25Para2Map : LegalModel.EnumerationMapping art25Para2Model :=
  art25Para2Model.mapSingleExplicit "商用密码检测、认证机构应当依法取得相关资质，并依照法律、行政法规的规定和商用密码检测认证技术规范、规则开展商用密码检测认证"
  [.art25Para2AgencyQualAndRules]
@[norm_projection] def art25Para2Projection : LegalModel.EnumerationProjection art25Para2Model :=
  art25Para2Map.statement .duty "商用密码检测、认证机构"
    (decode := art25Para2Map.decodeExact
      "依法取得相关资质，并依照法律、行政法规的规定和商用密码检测认证技术规范、规则开展商用密码检测认证"
      "商用密码检测、认证机构应当依法取得相关资质，并依照法律、行政法规的规定和商用密码检测认证技术规范、规则开展商用密码检测认证")

@[legal_model] def art25Para3Model : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 25) "3"
    "商用密码检测、认证机构应当对其在商用密码检测认证中所知悉的国家秘密和商业秘密承担保密义务。").literalModel
    "商用密码检测、认证机构应当对知悉的国家秘密和商业秘密承担保密义务。"
    "仅核对第 25 条第 3 款。"
    [.art25Para3AgencyConfidentiality]
@[legal_model] def art25Para3Map : LegalModel.EnumerationMapping art25Para3Model :=
  art25Para3Model.mapSingleExplicit "商用密码检测、认证机构应当对其在商用密码检测认证中所知悉的国家秘密和商业秘密承担保密义务" [.art25Para3AgencyConfidentiality]
@[norm_projection] def art25Para3Projection : LegalModel.EnumerationProjection art25Para3Model :=
  art25Para3Map.statement .duty "商用密码检测、认证机构"
    (decode := art25Para3Map.decodeExact
      "对其在商用密码检测认证中所知悉的国家秘密和商业秘密承担保密义务"
      "商用密码检测、认证机构应当对其在商用密码检测认证中所知悉的国家秘密和商业秘密承担保密义务")

@[legal_model] def art26Para1GateModel : LegalModel (List CryptographyRegClause) :=
  productGate.reading.source.literalModel
    "涉及国家安全、国计民生、社会公共利益的商用密码产品应当列入目录并经合格机构检测认证合格后方可销售或提供。"
    "仅核对第 26 条第 1 款第 1 句。"
    [.art26Para1ProductCertGate]
@[legal_model] def art26Para1GateMap : LegalModel.EnumerationMapping art26Para1GateModel :=
  art26Para1GateModel.mapSingleExplicit "涉及国家安全、国计民生、社会公共利益的商用密码产品，应当依法列入网络关键设备和网络安全专用产品目录，由具备资格的机构检测认证合格后，方可销售或者提供"
  [.art26Para1ProductCertGate]
@[norm_projection] def art26Para1GateProjection : LegalModel.EnumerationProjection art26Para1GateModel :=
  art26Para1GateMap.statement .duty "商用密码产品生产者、销售者或提供者"
    (decode := art26Para1GateMap.decodeExact
      "涉及国家安全、国计民生、社会公共利益的商用密码产品应当依法列入网络关键设备和网络安全专用产品目录，由具备资格的机构检测认证合格后，方可销售或者提供"
      "涉及国家安全、国计民生、社会公共利益的商用密码产品，应当依法列入网络关键设备和网络安全专用产品目录，由具备资格的机构检测认证合格后，方可销售或者提供")
    (prerequisites := ["产品涉及国家安全、国计民生、社会公共利益"])

@[legal_model] def art26Para1AvoidModel : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 26) "1"
    "商用密码产品检测认证适用《中华人民共和国网络安全法》的有关规定，避免重复检测认证。").literalModel
    "商用密码产品检测认证适用网络安全法有关规定，避免重复检测认证。"
    "仅核对第 26 条第 1 款第 2 句。"
    [.art26Para1AvoidDuplicate]
@[legal_model] def art26Para1AvoidMap : LegalModel.EnumerationMapping art26Para1AvoidModel :=
  art26Para1AvoidModel.mapSingleExplicit "商用密码产品检测认证适用《中华人民共和国网络安全法》的有关规定，避免重复检测认证" [.art26Para1AvoidDuplicate]
@[norm_projection] def art26Para1AvoidProjection : LegalModel.EnumerationProjection art26Para1AvoidModel :=
  art26Para1AvoidMap.statement .exemption "商用密码产品检测认证"
    (decode := art26Para1AvoidMap.decodeExact
      "适用《中华人民共和国网络安全法》的有关规定，避免重复检测认证"
      "商用密码产品检测认证适用《中华人民共和国网络安全法》的有关规定，避免重复检测认证")

@[legal_model] def art26Para2Model : LegalModel (List CryptographyRegClause) :=
  serviceGate.reading.source.literalModel
    "商用密码服务使用网络关键设备和网络安全专用产品的应当经商用密码认证机构认证合格。"
    "仅核对第 26 条第 2 款。"
    [.art26Para2ServiceCertGate]
@[legal_model] def art26Para2Map : LegalModel.EnumerationMapping art26Para2Model :=
  art26Para2Model.mapSingleExplicit "商用密码服务使用网络关键设备和网络安全专用产品的，应当经商用密码认证机构对该商用密码服务认证合格" [.art26Para2ServiceCertGate]
@[norm_projection] def art26Para2Projection : LegalModel.EnumerationProjection art26Para2Model :=
  art26Para2Map.statement .duty "商用密码服务提供者"
    (prerequisites := ["商用密码服务使用网络关键设备和网络安全专用产品"])

@[legal_model] def art27Para1AssessModel : LegalModel (List CryptographyRegClause) :=
  assessment.reading.source.literalModel
    "关键信息基础设施运营者应当按要求使用商用密码保护并自行或委托检测机构开展安全性评估。"
    "仅核对第 27 条第 1 款第 1 句。"
    [.art27Para1CiiUseAndAssess]
@[legal_model] def art27Para1AssessMap : LegalModel.EnumerationMapping art27Para1AssessModel :=
  art27Para1AssessModel.mapSingleExplicit "法律、行政法规和国家有关规定要求使用商用密码进行保护的关键信息基础设施，其运营者应当使用商用密码进行保护，自行或者委托商用密码检测机构开展商用密码应用安全性评估"
  [.art27Para1CiiUseAndAssess]
@[norm_projection] def art27Para1AssessProjection : LegalModel.EnumerationProjection art27Para1AssessModel :=
  art27Para1AssessMap.statement .duty "关键信息基础设施的运营者"
    (decode := art27Para1AssessMap.decodeExact
      "使用商用密码进行保护，自行或者委托商用密码检测机构开展商用密码应用安全性评估"
      "法律、行政法规和国家有关规定要求使用商用密码进行保护的关键信息基础设施，其运营者应当使用商用密码进行保护，自行或者委托商用密码检测机构开展商用密码应用安全性评估")
    (prerequisites := ["法律、行政法规和国家有关规定要求使用商用密码进行保护"])

@[legal_model] def art27Para1CoordModel : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 27) "1"
    "商用密码应用安全性评估应当与关键信息基础设施安全检测评估、网络安全等级测评制度相衔接，避免重复评估、测评。").literalModel
    "商用密码应用安全性评估应当与关键信息基础设施安全检测评估、等保测评相衔接。"
    "仅核对第 27 条第 1 款第 2 句。"
    [.art27Para1AssessCoordination]
@[legal_model] def art27Para1CoordMap : LegalModel.EnumerationMapping art27Para1CoordModel :=
  art27Para1CoordModel.mapSingleExplicit "商用密码应用安全性评估应当与关键信息基础设施安全检测评估、网络安全等级测评制度相衔接，避免重复评估、测评"
  [.art27Para1AssessCoordination]
@[norm_projection] def art27Para1CoordProjection : LegalModel.EnumerationProjection art27Para1CoordModel :=
  art27Para1CoordMap.statement .procedure "商用密码应用安全性评估"
    (decode := art27Para1CoordMap.decodeExact
      "应当与关键信息基础设施安全检测评估、网络安全等级测评制度相衔接，避免重复评估、测评"
      "商用密码应用安全性评估应当与关键信息基础设施安全检测评估、网络安全等级测评制度相衔接，避免重复评估、测评")

@[legal_model] def art27Para2Model : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 27) "2"
    "关键信息基础设施的运营者采购涉及商用密码的网络产品和服务，可能影响国家安全的，应当按照《中华人民共和国网络安全法》的规定，通过国家网信部门会同国家密码管理部门等有关部门组织的国家安全审查。").literalModel
    "关键信息基础设施运营者采购涉商用密码产品服务可能影响国家安全的应当通过国家安全审查。"
    "仅核对第 27 条第 2 款。"
    [.art27Para2CiiSecurityReview]
@[legal_model] def art27Para2Map : LegalModel.EnumerationMapping art27Para2Model :=
  art27Para2Model.mapSingleExplicit "关键信息基础设施的运营者采购涉及商用密码的网络产品和服务，可能影响国家安全的，应当按照《中华人民共和国网络安全法》的规定，通过国家网信部门会同国家密码管理部门等有关部门组织的国家安全审查"
  [.art27Para2CiiSecurityReview]
@[norm_projection] def art27Para2Projection : LegalModel.EnumerationProjection art27Para2Model :=
  art27Para2Map.statement .duty "关键信息基础设施的运营者"
    (decode := art27Para2Map.decodeExact
      "采购涉及商用密码的网络产品和服务，可能影响国家安全的，应当按照《中华人民共和国网络安全法》的规定，通过国家网信部门会同国家密码管理部门等有关部门组织的国家安全审查"
      "关键信息基础设施的运营者采购涉及商用密码的网络产品和服务，可能影响国家安全的，应当按照《中华人民共和国网络安全法》的规定，通过国家网信部门会同国家密码管理部门等有关部门组织的国家安全审查")
    (prerequisites := ["采购涉及商用密码的网络产品和服务", "可能影响国家安全"])

@[legal_model] def art28Para1ControlModel : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 28) "1"
    "国务院商务主管部门、国家密码管理部门依法对涉及国家安全、社会公共利益且具有加密保护功能的商用密码实施进口许可，对涉及国家安全、社会公共利益或者中国承担国际义务的商用密码实施出口管制。").literalModel
    "国务院商务主管部门、国家密码管理部门依法对商用密码实施进口许可和出口管制。"
    "仅核对第 28 条第 1 款第 1 句。"
    [.art28Para1ImportExportControl]
@[legal_model] def art28Para1ControlMap : LegalModel.EnumerationMapping art28Para1ControlModel :=
  art28Para1ControlModel.mapSingleExplicit "国务院商务主管部门、国家密码管理部门依法对涉及国家安全、社会公共利益且具有加密保护功能的商用密码实施进口许可，对涉及国家安全、社会公共利益或者中国承担国际义务的商用密码实施出口管制"
  [.art28Para1ImportExportControl]
@[norm_projection] def art28Para1ControlProjection : LegalModel.EnumerationProjection art28Para1ControlModel :=
  art28Para1ControlMap.statement .authority "国务院商务主管部门、国家密码管理部门"
    (decode := art28Para1ControlMap.decodeExact
      "依法对涉及国家安全、社会公共利益且具有加密保护功能的商用密码实施进口许可，对涉及国家安全、社会公共利益或者中国承担国际义务的商用密码实施出口管制"
      "国务院商务主管部门、国家密码管理部门依法对涉及国家安全、社会公共利益且具有加密保护功能的商用密码实施进口许可，对涉及国家安全、社会公共利益或者中国承担国际义务的商用密码实施出口管制")

@[legal_model] def art28Para1ListModel : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 28) "1"
    "商用密码进口许可清单和出口管制清单由国务院商务主管部门会同国家密码管理部门和海关总署制定并公布。").literalModel
    "商用密码进口许可清单和出口管制清单由国务院商务主管部门会同国家密码管理部门和海关总署制定并公布。"
    "仅核对第 28 条第 1 款第 2 句。"
    [.art28Para1ControlLists]
@[legal_model] def art28Para1ListMap : LegalModel.EnumerationMapping art28Para1ListModel :=
  art28Para1ListModel.mapSingleExplicit "商用密码进口许可清单和出口管制清单由国务院商务主管部门会同国家密码管理部门和海关总署制定并公布" [.art28Para1ControlLists]
@[norm_projection] def art28Para1ListProjection : LegalModel.EnumerationProjection art28Para1ListModel :=
  art28Para1ListMap.statement .procedure "国务院商务主管部门会同国家密码管理部门和海关总署"
    (decode := art28Para1ListMap.decodeExact
      "制定并公布商用密码进口许可清单和出口管制清单"
      "商用密码进口许可清单和出口管制清单由国务院商务主管部门会同国家密码管理部门和海关总署制定并公布")

@[legal_model] def art28Para2Model : LegalModel (List CryptographyRegClause) :=
  trade.reading.source.literalModel
    "大众消费类产品所采用的商用密码不实行进口许可和出口管制制度。"
    "仅核对第 28 条第 2 款。"
    [.art28Para2ConsumerExemption]
@[legal_model] def art28Para2Map : LegalModel.EnumerationMapping art28Para2Model :=
  art28Para2Model.mapSingleExplicit "大众消费类产品所采用的商用密码不实行进口许可和出口管制制度" [.art28Para2ConsumerExemption]
@[norm_projection] def art28Para2Projection : LegalModel.EnumerationProjection art28Para2Model :=
  art28Para2Map.statement .exemption "大众消费类产品所采用的商用密码"
    (decode := art28Para2Map.decodeExact "不实行进口许可和出口管制制度" "大众消费类产品所采用的商用密码不实行进口许可和出口管制制度")

@[legal_model] def art29Para1Model : LegalModel (List CryptographyRegClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_070", "2019-10-26"⟩ (.ordinary 29) "1"
    "国家密码管理部门对采用商用密码技术从事电子政务电子认证服务的机构进行认定，会同有关部门负责政务活动中使用电子签名、数据电文的管理。").literalModel
    "国家密码管理部门认定电子政务电子认证服务机构并会同有关部门负责政务电子签名、数据电文管理。"
    "仅核对第 29 条第 1 款。"
    [.art29Para1EGovRecognition]
@[legal_model] def art29Para1Map : LegalModel.EnumerationMapping art29Para1Model :=
  art29Para1Model.mapSingleExplicit "国家密码管理部门对采用商用密码技术从事电子政务电子认证服务的机构进行认定，会同有关部门负责政务活动中使用电子签名、数据电文的管理"
  [.art29Para1EGovRecognition]
@[norm_projection] def art29Para1Projection : LegalModel.EnumerationProjection art29Para1Model :=
  art29Para1Map.statement .authority "国家密码管理部门"
    (decode := art29Para1Map.decodeExact
      "对采用商用密码技术从事电子政务电子认证服务的机构进行认定，会同有关部门负责政务活动中使用电子签名、数据电文的管理"
      "国家密码管理部门对采用商用密码技术从事电子政务电子认证服务的机构进行认定，会同有关部门负责政务活动中使用电子签名、数据电文的管理")

end CnLaw.Semantics.Cryptography.Regulation
