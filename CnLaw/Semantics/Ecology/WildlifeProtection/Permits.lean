import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国野生动物保护法》猎捕、人工繁育、交易与禁食
2022-12-30 修订，2023-05-01 施行。https://www.forestry.gov.cn/c/www/gklcfl/300028.jhtml
第20–22条查猎捕限制和申请，第25条查繁育手续，第28–29条比较交易路径，
第31条区分食用与为食用实施的行为。每次核同一对象、同一行为环节。
FactStatus 表示事实成立、否定或未核定（含证据冲突）。各项结果只判断所述条件。
-/

namespace CnLaw.Semantics.WildlifeProtection.Permits
open CnLaw CnLaw.Organization

/-! ### 猎捕禁令与申请去向 -/

@[legal_model, legal_non_action] inductive Restriction where
  | reserve | zone | period
  deriving DecidableEq

@[legal_model] def restrictions : LegalModel (List Restriction) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 20 "1"
        "在自然保护地和禁猎（渔）区、禁猎（渔）期内，禁止猎捕以及其他妨碍野生动物生息繁衍的活动，但法律法规另有规定的除外。"
     methods := [.literal]
     conclusion := "各限制独立触发，不要求禁猎区与禁猎期同时成立。"
     scopeNote := "仅核本款列举的范围。" },
   [.reserve, .zone, .period]⟩

@[legal_model] def restrictionsTerms : LegalModel.EnumerationMapping restrictions :=
  { entries := [("自然保护地", [.reserve]), ("禁猎（渔）区", [.zone]), ("禁猎（渔）期", [.period])] }

@[legal_model] def huntingBars : LegalModel ((Restriction → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := restrictions.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_008", "2023-05-01"⟩ 20 "2"
        "野生动物迁徙洄游期间，在前款规定区域外的迁徙洄游通道内，禁止猎捕并严格限制其他妨碍野生动物生息繁衍的活动。县级以上人民政府或者其野生动物保护主管部门应当规定并公布迁徙洄游通道的范围以及妨碍野生动物生息繁衍活动的内容。", .relatedProvision, "独立的区外通道禁令。"⟩]
     conclusion := "第一款另有规定只影响第一款。第二款另查迁徙洄游期间和前款区域外通道，禁猎期本身不是区域。"
     scopeNote := "分别输出两款猎捕禁令。其他干扰活动和通道公告不在判断内。"
     externalFacts := ["同一地点的保护地、禁区、禁期状态，适用的法律法规例外，迁徙洄游期间及通道范围。"] },
   fun atRisk exception migrating corridor =>
     let area := (atRisk .reserve).or (atRisk .zone)
     ((area.or (atRisk .period)).and exception.not,
      (area.not.and migrating).and corridor)⟩

/-- 区外通道中的迁徙期猎捕，即使第一款有例外，第二款仍独立禁止。 -/
theorem corridor_independent (period exception : FactStatus) :
    (huntingBars.expected (fun | .period => period | _ => .negated)
      exception .established .established).2 = .established := by rfl

theorem period_exception (e : FactStatus) :
    (huntingBars.expected (fun | .period => .established | _ => .negated)
      e .negated .negated).1 = e.not := FactStatus.established_and _

example : huntingBars.expected (fun | .zone => .established | _ => .negated)
    .negated .established .established = (.established, .negated) := by decide

@[legal_model, legal_non_action] inductive Grade where
  | first | second
  deriving DecidableEq

@[legal_model] def grades : LegalModel (List Grade) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 21 "2"
        "因科学研究、种群调控、疫源疫病监测或者其他特殊情况，需要猎捕国家一级保护野生动物的，应当向国务院野生动物保护主管部门申请特许猎捕证；需要猎捕国家二级保护野生动物的，应当向省、自治区、直辖市人民政府野生动物保护主管部门申请特许猎捕证。"
     methods := [.literal]
     conclusion := "保护级别决定特许猎捕证的申请去向。"
     scopeNote := "仅核本款列举的范围。" },
   [.first, .second]⟩

@[legal_model] def gradesTerms : LegalModel.EnumerationMapping grades :=
  { entries := [("国家一级保护野生动物", [.first]), ("国家二级保护野生动物", [.second])] }

@[legal_model, legal_non_action] inductive HuntGround where
  | research | control | monitoring | other
  deriving DecidableEq

@[legal_model] def huntGrounds : LegalModel (List HuntGround) :=
  ⟨{ source := grades.reading.source
     methods := [.literal]
     conclusion := "其他特殊情况须另行认定，不能从未列名推出成立。"
     scopeNote := "仅核本款列举的范围。" },
   [.research, .control, .monitoring, .other]⟩

@[legal_model] def huntGroundsTerms : LegalModel.EnumerationMapping huntGrounds :=
  { entries := [("科学研究", [.research]), ("种群调控", [.control]), ("疫源疫病监测", [.monitoring]), ("其他特殊情况", [.other])] }

@[legal_model] def specialApplication : LegalModel (Option Grade → (HuntGround → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := grades.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_008", "2023-05-01"⟩ 21 "1"
        "禁止猎捕、杀害国家重点保护野生动物。", .relatedProvision, "一般禁令下仅核猎捕申请。"⟩]
     conclusion := "特殊原因与猎捕需要共同触发申请。依次查国务院、省级人民政府的野生动物保护主管部门。"
     scopeNote := "限国家重点保护动物。只给申请义务，不从申请或持证推定可猎捕。"
     externalFacts := ["经核定的级别、各特殊原因和相应需要。级别不明或证据冲突用 none。"] },
   fun grade grounds need =>
     let trigger := need.and (huntGrounds.expected.foldl (fun a g => a.or (grounds g)) .negated)
     match grade with
     | some .first => (trigger, .negated)
     | some .second => (.negated, trigger)
     | none => (trigger.and .undetermined, trigger.and .undetermined)⟩

/-- 一项原因已足，其他原因未确定不改变申请去向。 -/
theorem application_split (g : HuntGround → FactStatus) (h : g .research = .established) :
    specialApplication.expected (some .first) g .established = (.established, .negated) ∧
    specialApplication.expected (some .second) g .established = (.negated, .established) := by
  simp [specialApplication, huntGrounds, h, FactStatus.or, FactStatus.and]

theorem grade_unknown (g : HuntGround → FactStatus) (n : FactStatus) :
    (specialApplication.expected none g n).1 ≠ .established ∧
    (specialApplication.expected none g n).2 ≠ .established := by
  exact ⟨(FactStatus.and_undetermined_not_established _).1,
    (FactStatus.and_undetermined_not_established _).1⟩

example : specialApplication.expected (some .second) (fun _ => .negated) .established =
    (.negated, .negated) := by decide

@[legal_model, legal_non_action] inductive Listing where
  | valued | local
  deriving DecidableEq

@[legal_model] def ordinaryObjects : LegalModel (List Listing) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 22 "1"
        "猎捕有重要生态、科学、社会价值的陆生野生动物和地方重点保护野生动物的，应当依法取得县级以上地方人民政府野生动物保护主管部门核发的狩猎证，并服从猎捕量限额管理。"
     methods := [.literal]
     conclusion := "两类名录任一命中即适用，允许重合。"
     scopeNote := "仅核本款列举的范围。" },
   [.valued, .local]⟩

@[legal_model] def ordinaryObjectsTerms : LegalModel.EnumerationMapping ordinaryObjects :=
  { entries := [("有重要生态、科学、社会价值的陆生野生动物", [.valued]), ("地方重点保护野生动物", [.local])] }

@[legal_model] def ordinaryHunt : LegalModel ((Listing → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ordinaryObjects.reading.source
     methods := [.literal]
     conclusion := "对任一所列对象，县级以上地方人民政府野生动物保护主管部门核发的证件与服从限额缺一不可。"
     scopeNote := "仅判本条对象和两项要求同时成立。县级包括在内，未命中不判断其他规则。"
     externalFacts := ["两名录资格、本次有效狩猎证及服从猎捕量限额。"] },
   fun listed certificate quota =>
     ((listed .valued).or (listed .local)).and (certificate.and quota)⟩

theorem certificate_and_quota (l : Listing → FactStatus) (c q : FactStatus) :
    ordinaryHunt.expected l c q = .established ↔
      (l .valued = .established ∨ l .local = .established) ∧
        c = .established ∧ q = .established := by
  simp only [ordinaryHunt, FactStatus.and_eq_established_iff]
  cases l .valued <;> cases l .local <;> simp [FactStatus.or]

/-! ### 批准机关另有规定时，仍核实相应批准 -/

/-- 每次只查一个事项。另定机关未明时不选择默认机关。 -/
@[legal_model] structure Approval where
  redirected : FactStatus
  provincial : FactStatus
  designated : FactStatus

@[legal_model] def Approval.valid (a : Approval) : FactStatus :=
  match a.redirected with
  | .established => a.designated
  | .negated => a.provincial
  | .undetermined => .undetermined

@[legal_model] def breeding : LegalModel (Approval → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 25 "2"
        "人工繁育国家重点保护野生动物实行许可制度。人工繁育国家重点保护野生动物的，应当经省、自治区、直辖市人民政府野生动物保护主管部门批准，取得人工繁育许可证，但国务院对批准机关另有规定的除外。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_008", "2023-05-01"⟩ 25 "3"
        "人工繁育有重要生态、科学、社会价值的陆生野生动物的，应当向县级人民政府野生动物保护主管部门备案。", .relatedProvision, "县级人民政府野生动物保护主管部门受理备案。"⟩]
     conclusion := "依次输出国家重点保护动物的批准及持证条件、三有陆生动物的县级备案条件。另定批准机关不免证。"
     scopeNote := "分别代入对应对象，不把地方重点身份单独当作三有资格。"
     externalFacts := ["国务院有无另定批准机关、相应批准、许可证及县级备案。"] },
   fun a permit filed => (a.valid.and permit, filed)⟩

theorem changed_authority (p d permit filed : FactStatus) :
    breeding.expected ⟨.established, p, d⟩ permit filed = (d.and permit, filed) ∧
    breeding.expected ⟨.negated, p, d⟩ permit filed = (p.and permit, filed) ∧
    (breeding.expected ⟨.undetermined, p, d⟩ .established filed).1 = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem filing_cannot_replace_permit (a : Approval) :
    breeding.expected a .negated .established = (.negated, .established) := by
  change (a.valid.and .negated, FactStatus.established) = _
  cases a.valid <;> rfl

/-! ### 同一笔交易中的来源、批准与标识 -/

@[legal_model, legal_action] inductive Transaction where
  | sale | purchase | use
  deriving DecidableEq

@[legal_model] def transactions : LegalModel (List Transaction) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 28 "1"
        "禁止出售、购买、利用国家重点保护野生动物及其制品。"
     methods := [.literal]
     conclusion := "国家重点保护对象及制品的一般禁令涵盖三种行为。"
     scopeNote := "仅核本款列举的范围。" },
   [.sale, .purchase, .use]⟩

@[legal_model] def transactionsTerms : LegalModel.EnumerationMapping transactions :=
  { entries := [("出售", [.sale]), ("购买", [.purchase]), ("利用", [.use])] }

@[legal_model] def regularActs : LegalModel (List Transaction) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 28 "2"
        "因科学研究、人工繁育、公众展示展演、文物保护或者其他特殊情况，需要出售、购买、利用国家重点保护野生动物及其制品的，应当经省、自治区、直辖市人民政府野生动物保护主管部门批准，并按照规定取得和使用专用标识，保证可追溯，但国务院对批准机关另有规定的除外。"
     methods := [.literal]
     conclusion := "特殊需要审批路径覆盖三种行为。"
     scopeNote := "仅核本款列举的范围。" },
   [.sale, .purchase, .use]⟩

@[legal_model] def regularActsTerms : LegalModel.EnumerationMapping regularActs :=
  { entries := [("出售", [.sale]), ("购买", [.purchase]), ("利用", [.use])] }

@[legal_model] def originActs : LegalModel (List Transaction) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 28 "3"
        "出售、利用有重要生态、科学、社会价值的陆生野生动物和地方重点保护野生动物及其制品的，应当提供狩猎、人工繁育、进出口等合法来源证明。"
     methods := [.literal]
     conclusion := "本款来源证明义务只列出售、利用。"
     scopeNote := "仅核本款列举的范围。" },
   [.sale, .use]⟩

@[legal_model] def originActsTerms : LegalModel.EnumerationMapping originActs :=
  { entries := [("出售", [.sale]), ("利用", [.use])] }

@[legal_model] def markedActs : LegalModel (List Transaction) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 29 "1"
        "对人工繁育技术成熟稳定的国家重点保护野生动物或者有重要生态、科学、社会价值的陆生野生动物，经科学论证评估，纳入国务院野生动物保护主管部门制定的人工繁育国家重点保护野生动物名录或者有重要生态、科学、社会价值的陆生野生动物名录，并适时调整。对列入名录的野生动物及其制品，可以凭人工繁育许可证或者备案，按照省、自治区、直辖市人民政府野生动物保护主管部门或者其授权的部门核验的年度生产数量直接取得专用标识，凭专用标识出售和利用，保证可追溯。"
     methods := [.literal]
     conclusion := "凭标识路径未列购买。"
     scopeNote := "仅核本款列举的范围。" },
   [.sale, .use]⟩

@[legal_model] def markedActsTerms : LegalModel.EnumerationMapping markedActs :=
  { entries := [("出售", [.sale]), ("利用", [.use])] }

@[legal_model] def concepts : LegalModel (Transaction → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := transactions.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨regularActs.reading.source, .relatedProvision, "审批范围。"⟩,
       ⟨originActs.reading.source, .relatedProvision, "来源证明范围。"⟩,
       ⟨markedActs.reading.source, .relatedProvision, "凭标识范围。"⟩]
     conclusion := "三者均为实施行为，具体差别由交易类型保留。"
     scopeNote := "不推出许可。" },
   fun _ => [.conduct]⟩

@[legal_model] def originProof : LegalModel (Transaction → (Listing → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := originActs.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨ordinaryObjects.reading.source, .relatedProvision, "复用相同两类对象。"⟩]
     conclusion := "分别判断来源证明义务及其触发后缺证。狩猎、人工繁育、进出口之外仍可有合法来源。"
     scopeNote := "仅判第三款，不据此豁免其他手续。"
     externalFacts := ["对象所属名录和已提供合法来源证明。"] },
   fun act listed proof =>
     let duty := (FactStatus.ofBool (decide (act ∈ originActs.expected))).and
       ((listed .valued).or (listed .local))
     (duty, duty.and proof.not)⟩

theorem local_source_duty (v : FactStatus) :
    let listed : Listing → FactStatus := fun | .local => .established | .valued => v
    (originProof.expected .sale listed .negated).2 = .established ∧
    (originProof.expected .use listed .negated).2 = .established ∧
    (originProof.expected .purchase listed .negated).1 = .negated := by
  cases v <;> decide

@[legal_model, legal_non_action] inductive Stock where
  | national | valued
  deriving DecidableEq

@[legal_model] def stocks : LegalModel (List Stock) :=
  ⟨{ source := markedActs.reading.source
     methods := [.literal]
     conclusion := "两类人工繁育对象分别适用许可证和备案。"
     scopeNote := "仅核本款列举的范围。" },
   [.national, .valued]⟩

@[legal_model] def stocksTerms : LegalModel.EnumerationMapping stocks :=
  { entries := [("国家重点保护野生动物", [.national]), ("有重要生态、科学、社会价值的陆生野生动物", [.valued])] }

@[legal_model, legal_non_action] inductive Credential where
  | permit | record
  deriving DecidableEq

@[legal_model] def documents : LegalModel (List Credential) :=
  ⟨{ source := markedActs.reading.source
     methods := [.literal]
     conclusion := "按对象匹配证照，不能任意替换。"
     scopeNote := "仅核本款列举的范围。" },
   [.permit, .record]⟩

@[legal_model] def documentsTerms : LegalModel.EnumerationMapping documents :=
  { entries := [("人工繁育许可证", [.permit]), ("备案", [.record])] }

@[legal_model] def requiredDocument : LegalModel (Stock → Credential) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 29 "2"
        "对本法第十条规定的国家重点保护野生动物名录和有重要生态、科学、社会价值的陆生野生动物名录进行调整时，根据有关野外种群保护情况，可以对前款规定的有关人工繁育技术成熟稳定野生动物的人工种群，不再列入国家重点保护野生动物名录和有重要生态、科学、社会价值的陆生野生动物名录，实行与野外种群不同的管理措施，但应当依照本法第二十五条第二款、第三款和本条第一款的规定取得人工繁育许可证或者备案和专用标识。"
     methods := [.literal, .systematic]
     supporting := [⟨breeding.reading.source, .relatedProvision, "国家重点实行许可。"⟩,
       ⟨.inEdition ⟨"cn_07_008", "2023-05-01"⟩ 25 "3"
        "人工繁育有重要生态、科学、社会价值的陆生野生动物的，应当向县级人民政府野生动物保护主管部门备案。", .relatedProvision, "三有实行备案。"⟩,
       ⟨markedActs.reading.source, .relatedProvision, "直接取标时查验相应凭据。"⟩]
     conclusion := "按原保护类别保留相应凭据要求，调出名录不当然免证或免备案。"
     scopeNote := "只确定相应凭据，不判断具体种群已被调出。" },
   fun | .national => .permit | .valued => .record⟩

@[legal_model] def directMark : LegalModel (Stock → (Credential → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := markedActs.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨requiredDocument.reading.source, .relatedProvision, "按第二十五条对应的保护类别分别查证。"⟩]
     conclusion := "已列入相应人工繁育名录、具备相应凭据且符合核验年度数量，方满足直接取标条件。"
     scopeNote := "不从技术成熟推定入录，不从可取标推定已用标。"
     externalFacts := ["对象类别及持有情况、名录资格、省级主管部门或其授权部门核验的年度生产数量是否覆盖本批。"] },
   fun required held listed provincial delegated =>
     (listed.and (held (requiredDocument.expected required))).and (provincial.or delegated)⟩

theorem verified_output (r : Stock) (h : Credential → FactStatus) (l p d : FactStatus) :
    directMark.expected r h l p d = .established ↔
      (l = .established ∧ h (requiredDocument.expected r) = .established) ∧ (p = .established ∨ d = .established) := by
  simp only [directMark, FactStatus.and_eq_established_iff]
  cases p <;> cases d <;> simp [FactStatus.or]

theorem distinct_credentials (p r : FactStatus) :
    let held : Credential → FactStatus := fun | .permit => p | .record => r
    directMark.expected .national held .established .negated .established = p ∧
    directMark.expected .valued held .established .negated .established = r := by
  cases p <;> cases r <;> decide

@[legal_model, legal_non_action] inductive TradeGround where
  | science | breeding | display | heritage | other
  deriving DecidableEq

@[legal_model] def specialGrounds : LegalModel (List TradeGround) :=
  ⟨{ source := regularActs.reading.source
     methods := [.literal]
     conclusion := "各项特殊需要独立核定，兜底项须有依据。"
     scopeNote := "仅核本款列举的范围。" },
   [.science, .breeding, .display, .heritage, .other]⟩

@[legal_model] def specialGroundsTerms : LegalModel.EnumerationMapping specialGrounds :=
  { entries := [("科学研究", [.science]), ("人工繁育", [.breeding]), ("公众展示展演", [.display]), ("文物保护", [.heritage]), ("其他特殊情况", [.other])] }

/-- markRequired 核通常路径下本批是否依法实行标识，markUsed 核实际取用。
permit 为繁育许可证，provincial、delegated 分别核年度数量。 -/
@[legal_model] structure Trade where
  need : TradeGround → FactStatus
  approval : Approval
  markRequired : FactStatus
  traceable : FactStatus
  permit : FactStatus
  listed : FactStatus
  provincial : FactStatus
  delegated : FactStatus
  markUsed : FactStatus

@[legal_auxiliary "仅索引第28条与第29条衔接的候选解释，非法条列举事项，判断规则统一绑定于 nationalTrade"]
inductive MarkReading where
  | independent | replacesApproval | acquisitionOnly
  deriving DecidableEq

@[legal_model] def nationalTrade : LegalModel (MarkReading → Transaction → Trade → FactStatus) :=
  ⟨{ source := regularActs.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨transactions.reading.source, .relatedProvision, "一般禁止。"⟩,
       ⟨markedActs.reading.source, .relatedProvision, "凭标识出售、利用未重列特殊需要和批准，直接一词修饰取标。"⟩,
       ⟨.inEdition ⟨"cn_07_008", "2023-05-01"⟩ 28 "4"
        "实行国家重点保护野生动物和有重要生态、科学、社会价值的陆生野生动物及其制品专用标识的范围和管理办法，由国务院野生动物保护主管部门规定。", .relatedProvision, "具体标识范围依主管部门规定。"⟩]
     conclusion := "通常路径查特殊需要、批准和依规定用标。凭标识出售、利用分别按独立成立、仅免批准、仅简化取标比较。各路径均须可追溯。"
     scopeNote := "仅核国家重点保护对象及制品的手续。购买只走通常路径。三种读法均待法学复核，未认定立法缺陷。"
     externalFacts := ["特殊需要、批准机关和批准、一般标识要求履行、名录与年度核验、凭证、实际取得使用标识和追溯。"] },
   fun reading act f =>
     let need := specialGrounds.expected.foldl (fun a g => a.or (f.need g)) FactStatus.negated
     let approved := need.and f.approval.valid
     let ordinary := approved.and (f.markRequired.not.or f.markUsed)
     let direct := if act ∈ markedActs.expected then
         let eligible := directMark.expected .national (fun | .permit => f.permit | .record => .undetermined)
           f.listed f.provincial f.delegated
         let retained := match reading with
           | .independent => FactStatus.established
           | .replacesApproval => need
           | .acquisitionOnly => approved
         (eligible.and f.markUsed).and retained
       else .negated
     f.traceable.and (ordinary.or direct)⟩

theorem purchase_invariant (r s : MarkReading) (f : Trade) :
    nationalTrade.expected r .purchase f = nationalTrade.expected s .purchase f := by
  rfl

/-- 无特殊需要且未获批准，只有独立读法满足所查条件。 -/
theorem special_need_matters (a : Transaction) (f : Trade) (ha : a = .sale ∨ a = .use)
    (hn : specialGrounds.expected.foldl (fun b g => b.or (f.need g)) FactStatus.negated = .negated)
    (hp : f.approval.valid = .negated) (hl : f.listed = .established) (hc : f.permit = .established)
    (hq : f.provincial = .established ∨ f.delegated = .established)
    (hm : f.markUsed = .established) (ht : f.traceable = .established) :
    nationalTrade.expected .independent a f = .established ∧
    nationalTrade.expected .replacesApproval a f = .negated ∧
    nationalTrade.expected .acquisitionOnly a f = .negated := by
  have hd := (verified_output .national (fun | .permit => f.permit | .record => .undetermined)
    f.listed f.provincial f.delegated).mpr ⟨⟨hl, hc⟩, hq⟩
  have ha' : a ∈ markedActs.expected := by rcases ha with rfl | rfl <;> decide
  simp only [nationalTrade, ha', ite_true, hn, hp, hd, hm, ht]
  exact ⟨rfl, rfl, rfl⟩

/-- 有特殊需要但未获批准，只有仅简化取标的读法不满足所查条件。 -/
theorem separate_approval_matters (a : Transaction) (f : Trade) (ha : a = .sale ∨ a = .use)
    (hn : specialGrounds.expected.foldl (fun b g => b.or (f.need g)) FactStatus.negated = .established)
    (hp : f.approval.valid = .negated) (hl : f.listed = .established) (hc : f.permit = .established)
    (hq : f.provincial = .established ∨ f.delegated = .established)
    (hm : f.markUsed = .established) (ht : f.traceable = .established) :
    nationalTrade.expected .independent a f = .established ∧
    nationalTrade.expected .replacesApproval a f = .established ∧
    nationalTrade.expected .acquisitionOnly a f = .negated := by
  have hd := (verified_output .national (fun | .permit => f.permit | .record => .undetermined)
    f.listed f.provincial f.delegated).mpr ⟨⟨hl, hc⟩, hq⟩
  have ha' : a ∈ markedActs.expected := by rcases ha with rfl | rfl <;> decide
  simp only [nationalTrade, ha', ite_true, hn, hp, hd, hm, ht]
  exact ⟨rfl, rfl, rfl⟩

example : nationalTrade.expected .acquisitionOnly .purchase
    ⟨(fun | .heritage => .established | _ => .negated),
     ⟨.established, .negated, .established⟩, .established, .established,
     .negated, .negated, .negated, .negated, .established⟩ = .established := by decide

theorem missing_trace (r : MarkReading) (a : Transaction) (f : Trade) :
    nationalTrade.expected r a { f with traceable := .negated } = .negated := by
  rfl

/-! ### 食用与为食用猎捕、交易、运输 -/

@[legal_model, legal_non_action] inductive FoodObject where
  | national | valued | otherLand
  deriving DecidableEq

@[legal_model] def foodObjects : LegalModel (List FoodObject) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 31 "1"
        "禁止食用国家重点保护野生动物和国家保护的有重要生态、科学、社会价值的陆生野生动物以及其他陆生野生动物。"
     methods := [.literal]
     conclusion := "第一类未限陆生，后两类涵盖其余陆生野生动物。"
     scopeNote := "仅核本款列举的范围。" },
   [.national, .valued, .otherLand]⟩

@[legal_model] def foodObjectsTerms : LegalModel.EnumerationMapping foodObjects :=
  { entries := [("国家重点保护野生动物", [.national]), ("国家保护的有重要生态、科学、社会价值的陆生野生动物", [.valued]), ("其他陆生野生动物", [.otherLand])] }

@[legal_model, legal_action] inductive FoodAct where
  | hunt | trade | transport
  deriving DecidableEq

@[legal_model] def foodActs : LegalModel (List FoodAct) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 31 "2"
        "禁止以食用为目的猎捕、交易、运输在野外环境自然生长繁殖的前款规定的野生动物。"
     methods := [.literal]
     conclusion := "食用目的和野外自然生长繁殖同时限定三项行为。"
     scopeNote := "仅核本款列举的范围。" },
   [.hunt, .trade, .transport]⟩

@[legal_model] def foodActsTerms : LegalModel.EnumerationMapping foodActs :=
  { entries := [("猎捕", [.hunt]), ("交易", [.trade]), ("运输", [.transport])] }

@[legal_model] def foodConcepts : LegalModel (FoodAct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := foodActs.reading.source
     methods := [.literal]
     conclusion := "共享实施行为这一上位概念，保留三项行为各自身份。"
     scopeNote := "不据此认定交易已发生。" },
   fun _ => [.conduct]⟩

@[legal_model] def foodBans : LegalModel (FactStatus → FactStatus → FactStatus → FoodAct → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := foodObjects.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨foodActs.reading.source, .relatedProvision, "第二款回指第一款并增加目的与来源。"⟩,
       ⟨.inEdition ⟨"cn_07_008", "2023-05-01"⟩ 2 "4"
        "珍贵、濒危的水生野生动物以外的其他水生野生动物的保护，适用《中华人民共和国渔业法》等有关法律的规定。", .relatedProvision, "其他水生动物保护另查渔业法等。"⟩,
       ⟨⟨⟨.pending "wildlife-decision-2020" "全国人民代表大会常务委员会关于全面禁止非法野生动物交易、革除滥食野生动物陋习、切实保障人民群众生命健康安全的决定",
          "2020-02-24", .body, "2.1"⟩,
         "二、全面禁止食用国家保护的“有重要生态、科学、社会价值的陆生野生动物”以及其他陆生野生动物，包括人工繁育、人工饲养的陆生野生动物。"⟩, .companionNorm, "决定第二点明确人工繁育、人工饲养也在内。"⟩,
       ⟨.inEdition ⟨"cn_07_008", "2023-05-01"⟩ 29 "3"
        "对符合《中华人民共和国畜牧法》第十二条第二款规定的陆生野生动物人工繁育种群，经科学论证评估，可以列入畜禽遗传资源目录。", .relatedProvision, "可能列入畜禽遗传资源目录不等于已经列入。"⟩]
     conclusion := "第一项查禁食，第二项查为食用实施所列行为的禁令。只有后者要求在野外环境自然生长繁殖。"
     scopeNote := "仅核野生动物。已转为畜禽或身份不明时不判。非国家重点水生动物未落入两款不表示准许食用。"
     externalFacts := ["野生动物身份、陆生属性、国家重点资格、食用目的和野外环境自然生长繁殖事实。"] },
   fun wildlife land national act purpose wild =>
     if wildlife = .established then
       let covered := national.or land
       let supply := (covered.and purpose).and wild
       (covered, if act ∈ foodActs.expected then supply else .undetermined)
     else (.undetermined, .undetermined)⟩

/-- 人工繁育且已核实不属野外自然生长繁殖的陆生野生动物。 -/
theorem captive_land (n p : FactStatus) (a : FoodAct) :
    foodBans.expected .established .established n a p .negated =
      (.established, .negated) := by
  cases n <;> cases p <;> cases a <;> decide

theorem aquatic_split (a : FoodAct) :
    foodBans.expected .established .negated .established a .established .established =
      (.established, .established) ∧
    foodBans.expected .established .negated .negated a .established .established =
      (.negated, .negated) := by
  cases a <;> decide

theorem supply_iff (l n p w : FactStatus) (a : FoodAct) :
    (foodBans.expected .established l n a p w).2 = .established ↔
      ((n = .established ∨ l = .established) ∧ p = .established) ∧ w = .established := by
  cases a <;> cases n <;> cases l <;> simp [foodBans, foodActs, FactStatus.or,
    FactStatus.and_eq_established_iff]

theorem scope_unresolved (l n p w : FactStatus) (a : FoodAct) :
    foodBans.expected .undetermined l n a p w = (.undetermined, .undetermined) ∧
    foodBans.expected .negated l n a p w = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl⟩

example : foodBans.expected .established .established .negated .trade .established
    .undetermined = (.established, .undetermined) := by decide

-- 法源回归。独立核对主条款及跨款、跨文件援引的条号，避免计算不变而引据错位。
example :
    [restrictions.reading, grades.reading, ordinaryObjects.reading, breeding.reading,
     transactions.reading, regularActs.reading, originActs.reading, markedActs.reading,
     requiredDocument.reading, foodObjects.reading, foodActs.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(20, "1"), (21, "2"), (22, "1"), (25, "2"), (28, "1"), (28, "2"), (28, "3"),
     (29, "1"), (29, "2"), (31, "1"), (31, "2")] := by rfl

example :
    [huntingBars.reading, specialApplication.reading, breeding.reading, requiredDocument.reading,
     nationalTrade.reading, foodBans.reading].map
      (fun r => r.supporting.map (fun s => s.source.provision.article)) =
    [[20], [21], [25], [25, 25, 29], [28, 29, 28], [31, 2, .body, 29]] := by rfl

end CnLaw.Semantics.WildlifeProtection.Permits
