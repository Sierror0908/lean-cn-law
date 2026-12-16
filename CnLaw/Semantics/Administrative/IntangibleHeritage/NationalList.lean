import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》国家级代表性项目推荐、评审与公示
本版自2011-06-01施行。https://zwfw.mct.gov.cn/flagship/zcfg/zcfgDetail?uuid=4

第19至24条。先分清省级推荐、社会建议和多地同时列入，再核专家小组初评、
委员会审议、公示和拟订报批。每次核对同一项目和同一轮次。票数按全体小组
成员核算，公示日数由外部依适用规则核定。
-/

namespace CnLaw.Semantics.IntangibleHeritage.NationalList
open CnLaw CnLaw.Organization

@[legal_source] def recommendation : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-06-01", 19, "1"⟩
  quotation := "省、自治区、直辖市人民政府可以从本省、自治区、直辖市非物质文化遗产代表性项目名录中向国务院文化主管部门推荐列入国家级非物质文化遗产代表性项目名录的项目。推荐时应当提交下列材料：\n（一）项目介绍，包括项目的名称、历史、现状和价值；\n（二）传承情况介绍，包括传承范围、传承谱系、传承人的技艺水平、传承活动的社会影响；\n（三）保护要求，包括保护应当达到的目标和应当采取的措施、步骤、管理制度；\n（四）有助于说明项目的视听资料等材料。"

/-- 四项分别按整项内容核查。末项允许视听资料等有助于说明项目的材料。 -/
@[legal_model] structure Dossier where
  project : FactStatus
  transmission : FactStatus
  protectionPlan : FactStatus
  explanatoryMaterials : FactStatus

/-- 以本省级政府向国务院文化主管部门推荐为场景，分别返回可推荐、
本次推荐时四类材料齐备。第二项不评价项目价值。 -/
@[legal_model] def province : LegalModel (FactStatus → Dossier → FactStatus × FactStatus) :=
  ⟨{ source := recommendation
     methods := [.literal]
     conclusion := "可从本行政区域省级名录中推荐。推荐时项目介绍、传承情况介绍、保护要求和有助说明的材料四项均须提交。"
     scopeNote := "第一项只核项目来源，第二项只核材料。材料欠缺的补正与程序后果另核。"
     externalFacts := ["是否在本省级名录，各项材料是否已提交并具备对应内容。"] },
   fun localEntry d => (localEntry,
     (d.project.and d.transmission).and (d.protectionPlan.and d.explanatoryMaterials))⟩

theorem file_iff (l : FactStatus) (d : Dossier) :
    (province.expected l d).2 = .established ↔
      (d.project = .established ∧ d.transmission = .established) ∧
      d.protectionPlan = .established ∧ d.explanatoryMaterials = .established := by
  simp only [province, FactStatus.and_eq_established_iff]

theorem missing_transmission (p : FactStatus) :
    province.expected .established ⟨.established, .negated, p, .established⟩ =
      (.established, .negated) := by
  cases p <;> rfl

@[legal_source] def proposal : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-06-01", 20, "1"⟩
  quotation := "公民、法人和其他组织认为某项非物质文化遗产体现中华民族优秀传统文化，具有重大历史、文学、艺术、科学价值的，可以向省、自治区、直辖市人民政府或者国务院文化主管部门提出列入国家级非物质文化遗产代表性项目名录的建议。"

/-- 公民、法人或其他组织向法定对象提出建议。belief 是提议人对本条所述
传统文化及重大价值的判断，不能代替评审结论。 -/
@[legal_model] def suggestion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := proposal
     methods := [.literal, .systematic]
     supporting := [⟨recommendation, .relatedProvision, "省级政府推荐时的名录和材料要求只约束该推荐路径。"⟩]
     conclusion := "具备本条所述认识即可向省级人民政府或者国务院文化主管部门提出建议。"
     scopeNote := "核对建议对象与主观认识。建议不等于实际推荐、通过评审或批准列入。"
     externalFacts := ["建议人的认识、拟向省级人民政府或国务院文化主管部门提出。"] },
   fun belief toProvince toMinistry => belief.and (toProvince.or toMinistry)⟩

theorem suggestion_iff (b p m : FactStatus) :
    suggestion.expected b p m = .established ↔
      b = .established ∧ (p = .established ∨ m = .established) := by
  cases b <;> cases p <;> cases m <;> decide

theorem separate_initiators (d : Dossier) :
    (province.expected .negated d).1 = .negated ∧
    suggestion.expected .established .negated .established = .established := by
  exact ⟨rfl, rfl⟩

@[legal_source] def joint : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-06-01", 21, "1"⟩
  quotation := "相同的非物质文化遗产项目，其形式和内涵在两个以上地区均保持完整的，可以同时列入国家级非物质文化遗产代表性项目名录。"

/-- 对一组拟同时列入的地区逐个核验，两个地区均完整即可单独成组核对。 -/
@[legal_model] structure Region where
  formIntact : FactStatus
  substanceIntact : FactStatus

@[legal_model] def parallel : LegalModel (FactStatus → List Region → FactStatus) :=
  ⟨{ source := joint
     methods := [.literal]
     conclusion := "对同一项目，指定组须含至少两个不同地区，每个拟同时列入的地区均须形式和内涵完整。"
     scopeNote := "只判同时列入的许可条件。输入为本次拟同时列入所核地区的完整去重名单，不推出已列入。"
     externalFacts := ["项目同一性及每个地区的形式、内涵是否都完整。"] },
   fun same areas =>
     same.and ((FactStatus.ofBool (decide (2 ≤ areas.length))).and
       (FactStatus.all (areas.map fun r => r.formIntact.and r.substanceIntact)))⟩

theorem region_pair (a b : Region) :
    parallel.expected .established [a,b] = .established ↔
      (a.formIntact = .established ∧ a.substanceIntact = .established) ∧
      (b.formIntact = .established ∧ b.substanceIntact = .established) := by
  simp [parallel, FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.ofBool]

theorem no_pooling :
    let both : Region := ⟨.established, .established⟩
    parallel.expected .established [both] = .negated ∧
    parallel.expected .established [both,both] = .established ∧
    parallel.expected .established [⟨.established,.negated⟩,⟨.negated,.established⟩] =
      .negated := by decide

@[legal_source] def review : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-06-01", 22, "1"⟩
  quotation := "国务院文化主管部门应当组织专家评审小组和专家评审委员会，对推荐或者建议列入国家级非物质文化遗产代表性项目名录的非物质文化遗产项目进行初评和审议。"
@[legal_source] def ballot : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-06-01", 22, "2"⟩
  quotation := "初评意见应当经专家评审小组成员过半数通过。专家评审委员会对初评意见进行审议，提出审议意见。"

/-- 实际进入推荐或建议的项目。与前面的权限区分，不能仅因可能提出而触发。 -/
@[legal_model] def organize : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := review
     methods := [.literal]
     conclusion := "推荐或建议任一实际成立即触发国务院文化主管部门组织小组和委员会进行初评、审议的义务。"
     scopeNote := "两种来源分别核实，不要求同时进入两条路径。"
     externalFacts := ["实际推荐、实际建议的事实及其适用范围。"] },
   fun recommended suggested => recommended.or suggested⟩

theorem suggestion_suffices (r : FactStatus) :
    organize.expected r .established = .established := by cases r <;> rfl

/-- 全部成员数和赞成票数。缺证、空小组及超额票数不产生有效票决判断。 -/
@[legal_model] def majority : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := ballot
     methods := [.literal]
     conclusion := "初评意见需专家评审小组全体成员过半数通过。缺席、弃权不从分母扣除。"
     scopeNote := "不把小组表决比例移用到专家评审委员会。非法计数留待复核。"
     externalFacts := ["小组成员资格、完整成员人数及一人一票核定的赞成人数。"] },
   fun counts => match counts with
     | none => .undetermined
     | some (members, yes) =>
       if members = 0 ∨ members < yes then .undetermined
       else .ofBool (decide (members < 2 * yes))⟩

theorem majority_iff (n y : Nat) :
    majority.expected (some (n,y)) = .established ↔
      y ≤ n ∧ n / 2 + 1 ≤ y := by
  simp only [majority]
  split
  · simp
    omega
  · by_cases h : n < 2 * y <;> simp [h, FactStatus.ofBool] <;> omega

theorem tie_fails (k : Nat) (h : 0 < k) :
    majority.expected (some (2*k,k)) = .negated ∧
    majority.expected (some (2*k,k+1)) = .established := by
  constructor
  · simp [majority, show 2*k ≠ 0 by omega, show ¬2*k < k by omega, FactStatus.ofBool]
  · rw [majority_iff]
    omega

theorem vote_controls :
    majority.expected (some (7,3)) = .negated ∧
    majority.expected (some (7,4)) = .established ∧
    majority.expected (some (7,8)) = .undetermined ∧
    majority.expected (some (0,0)) = .undetermined ∧
    majority.expected none = .undetermined := by decide

@[legal_source] def publicComment : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-06-01", 23, "1"⟩
  quotation := "国务院文化主管部门应当将拟列入国家级非物质文化遗产代表性项目名录的项目予以公示，征求公众意见。公示时间不得少于二十日。"

/-- 已拟列入项目的公示及征求意见。计日依据未核时仍能识别确未征求意见。 -/
@[legal_model] def consultation :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := publicComment
     methods := [.literal]
     conclusion := "国务院文化主管部门须公示拟列入项目并征求公众意见，公示不得少于二十日。"
     scopeNote := "比较外部已核定的实际公示日数，不指定起止时刻和节假日处理。"
     externalFacts := ["是否公示、是否征求公众意见、公示日数。"] },
   fun posted solicited days =>
     (posted.and solicited).and (match days with
       | none => .undetermined
       | some d => .ofBool (decide (20 ≤ d)))⟩

theorem consultation_iff (p s : FactStatus) (n : Nat) :
    consultation.expected p s (some n) = .established ↔
      (p = .established ∧ s = .established) ∧ 20 ≤ n := by
  by_cases h : 20 ≤ n <;>
    simp [consultation, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem public_controls :
    consultation.expected .established .established (some 19) = .negated ∧
    consultation.expected .established .established (some 20) = .established ∧
    consultation.expected .established .negated (some 20) = .negated ∧
    consultation.expected .established .established none = .undetermined := by decide

@[legal_source] def listing : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-06-01", 24, "1"⟩
  quotation := "国务院文化主管部门根据专家评审委员会的审议意见和公示结果，拟订国家级非物质文化遗产代表性项目名录，报国务院批准、公布。"

/-- 拟订报批与最终批准公布分阶段核验。前两项输入分别为实际依据审议意见、
实际依据公示结果，不能用初评票数充当其中之一。 -/
@[legal_model] def stages :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := listing
     methods := [.literal, .systematic]
     supporting := [⟨ballot, .relatedProvision, "委员会审议初评意见，提出审议意见。"⟩,
       ⟨publicComment, .relatedProvision, "拟列入项目公示并征求公众意见。"⟩]
     conclusion := "部门据委员会审议意见和公示结果拟订后报国务院，国务院批准与公布另核。"
     scopeNote := "分开核实步骤是否发生。未推定公示结果须为无人异议，也不推定程序瑕疵当然影响效力。"
     externalFacts := ["两项拟订依据、已经拟订并上报、国务院批准、公布。"] },
   fun opinion feedback submitted approved published =>
     ((opinion.and feedback).and submitted, approved.and published)⟩

theorem report_iff (o f s a p : FactStatus) :
    (stages.expected o f s a p).1 = .established ↔
      (o = .established ∧ f = .established) ∧ s = .established := by
  simp only [stages, FactStatus.and_eq_established_iff]

theorem submission_not_publication (p : FactStatus) :
    stages.expected .established .established .established .established p =
      (.established,p) := by cases p <;> rfl

end CnLaw.Semantics.IntangibleHeritage.NationalList
