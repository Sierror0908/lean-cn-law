import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第3条、第6条、第7条、第25条、
第26条、第27条、第31条 · 法定计量单位、社会公用与部门
计量标准、强制检定与欺骗性计量器具责任、处罚强制执行

1985-09-06 通过，2018-10-26 第五次修正并施行，全法共34条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S005，施行日期标注2018-10-26）。

本专题只核七处：第3条国际单位制计量单位与国家选定的
其他计量单位为国家法定计量单位、因特殊需要采用非法定
计量单位按另行制定的管理办法；第6条社会公用计量标准
器具经上级人民政府计量行政部门主持考核合格后使用；
第7条部门计量标准器具的各项最高计量标准器具经同级
人民政府计量行政部门主持考核合格后使用；第25条强制
检定范围内未按规定申请检定或者检定不合格继续使用的
责令停止使用、可以并处罚款；第26条使用不合格计量
器具或者破坏准确度给国家和消费者造成损失的责令赔偿
损失、没收计量器具和违法所得、可以并处罚款；第27条
制造、销售、使用以欺骗消费者为目的的计量器具的没收
计量器具和违法所得、处以罚款，情节严重的追究刑事
责任；第31条罚款、没收违法所得处罚决定期满不起诉
又不履行的申请人民法院强制执行。

既有登记第8、9、10、12、13、14、15、17、20、21、22、
23、24条不重证。事实未定时按强克莱尼三值语义传播：
未定只在可能影响结果时使结果未定，已有分支确立或者
已有合取项被否定而恒定结果时不污染结果。条文只对
特定主体或者特定对象给出结论的，主体或者对象类别
是明示入参，前提不成立时返回未定（本条不适用），
不编码为结论否定。「可以并处罚款」是裁量性罚款资格，
与第27条「处以罚款」的强制性罚款分列，不混同。
-/

namespace CnLaw.Semantics.Economic.Metrology.UnitsStandardsAndPenalties
open CnLaw CnLaw.Organization

/-- 第3条法定计量单位与非法定单位的特殊需要采用：
国际单位制计量单位、国家选定的其他计量单位并列，
任一确立即为国家法定计量单位；两者均被否定时为
非法定计量单位，其采用须因特殊需要并符合另行制定
的管理办法，特殊需要或者管理办法任一被否定即不
合本条采用条件。 -/
@[legal_model] def lawfulUnitUse :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 3, "2"⟩,
        "国际单位制计量单位和国家选定的其他计量单位，为国家法定计量单位"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_005", "2018-10-26", 3, "3"⟩,
       "因特殊需要采用非法定计量单位的管理办法，由国务院计量行政部门另行制定"⟩,
       .relatedProvision, "非法定计量单位的采用以特殊需要与另行制定的管理办法为条件。"⟩]
     conclusion := "国际单位制计量单位与国家选定的其他计量单位为国家法定计量单位；非法定计量单位因特殊需要并按另行制定的管理办法采用。"
     scopeNote := "只核第3条第2、3款法定单位两类构成与非法定单位采用条件；法定单位名称、符号的公布与管理办法的具体内容不在本模型内。"
     externalFacts := ["所核计量单位是否为国际单位制计量单位",
       "所核计量单位是否为国家选定的其他计量单位",
       "采用非法定计量单位是否因特殊需要",
       "采用是否符合另行制定的管理办法"] },
   fun internationalSystem stateSelected specialNeed
       perManagementMeasures =>
     (internationalSystem.or stateSelected).or
       (specialNeed.and perManagementMeasures)⟩

theorem lawfulUnitUse_established_iff (a b c d : FactStatus) :
    lawfulUnitUse.expected a b c d = .established ↔
      a = .established ∨ b = .established ∨
        (c = .established ∧ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem lawfulUnitUse_legal_despite_special_undetermined :
    lawfulUnitUse.expected .established .undetermined
        .undetermined .undetermined = .established ∧
      lawfulUnitUse.expected .undetermined .established
        .negated .negated = .established := by
  exact ⟨rfl, rfl⟩

theorem lawfulUnitUse_nonlegal_needs_both :
    lawfulUnitUse.expected .negated .negated .established
        .negated = .negated ∧
      lawfulUnitUse.expected .negated .negated .negated
        .established = .negated ∧
      lawfulUnitUse.expected .negated .negated .undetermined
        .established = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem lawfulUnitUse_negated_iff (a b c d : FactStatus) :
    lawfulUnitUse.expected a b c d = .negated ↔
      a = .negated ∧ b = .negated ∧ (c = .negated ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem lawfulUnitUse_undetermined_iff (a b c d : FactStatus) :
    lawfulUnitUse.expected a b c d = .undetermined ↔
      ¬ (a = .established ∨ b = .established ∨
          (c = .established ∧ d = .established)) ∧
        ¬ (a = .negated ∧ b = .negated ∧
          (c = .negated ∨ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第6条社会公用计量标准器具：县级以上地方人民政府
计量行政部门根据本地区的需要可以建立，经上级人民
政府计量行政部门主持考核合格后使用。建立许可与
使用条件分列；主体不是县级以上地方人民政府计量
行政部门时本条不适用，返回未定。 -/
@[legal_model] structure PublicStandardResult where
  establishmentPermitted : FactStatus
  usePermitted : FactStatus

@[legal_model] def publicStandard :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → PublicStandardResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 6, "1"⟩,
        "县级以上地方人民政府计量行政部门根据本地区的需要，建立社会公用计量标准器具，经上级人民政府计量行政部门主持考核合格后使用"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府计量行政部门根据本地区的需要可以建立社会公用计量标准器具，经上级人民政府计量行政部门主持考核合格后使用。"
     scopeNote := "只核第6条建立主体、地区需要与上级主持考核合格后使用；考核的具体标准与程序不在本模型内。"
     externalFacts := ["建立主体是否为县级以上地方人民政府计量行政部门",
       "建立是否根据本地区的需要",
       "考核是否由上级人民政府计量行政部门主持",
       "考核是否合格"] },
   fun countyOrAboveLocalDepartment regionalNeed
       hostedBySuperiorDepartment assessmentPassed =>
     match countyOrAboveLocalDepartment with
     | .established =>
       ⟨regionalNeed, hostedBySuperiorDepartment.and assessmentPassed⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem publicStandard_use_iff (b c d : FactStatus) :
    (publicStandard.expected .established b c d).usePermitted =
        .established ↔
      c = .established ∧ d = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem publicStandard_establishment_and_subject :
    (publicStandard.expected .established .established .negated
        .negated).establishmentPermitted = .established ∧
      (publicStandard.expected .established .established .negated
        .negated).usePermitted = .negated ∧
      (publicStandard.expected .negated .established .established
        .established).usePermitted = .undetermined ∧
      (publicStandard.expected .established .undetermined
        .established .undetermined).usePermitted =
        .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem publicStandard_establishment_established_iff (a b c d : FactStatus) :
    (publicStandard.expected a b c d).establishmentPermitted =
        .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem publicStandard_establishment_negated_iff (a b c d : FactStatus) :
    (publicStandard.expected a b c d).establishmentPermitted =
        .negated ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem publicStandard_establishment_undetermined_iff (a b c d : FactStatus) :
    (publicStandard.expected a b c d).establishmentPermitted =
        .undetermined ↔
      ¬ a = .established ∨ b = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem publicStandard_use_negated_iff (a b c d : FactStatus) :
    (publicStandard.expected a b c d).usePermitted = .negated ↔
      a = .established ∧ (c = .negated ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem publicStandard_use_undetermined_iff (a b c d : FactStatus) :
    (publicStandard.expected a b c d).usePermitted = .undetermined ↔
      ¬ (a = .established ∧ c = .established ∧ d = .established) ∧
        ¬ (a = .established ∧ (c = .negated ∨ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem publicStandard_no_need_no_establishment :
    publicStandard.expected .established .negated .established
        .established = ⟨.negated, .established⟩ := by
  rfl

/-- 第7条部门计量标准器具：国务院有关主管部门和省、
自治区、直辖市人民政府有关主管部门根据本部门的
特殊需要可以建立本部门使用的计量标准器具，其各项
最高计量标准器具经同级人民政府计量行政部门主持
考核合格后使用。非最高计量标准器具的使用条件本条
未规定，返回未定，不编码为不许可。 -/
@[legal_model] structure DepartmentStandardResult where
  establishmentPermitted : FactStatus
  highestUsePermitted : FactStatus

@[legal_model] def departmentStandard :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → DepartmentStandardResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 7, "1"⟩,
        "国务院有关主管部门和省、自治区、直辖市人民政府有关主管部门，根据本部门的特殊需要，可以建立本部门使用的计量标准器具，其各项最高计量标准器具经同级人民政府计量行政部门主持考核合格后使用"⟩
     methods := [.literal]
     conclusion := "国务院有关主管部门和省级人民政府有关主管部门根据本部门特殊需要可以建立本部门计量标准器具，其各项最高计量标准器具经同级人民政府计量行政部门主持考核合格后使用。"
     scopeNote := "只核第7条建立主体、部门特殊需要与最高计量标准器具同级主持考核合格后使用；非最高计量标准器具的使用条件本条未规定，返回未定。"
     externalFacts := ["建立主体是否为国务院有关主管部门或者省级人民政府有关主管部门",
       "建立是否根据本部门的特殊需要",
       "所核器具是否为本部门各项最高计量标准器具",
       "考核是否由同级人民政府计量行政部门主持",
       "考核是否合格"] },
   fun competentDepartment departmentSpecialNeed isHighest
       hostedBySameLevelDepartment assessmentPassed =>
     match competentDepartment with
     | .established =>
       ⟨departmentSpecialNeed,
         match isHighest with
         | .established =>
           hostedBySameLevelDepartment.and assessmentPassed
         | _ => .undetermined⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem departmentStandard_highest_use_iff
    (b c d : FactStatus) :
    (departmentStandard.expected .established b .established
        c d).highestUsePermitted = .established ↔
      c = .established ∧ d = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem departmentStandard_nonhighest_undetermined :
    (departmentStandard.expected .established .established
        .negated .established .established).highestUsePermitted =
        .undetermined ∧
      (departmentStandard.expected .established .established
        .undetermined .negated .negated).highestUsePermitted =
        .undetermined ∧
      (departmentStandard.expected .negated .established
        .established .established
        .established).establishmentPermitted = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem departmentStandard_establishment_established_iff (a b c d e : FactStatus) :
    (departmentStandard.expected a b c d e).establishmentPermitted =
        .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem departmentStandard_establishment_negated_iff (a b c d e : FactStatus) :
    (departmentStandard.expected a b c d e).establishmentPermitted =
        .negated ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem departmentStandard_establishment_undetermined_iff (a b c d e : FactStatus) :
    (departmentStandard.expected a b c d e).establishmentPermitted =
        .undetermined ↔
      ¬ a = .established ∨ b = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem departmentStandard_highest_use_negated_iff (a b c d e : FactStatus) :
    (departmentStandard.expected a b c d e).highestUsePermitted =
        .negated ↔
      a = .established ∧ c = .established ∧
        (d = .negated ∨ e = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem departmentStandard_highest_use_undetermined_iff (a b c d e : FactStatus) :
    (departmentStandard.expected a b c d e).highestUsePermitted =
        .undetermined ↔
      ¬ (a = .established ∧ c = .established ∧ d = .established ∧
          e = .established) ∧
        ¬ (a = .established ∧ c = .established ∧
          (d = .negated ∨ e = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem departmentStandard_no_special_need_no_establishment :
    departmentStandard.expected .established .negated .established
        .established .established = ⟨.negated, .established⟩ := by
  rfl

/-- 第25条强制检定责任：属于强制检定范围的计量器具，
未按照规定申请检定、或者检定不合格继续使用，两种
情形并列，任一确立即责令停止使用，并可并处罚款
（裁量性罚款资格）。不在强制检定范围时本条责任
不成立；已按规定申请且未出现不合格继续使用时
不成立。 -/
@[legal_model] structure CompulsoryVerificationResult where
  stopUseOrder : FactStatus
  discretionaryFineEligible : FactStatus

@[legal_model] def compulsoryVerificationPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → CompulsoryVerificationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 25, "1"⟩,
        "属于强制检定范围的计量器具，未按照规定申请检定或者检定不合格继续使用的，责令停止使用，可以并处罚款"⟩
     methods := [.literal]
     conclusion := "属于强制检定范围的计量器具未按照规定申请检定或者检定不合格继续使用的，责令停止使用，可以并处罚款。"
     scopeNote := "只核第25条责令停止使用与可以并处罚款的触发；强制检定目录与申请期限由国务院规定，不在本模型内；罚款数额条文未规定。"
     externalFacts := ["所核计量器具是否属于强制检定范围",
       "是否已按照规定申请检定",
       "检定是否合格",
       "检定不合格后是否继续使用"] },
   fun inCompulsoryScope appliedAsRequired verificationPassed
       continuedUseAfterFailure =>
     let trigger := inCompulsoryScope.and
       (appliedAsRequired.not.or
         (verificationPassed.not.and continuedUseAfterFailure))
     ⟨trigger, trigger⟩⟩

theorem compulsoryVerificationPenalty_trigger_iff
    (a b c d : FactStatus) :
    (compulsoryVerificationPenalty.expected a b c d).stopUseOrder =
        .established ↔
      a = .established ∧
        (b = .negated ∨ (c = .negated ∧ d = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem compulsoryVerificationPenalty_independent_branches :
    (compulsoryVerificationPenalty.expected .established .negated
        .undetermined .undetermined).stopUseOrder = .established ∧
      (compulsoryVerificationPenalty.expected .established
        .established .negated .established).discretionaryFineEligible =
        .established ∧
      (compulsoryVerificationPenalty.expected .negated .negated
        .negated .established).stopUseOrder = .negated ∧
      (compulsoryVerificationPenalty.expected .established
        .established .established .established).stopUseOrder =
        .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem compulsoryVerificationPenalty_undetermined :
    (compulsoryVerificationPenalty.expected .undetermined .negated
        .established .negated).stopUseOrder = .undetermined ∧
      (compulsoryVerificationPenalty.expected .established
        .undetermined .established .negated).stopUseOrder =
        .undetermined := by
  exact ⟨rfl, rfl⟩

theorem compulsoryVerificationPenalty_fine_established_iff (a b c d : FactStatus) :
    (compulsoryVerificationPenalty.expected a b c d).discretionaryFineEligible = .established ↔
      a = .established ∧
        (b = .negated ∨ (c = .negated ∧ d = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem compulsoryVerificationPenalty_stop_use_negated_iff (a b c d : FactStatus) :
    (compulsoryVerificationPenalty.expected a b c d).stopUseOrder =
        .negated ↔
      a = .negated ∨
        (b = .established ∧ (c = .established ∨ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem compulsoryVerificationPenalty_fine_negated_iff (a b c d : FactStatus) :
    (compulsoryVerificationPenalty.expected a b c d).discretionaryFineEligible = .negated ↔
      a = .negated ∨
        (b = .established ∧ (c = .established ∨ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem compulsoryVerificationPenalty_stop_use_undetermined_iff (a b c d : FactStatus) :
    (compulsoryVerificationPenalty.expected a b c d).stopUseOrder =
        .undetermined ↔
      ¬ (a = .established ∧
        (b = .negated ∨ (c = .negated ∧ d = .established))) ∧
        ¬ (a = .negated ∨
        (b = .established ∧ (c = .established ∨ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem compulsoryVerificationPenalty_fine_undetermined_iff (a b c d : FactStatus) :
    (compulsoryVerificationPenalty.expected a b c d).discretionaryFineEligible = .undetermined ↔
      ¬ (a = .established ∧
        (b = .negated ∨ (c = .negated ∧ d = .established))) ∧
        ¬ (a = .negated ∨
        (b = .established ∧ (c = .established ∨ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem compulsoryVerificationPenalty_unapplied_full_record :
    compulsoryVerificationPenalty.expected .established .negated
        .undetermined .undetermined =
      ⟨.established, .established⟩ := by
  rfl

/-- 第26条使用不合格计量器具或者破坏准确度的责任：
使用不合格的计量器具、破坏计量器具准确度两种行为
并列，任一确立且给国家和消费者造成损失时，责令
赔偿损失，没收计量器具和违法所得，可以并处罚款。
未造成损失时本条责任不成立。 -/
@[legal_model] structure LossLiabilityResult where
  compensateLoss : FactStatus
  confiscate : FactStatus
  discretionaryFineEligible : FactStatus

@[legal_model] def lossLiability :
    LegalModel (FactStatus → FactStatus → FactStatus →
      LossLiabilityResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 26, "1"⟩,
        "使用不合格的计量器具或者破坏计量器具准确度，给国家和消费者造成损失的，责令赔偿损失，没收计量器具和违法所得，可以并处罚款"⟩
     methods := [.literal]
     conclusion := "使用不合格的计量器具或者破坏计量器具准确度给国家和消费者造成损失的，责令赔偿损失，没收计量器具和违法所得，可以并处罚款。"
     scopeNote := "只核第26条赔偿、没收与可以并处罚款的触发；损失数额与赔偿计算、罚款数额条文未规定，不在本模型内。"
     externalFacts := ["是否使用不合格的计量器具",
       "是否破坏计量器具准确度",
       "是否给国家和消费者造成损失"] },
   fun usedUnqualified destroyedAccuracy causedLoss =>
     let trigger :=
       (usedUnqualified.or destroyedAccuracy).and causedLoss
     ⟨trigger, trigger, trigger⟩⟩

theorem lossLiability_trigger_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).compensateLoss = .established ↔
      (a = .established ∨ b = .established) ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_no_loss_no_liability :
    (lossLiability.expected .established .undetermined
        .negated).compensateLoss = .negated ∧
      (lossLiability.expected .undetermined .established
        .established).confiscate = .established ∧
      (lossLiability.expected .negated .negated
        .established).discretionaryFineEligible = .negated ∧
      (lossLiability.expected .undetermined .negated
        .established).compensateLoss = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lossLiability_confiscate_established_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).confiscate = .established ↔
      (a = .established ∨ b = .established) ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_fine_established_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).discretionaryFineEligible =
        .established ↔
      (a = .established ∨ b = .established) ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_compensate_negated_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).compensateLoss = .negated ↔
      (a = .negated ∧ b = .negated) ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_confiscate_negated_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).confiscate = .negated ↔
      (a = .negated ∧ b = .negated) ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_fine_negated_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).discretionaryFineEligible =
        .negated ↔
      (a = .negated ∧ b = .negated) ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_compensate_undetermined_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).compensateLoss = .undetermined ↔
      ¬ ((a = .established ∨ b = .established) ∧ c = .established) ∧ ¬ ((a = .negated ∧ b = .negated) ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_confiscate_undetermined_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).confiscate = .undetermined ↔
      ¬ ((a = .established ∨ b = .established) ∧ c = .established) ∧ ¬ ((a = .negated ∧ b = .negated) ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_fine_undetermined_iff (a b c : FactStatus) :
    (lossLiability.expected a b c).discretionaryFineEligible =
        .undetermined ↔
      ¬ ((a = .established ∨ b = .established) ∧ c = .established) ∧ ¬ ((a = .negated ∧ b = .negated) ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem lossLiability_unqualified_use_full_record :
    lossLiability.expected .established .negated .established =
      ⟨.established, .established, .established⟩ := by
  rfl

/-- 第27条以欺骗消费者为目的的计量器具责任：制造、
销售、使用三种行为并列，任一确立且以欺骗消费者
为目的时，没收计量器具和违法所得，处以罚款
（强制性罚款，与可以并处罚款相区分）；情节严重的，
刑事分量只标出依照刑法有关规定追究的接口，仍须
另核犯罪构成与直接责任人员，不判定刑责成立。 -/
@[legal_model] structure DeceptiveInstrumentResult where
  confiscate : FactStatus
  mandatoryFine : FactStatus
  criminalLiabilityInterface : FactStatus

@[legal_model] def deceptiveInstrumentPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → DeceptiveInstrumentResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 27, "1"⟩,
        "制造、销售、使用以欺骗消费者为目的的计量器具的，没收计量器具和违法所得，处以罚款；情节严重的，并对个人或者单位直接责任人员依照刑法有关规定追究刑事责任"⟩
     methods := [.literal]
     conclusion := "制造、销售、使用以欺骗消费者为目的的计量器具的，没收计量器具和违法所得，处以罚款；情节严重的，刑事分量只标出依照刑法有关规定追究的接口，仍须另核犯罪构成与直接责任人员。"
     scopeNote := "只核第27条没收、处以罚款与情节严重时依刑法追究的接口触发；刑事分量不判定犯罪构成与直接责任人员，罚款数额与刑法具体罪名条文未在本条规定，不在本模型内。"
     externalFacts := ["是否制造所核计量器具",
       "是否销售所核计量器具",
       "是否使用所核计量器具",
       "所核计量器具是否以欺骗消费者为目的",
       "情节是否严重"] },
   fun manufactured sold used deceptivePurpose serious =>
     let base :=
       ((manufactured.or sold).or used).and deceptivePurpose
     ⟨base, base, base.and serious⟩⟩

theorem deceptiveInstrumentPenalty_base_iff
    (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).mandatoryFine =
        .established ↔
      (a = .established ∨ b = .established ∨ c = .established) ∧
        d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_criminal_iff
    (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).criminalLiabilityInterface =
        .established ↔
      (a = .established ∨ b = .established ∨ c = .established) ∧
        d = .established ∧ e = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_independent_acts :
    (deceptiveInstrumentPenalty.expected .undetermined .undetermined
        .established .established .negated).confiscate =
        .established ∧
      (deceptiveInstrumentPenalty.expected .established .negated
        .negated .negated .established).mandatoryFine = .negated ∧
      (deceptiveInstrumentPenalty.expected .established .negated
        .negated .established .undetermined).criminalLiabilityInterface =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem deceptiveInstrumentPenalty_confiscate_established_iff (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).confiscate =
        .established ↔
      (a = .established ∨ b = .established ∨ c = .established) ∧
        d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_confiscate_negated_iff (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).confiscate =
        .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_fine_negated_iff (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).mandatoryFine =
        .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_criminal_negated_iff (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).criminalLiabilityInterface = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) ∨
        d = .negated ∨ e = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_confiscate_undetermined_iff (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).confiscate =
        .undetermined ↔
      ¬ ((a = .established ∨ b = .established ∨ c = .established) ∧
        d = .established) ∧
        ¬ ((a = .negated ∧ b = .negated ∧ c = .negated) ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_fine_undetermined_iff (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).mandatoryFine =
        .undetermined ↔
      ¬ ((a = .established ∨ b = .established ∨ c = .established) ∧
        d = .established) ∧
        ¬ ((a = .negated ∧ b = .negated ∧ c = .negated) ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_criminal_undetermined_iff (a b c d e : FactStatus) :
    (deceptiveInstrumentPenalty.expected a b c d e).criminalLiabilityInterface = .undetermined ↔
      ¬ ((a = .established ∨ b = .established ∨ c = .established) ∧
        d = .established ∧ e = .established) ∧
        ¬ ((a = .negated ∧ b = .negated ∧ c = .negated) ∨
        d = .negated ∨ e = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem deceptiveInstrumentPenalty_manufacture_only_full_record :
    deceptiveInstrumentPenalty.expected .established .negated
        .negated .established .undetermined =
      ⟨.established, .established, .undetermined⟩ := by
  rfl

/-- 第31条处罚决定的强制执行申请：对罚款、没收违法
所得的行政处罚决定，期满不起诉又不履行的，由作出
行政处罚决定的机关申请人民法院强制执行。处罚类型、
期满、未起诉、未履行四项合取；已起诉或者已履行
任一确立即不触发本条申请。 -/
@[legal_model] def penaltyEnforcementApplication :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 31, "1"⟩,
        "对罚款、没收违法所得的行政处罚决定期满不起诉又不履行的，由作出行政处罚决定的机关申请人民法院强制执行"⟩
     methods := [.literal]
     conclusion := "对罚款、没收违法所得的行政处罚决定期满不起诉又不履行的，由作出行政处罚决定的机关申请人民法院强制执行。"
     scopeNote := "只核第31条申请人民法院强制执行的触发；起诉与履行期限的起算、其他处罚类型的执行不在本模型内。"
     externalFacts := ["所核行政处罚决定是否为罚款或者没收违法所得",
       "处罚决定是否已经期满",
       "当事人是否已起诉",
       "当事人是否已履行处罚决定"] },
   fun fineOrConfiscationDecision periodExpired sued performed =>
     ((fineOrConfiscationDecision.and periodExpired).and
       sued.not).and performed.not⟩

theorem penaltyEnforcementApplication_established_iff
    (a b c d : FactStatus) :
    penaltyEnforcementApplication.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .negated ∧
        d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem penaltyEnforcementApplication_blocked :
    penaltyEnforcementApplication.expected .established
        .established .established .negated = .negated ∧
      penaltyEnforcementApplication.expected .established
        .established .negated .established = .negated ∧
      penaltyEnforcementApplication.expected .established .negated
        .negated .negated = .negated ∧
      penaltyEnforcementApplication.expected .negated .established
        .negated .negated = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem penaltyEnforcementApplication_undetermined :
    penaltyEnforcementApplication.expected .established
        .established .undetermined .negated = .undetermined ∧
      penaltyEnforcementApplication.expected .undetermined
        .negated .negated .negated = .negated := by
  exact ⟨rfl, rfl⟩

theorem penaltyEnforcementApplication_negated_iff (a b c d : FactStatus) :
    penaltyEnforcementApplication.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .established ∨
        d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem penaltyEnforcementApplication_undetermined_iff (a b c d : FactStatus) :
    penaltyEnforcementApplication.expected a b c d = .undetermined ↔
      ¬ (a = .established ∧ b = .established ∧ c = .negated ∧
          d = .negated) ∧
        ¬ (a = .negated ∨ b = .negated ∨ c = .established ∨
          d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end CnLaw.Semantics.Economic.Metrology.UnitsStandardsAndPenalties
