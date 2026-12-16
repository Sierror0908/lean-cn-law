import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民办教育促进法》终止事由、学生安置与清偿顺位
2018-12-29 施行（本次核对 2026-12-15）
https://www.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620261.html

第56条回答何时应终止，第57至60条另以实际终止为前提。
吊销许可证不直接用作审批机关依法撤销学校的证据。逐项列出清算组织者，
不擅自排定数种原因并存时的先后。金额均为经核定的非负整数分。
-/

namespace CnLaw.Semantics.PrivateEducation.SchoolClosure
open CnLaw CnLaw.Organization

/-- 后两项分别核定资不抵债以及因此无法继续办学的因果联系。 -/
@[legal_model] structure Grounds where
  charterRequest : FactStatus
  approved : FactStatus
  permitRevoked : FactStatus
  insolvent : FactStatus
  cannotContinueBecauseOfDebt : FactStatus

@[legal_model] def mustClose : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 56, "1"⟩,
        "民办学校有下列情形之一的，应当终止："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 56, "1.1"⟩,
        "（一）根据学校章程规定要求终止，并经审批机关批准的；"⟩, .relatedProvision, "依章程申请与批准。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 56, "1.2"⟩,
        "（二）被吊销办学许可证的；"⟩, .relatedProvision, "吊销办学许可证。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 56, "1.3"⟩,
        "（三）因资不抵债无法继续办学的。"⟩, .relatedProvision, "资不抵债致无法继续办学。"⟩]
     conclusion := "获批的依章程申请、吊证、资不抵债致无法继续办学任一成立即应终止。"
     scopeNote := "仅判断第56条事由。另查实际终止及其具体依据。"
     externalFacts := ["学校申请的章程依据、审批、吊证、资债状况及无法继续办学的因果关系。"] },
   fun g => ((g.charterRequest.and g.approved).or g.permitRevoked).or
     (g.insolvent.and g.cannotContinueBecauseOfDebt)⟩

@[legal_auxiliary "三值析取的真值性质，供定理展开使用"]
private theorem eitherFact (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem grounds_iff (g : Grounds) :
    mustClose.expected g = .established ↔
      (g.charterRequest = .established ∧ g.approved = .established) ∨
      g.permitRevoked = .established ∨
      (g.insolvent = .established ∧ g.cannotContinueBecauseOfDebt = .established) := by
  simp only [mustClose, eitherFact, FactStatus.and_eq_established_iff, or_assoc]

theorem pending_request (a : FactStatus) :
    mustClose.expected ⟨.established, a, .negated, .established, .negated⟩ = a := by
  cases a <;> rfl

theorem revocation_suffices (g : Grounds) :
    mustClose.expected {g with permitRevoked := .established} = .established := by
  change (((g.charterRequest.and g.approved).or .established).or
    (g.insolvent.and g.cannotContinueBecauseOfDebt)) = .established
  cases g.charterRequest.and g.approved <;> rfl

/-- 依次输出在校生妥善安置、审批机关协助继续就学的义务触发。 -/
@[legal_model] def placement : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 57, "1"⟩,
        "民办学校终止时，应当妥善安置在校学生。实施义务教育的民办学校终止时，审批机关应当协助学校安排学生继续就学。"⟩
     methods := [.literal]
     conclusion := "终止时均负安置义务，实施义务教育的另触发审批机关协助义务。"
     scopeNote := "针对有在校学生的学校。只问义务是否发生，不评价履行质量。"
     externalFacts := ["实际终止、是否实施义务教育。"] },
   fun closed compulsory => (closed, closed.and compulsory)⟩

theorem assistance_requires_placement (c e : FactStatus)
    (h : (placement.expected c e).2 = .established) :
    (placement.expected c e).1 = .established ∧ e = .established := by
  exact (FactStatus.and_eq_established_iff c e).mp h

theorem placement_without_assistance :
    placement.expected .established .negated = (.established, .negated) ∧
    placement.expected .established .undetermined = (.established, .undetermined) := by decide

/-- 依次为清算义务、学校组织、审批机关组织、人民法院组织。
后三项输入分别是本次终止所据原因，须与已查明的决定相符。 -/
@[legal_model] def liquidation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 58, "2"⟩,
        "民办学校自己要求终止的，由民办学校组织清算；被审批机关依法撤销的，由审批机关组织清算；因资不抵债无法继续办学而被终止的，由人民法院组织清算。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 58, "1"⟩,
        "民办学校终止时，应当依法进行财务清算。"⟩, .relatedProvision, "终止触发财务清算。"⟩]
     conclusion := "按自行要求终止、被审批机关依法撤销、因资不抵债无法继续办学而被终止分别确定组织者。"
     scopeNote := "不把吊销许可证与撤销学校混同，未核定组织者不免除清算义务。"
     externalFacts := ["终止与否及各项终止原因，法院实际受理另核。"] },
   fun c own annulled debt => (c, c.and own, c.and annulled, c.and debt)⟩

theorem cause_controls_organizer (a b d : FactStatus) :
    liquidation.expected .established a b d = (.established, a, b, d) := by
  cases a <;> cases b <;> cases d <;> rfl

theorem unverified_annulment :
    mustClose.expected ⟨.negated, .negated, .established, .negated, .negated⟩ = .established ∧
    liquidation.expected .established .negated .undetermined .negated =
      (.established, .negated, .undetermined, .negated) := by decide

theorem debt_termination (a b : FactStatus) :
    (liquidation.expected .established a b .established).2.2.2 = .established := rfl

/-- 可供本条分配的财产、三档债务总额。工资与应缴社保合并在第二档。 -/
@[legal_model] structure Pool where
  funds : Nat
  refunds : Nat
  payrollAndSocial : Nat
  otherDebt : Nat

/-- 依次返回退费额、工资社保合计、其他偿债额、偿清后的剩余财产。 -/
@[legal_model] def distribution : LegalModel (Pool → Nat × Nat × Nat × Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 59, "1"⟩,
        "对民办学校的财产按照下列顺序清偿："⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 59, "1.1"⟩,
        "（一）应退受教育者学费、杂费和其他费用；"⟩, .relatedProvision, "第一顺位。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 59, "1.2"⟩,
        "（二）应发教职工的工资及应缴纳的社会保险费用；"⟩, .relatedProvision, "第二顺位。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 59, "1.3"⟩,
        "（三）偿还其他债务。"⟩, .relatedProvision, "第三顺位。"⟩,
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 59, "2"⟩,
        "非营利性民办学校清偿上述债务后的剩余财产继续用于其他非营利性学校办学；营利性民办学校清偿上述债务后的剩余财产，依照公司法的有关规定处理。"⟩, .relatedProvision, "全部清偿后才计算剩余财产。"⟩]
     conclusion := "按顺序在每一档用可用余额偿至该档债权上限。"
     scopeNote := "只算各档合计。非营利学校剩余财产继续用于其他非营利学校办学，营利学校另依公司法，本模型不计算举办者可获金额。"
     assumptions := ["限定可适用本条顺位且已确定可供分配的财产，按整数分一次用足，不处理同档内部分配。"]
     externalFacts := ["各档债务及资金完整核定。清算费用、担保物权和其他特别顺位先行另核。"] },
   fun p =>
     let second := p.funds - p.refunds
     let third := second - p.payrollAndSocial
     (min p.funds p.refunds, min second p.payrollAndSocial,
       min third p.otherDebt, third - p.otherDebt)⟩

theorem funds_conserved (p : Pool) :
    let r := distribution.expected p
    r.1 + r.2.1 + r.2.2.1 + r.2.2.2 = p.funds := by
  dsimp [distribution]
  omega

theorem refund_shortfall (p : Pool) (h : p.funds ≤ p.refunds) :
    distribution.expected p = (p.funds, 0, 0, 0) := by
  simp [distribution, Nat.sub_eq_zero_of_le h, Nat.min_eq_left h]

theorem other_debt_positive (p : Pool) :
    0 < (distribution.expected p).2.2.1 ↔
      p.refunds + p.payrollAndSocial < p.funds ∧ 0 < p.otherDebt := by
  dsimp [distribution]
  omega

theorem one_fen_for_other (r w d : Nat) :
    distribution.expected ⟨r+w+1, r, w, d+1⟩ = (r, w, 1, 0) := by
  simp only [distribution, Prod.mk.injEq]
  omega

theorem surplus_iff (p : Pool) :
    0 < (distribution.expected p).2.2.2 ↔
      p.refunds + p.payrollAndSocial + p.otherDebt < p.funds := by
  dsimp [distribution]
  omega

/-- 在已终止场景核对法定收尾事项是否齐备。 -/
@[legal_model] def finalSteps : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 60, "1"⟩,
        "终止的民办学校，由审批机关收回办学许可证和销毁印章，并注销登记。"⟩
     methods := [.literal]
     conclusion := "审批机关收回许可证、销毁印章和注销登记三项均需核实。"
     scopeNote := "只核对本条事项，不替代学校向登记机关办理注销、向社会公告等配套程序。"
     externalFacts := ["已终止学校的许可证收回、印章销毁和注销登记完成证据。"] },
   fun permit seals deregistered => (permit.and seals).and deregistered⟩

theorem cancellation_alone (a b : FactStatus) :
    finalSteps.expected a b .established = .established ↔
      a = .established ∧ b = .established := by
  simp [finalSteps, FactStatus.and_eq_established_iff]

theorem seal_evidence (s : FactStatus) :
    finalSteps.expected .established s .established = s := by
  cases s <;> rfl

end CnLaw.Semantics.PrivateEducation.SchoolClosure
