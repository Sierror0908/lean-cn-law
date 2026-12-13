import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国献血法》第11、18条：买卖禁令与可并处罚款
1997年12月29日通过并公布，1998年10月1日施行。按全国目录施行日定位版本。
国家卫健委原文 https://www.nhc.gov.cn/fzs/c100048/201808/ea9fb73f399d4cedb1b3438825646505.shtml

按同一行为人、同一事件核查。先判断买卖与特定出售，再判断第18条三项事由及罚款。
-/
namespace CnLaw.Semantics.BloodDonation
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

/-- 买入与卖出分别核定。仅在判断卖出时考察相对方身份。 -/
@[legal_model] structure Transaction where
  donated : FactStatus
  buys : FactStatus
  sells : FactStatus
  bloodStation : FactStatus
  medicalInstitution : FactStatus
  buyerPlasmaStation : FactStatus
  buyerProducer : FactStatus

@[legal_model] def trade (t : Transaction) : FactStatus :=
  t.donated.and (t.buys.or t.sells)

@[legal_model] def institutionalSale (t : Transaction) : FactStatus :=
  (t.bloodStation.or t.medicalInstitution).and (t.donated.and t.sells)

@[legal_model] def namedSale (t : Transaction) : FactStatus :=
  (institutionalSale t).and (t.buyerPlasmaStation.or t.buyerProducer)

@[legal_source] def art11 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ⟨11, 0⟩, "1"⟩
  quotation := "无偿献血的血液必须用于临床，不得买卖。血站、医疗机构不得将无偿献血的血液出售给单采血浆站或者血液制品生产单位。"

@[legal_model] def tradeBinding :=
  LegalModel.mk {
    source := art11
    methods := [.literal]
    conclusion := "一般禁令涵盖买入或卖出。第二句特别列明两类卖方向两类买方出售，未限制第一句。"
    scopeNote := "只判断买卖，未判断是否履行临床用途义务。"
    assumptions := ["各项均针对同一行为人及同一批血液。"]
    externalFacts := ["无偿献血来源、买卖行为、血站或医疗机构身份、买方是否为单采血浆站或血液制品生产单位。"]
  } (trade, institutionalSale, namedSale)

private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem trade_iff (t : Transaction) :
    trade t = .established ↔ t.donated = .established ∧
      (t.buys = .established ∨ t.sells = .established) := by
  rw [trade, FactStatus.and_eq_established_iff, either]

theorem namedSale_iff (t : Transaction) :
    namedSale t = .established ↔
      ((t.bloodStation = .established ∨ t.medicalInstitution = .established) ∧
        t.donated = .established ∧ t.sells = .established) ∧
      (t.buyerPlasmaStation = .established ∨ t.buyerProducer = .established) := by
  simp only [namedSale, institutionalSale, FactStatus.and_eq_established_iff, either]

/-- 第18条第（一）、（三）项各自独立，不能把第（二）项的主体限制移给它们。 -/
@[legal_model] def grounds (t : Transaction) (illegalCollection illegalOrganization : FactStatus) :
    FactStatus :=
  illegalCollection.or ((institutionalSale t).or illegalOrganization)

/-- 金额以分计。事由待定时保留待定，明确排除时才返回范围外。 -/
@[legal_model] def fine (basis : FactStatus) (fen : Nat) : Option Result :=
  match basis with
  | .undetermined => none
  | .negated => some .outside
  | .established => some (inspect (.band true 0 100000) fen)

@[legal_source] def art18 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ⟨18, 0⟩, "1"⟩
  quotation := "有下列行为之一的，由县级以上地方人民政府卫生行政部门予以取缔，没收违法所得，可以并处十万元以下的罚款；构成犯罪的，依法追究刑事责任：\n（一）非法采集血液的；\n（二）血站、医疗机构出售无偿献血的血液的；\n（三）非法组织他人出卖血液的。"

@[legal_model] def fineBinding :=
  LegalModel.mk {
    source := art18
    methods := [.literal, .systematic]
    supporting := [⟨art11, .relatedProvision, "同版第11条列举的买方未写入第18条第（二）项。"⟩]
    conclusion := "任一项成立即进入可并处罚款判断。第二项限血站或医疗机构出售无偿献血的血液，不限买方。上限含十万元。"
    scopeNote := "仅核对第18条普通罚款分量，不裁定取缔、没收、刑责、个案减免或多行为合并处罚。"
    assumptions := ["fine 的首参取 grounds 的结果。0 分表示不并处罚款，正数表示拟处罚款。"]
    externalFacts := ["非法采集血液、非法组织他人出卖血液分别核定，买卖及身份事实同第11条。"]
  } (grounds, fine)

theorem grounds_iff (t : Transaction) (c o : FactStatus) :
    grounds t c o = .established ↔ c = .established ∨
      ((t.bloodStation = .established ∨ t.medicalInstitution = .established) ∧
        t.donated = .established ∧ t.sells = .established) ∨ o = .established := by
  simp only [grounds, institutionalSale, either, FactStatus.and_eq_established_iff]

theorem namedSale_implies_both (t : Transaction) (c o : FactStatus)
    (h : namedSale t = .established) :
    trade t = .established ∧ grounds t c o = .established := by
  obtain ⟨hs, _⟩ := (namedSale_iff t).mp h
  exact ⟨(trade_iff t).mpr ⟨hs.2.1, Or.inr hs.2.2⟩, (grounds_iff t c o).mpr (Or.inr (Or.inl hs))⟩

theorem fine_status (b : FactStatus) (n : Nat) :
    (fine b n = none ↔ b = .undetermined) ∧
    (fine b n = some .outside ↔ b = .negated) ∧
    (fine b n = some .discretionaryOmission ↔ b = .established ∧ n = 0) ∧
    (fine b n = some .within ↔ b = .established ∧ 1 ≤ n ∧ n ≤ 10000000) ∧
    (fine b n = some .above ↔ b = .established ∧ 10000000 < n) := by
  cases b <;> simp [fine, inspect] <;> (repeat' split) <;> simp_all <;> omega

/-- 卖方身份未定且没有其他事由时，任意金额都不能替代身份核实。 -/
theorem unresolved_seller (n : Nat) (buyer₁ buyer₂ : FactStatus) :
    let t : Transaction := ⟨.established, .negated, .established, .undetermined,
      .negated, buyer₁, buyer₂⟩
    trade t = .established ∧ fine (grounds t .negated .negated) n = none := by
  exact ⟨rfl, rfl⟩

/-- 合成反例：仅买入违反一般禁令，但未因此落入第18条。 -/
theorem purchase_only :
    let t : Transaction := ⟨.established, .established, .negated, .established,
      .negated, .undetermined, .undetermined⟩
    trade t = .established ∧ grounds t .negated .negated = .negated := by decide

/-- 医疗机构卖给非列名买方，仍满足第18条第（二）项。 -/
theorem other_buyer :
    let t : Transaction := ⟨.established, .negated, .established, .negated,
      .established, .negated, .negated⟩
    namedSale t = .negated ∧ grounds t .negated .negated = .established := by decide

theorem fine_edges :
    fine .established 0 = some .discretionaryOmission ∧
    fine .established 1 = some .within ∧
    fine .established 9999999 = some .within ∧
    fine .established 10000000 = some .within ∧
    fine .established 10000001 = some .above := by decide

end CnLaw.Semantics.BloodDonation
