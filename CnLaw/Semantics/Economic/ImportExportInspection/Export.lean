import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第三章 出口商品的检验
2021-04-29 第五次修正并施行，cn_05_008。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_c7eb1ede24c3424795bbcf3c7e6bb60a.html

第15条报检及机构履行，第16条重新报检，第17条包装鉴定，第18条装货前申请。
各条独立输出，否定某一禁止不授予通关许可。事实未核定与已查明未履行分开。
-/

namespace CnLaw.Semantics.ImportExportInspection
open CnLaw CnLaw.Organization

/-! ## 第15条：两方履行分别核对 -/

@[legal_source] def art15 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", ⟨15, 0⟩, "1"⟩
  quotation := "本法规定必须经商检机构检验的出口商品的发货人或者其代理人，应当在商检机构规定的地点和期限内，向商检机构报检。商检机构应当在国家商检部门统一规定的期限内检验完毕，并出具检验证单。"

/-- 前两项分别表示发货人、其代理人向商检机构报检，地点与期限针对同一次报检。 -/
@[legal_model] structure Filing where
  byConsignor : FactStatus
  byAgent : FactStatus
  atPlace : FactStatus
  inTime : FactStatus

/-- 输出两项肯定事实：属于法检且报检符合本条、属于法检且机构已完成两项要求。 -/
@[legal_model] def performance (mandatory : FactStatus) (f : Filing)
    (finishedInTime issued : FactStatus) : FactStatus × FactStatus :=
  (mandatory.and (((f.byConsignor.or f.byAgent).and f.atPlace).and f.inTime),
   mandatory.and (finishedInTime.and issued))

@[legal_model] def inspection : LegalModel
    (FactStatus → Filing → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art15
     methods := [.literal]
     conclusion := "报检主体择一，地点和期限并须满足。另核机构在统一期限内检验完毕及出具检验证单。"
     scopeNote := "只核两组履行事实，不由报检推断已出证，不另设出证期限或认定逾期责任。"
     externalFacts := ["计及免验等因素后是否必须经商检机构检验", "代理关系、报检地点与期限、统一检验期限、完检及出证事实"] },
   performance⟩

theorem filing_iff (m : FactStatus) (f : Filing) (done issued : FactStatus) :
    (inspection.expected m f done issued).1 = .established ↔
    m = .established ∧ (f.byConsignor = .established ∨ f.byAgent = .established) ∧
      f.atPlace = .established ∧ f.inTime = .established := by
  have hor (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  simp only [inspection, performance, FactStatus.and_eq_established_iff, hor, and_assoc]

theorem agency_iff (m : FactStatus) (f : Filing) (done issued : FactStatus) :
    (inspection.expected m f done issued).2 = .established ↔
    m = .established ∧ done = .established ∧ issued = .established := by
  simp only [inspection, performance, FactStatus.and_eq_established_iff]

theorem wrong_place (sender agent timely done issued : FactStatus) :
    (inspection.expected .established ⟨sender, agent, .negated, timely⟩ done issued).1 =
      .negated := by
  cases sender <;> cases agent <;> cases timely <;> rfl

theorem agent_without_certificate :
    inspection.expected .established ⟨.negated, .established, .established, .established⟩
      .established .negated = (.established, .negated) := by decide

/-! ## 第16条：只比较本次报关出口与核定的最后时点 -/

@[legal_source] def art16 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", ⟨16, 0⟩, "1"⟩
  quotation := "经商检机构检验合格发给检验证单的出口商品，应当在商检机构规定的期限内报关出口；超过期限的，应当重新报检。"

/-- 时点对依次为报关出口时点及截止时点。缺少任何一项则不能比较。 -/
@[legal_model] def refile (passed issued : FactStatus) (times : Option (Nat × Nat)) : FactStatus :=
  (passed.and issued).and (match times with
    | none => .undetermined
    | some (atTime, cutoff) => FactStatus.ofBool (decide (cutoff < atTime)))

@[legal_model] def renewal : LegalModel (FactStatus → FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := art16
     methods := [.literal]
     conclusion := "合格且获证后超过规定期限才触发本条重新报检，等于截止时点未超过。"
     scopeNote := "针对该证单下拟办或实际报关出口，未触发不表示可以出口。"
     assumptions := ["同一时间轴上以相同单位计数，截止点已含合法调整，不设固定天数。"]
     externalFacts := ["商检机构检验合格、发给检验证单及两个时点"] },
   refile⟩

theorem refile_iff (p i : FactStatus) (t d : Nat) :
    renewal.expected p i (some (t, d)) = .established ↔
      p = .established ∧ i = .established ∧ d < t := by
  simp only [renewal, refile, FactStatus.and_eq_established_iff, and_assoc]
  by_cases h : d < t <;> simp [h, FactStatus.ofBool]

theorem missing_times (p i : FactStatus) :
    renewal.expected p i none = .undetermined ↔ p ≠ .negated ∧ i ≠ .negated := by
  cases p <;> cases i <;> decide

theorem deadline_edges (d : Nat) :
    renewal.expected .established .established (some (d, d)) = .negated ∧
    renewal.expected .established .established (some (d + 1, d)) = .established := by
  simp [renewal, refile, FactStatus.ofBool, FactStatus.and]

/-! ## 第17条：两类生产者及实际使用的包装容器 -/

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", ⟨17, 0⟩, "1"⟩
  quotation := "为出口危险货物生产包装容器的企业，必须申请商检机构进行包装容器的性能鉴定。生产出口危险货物的企业，必须申请商检机构进行包装容器的使用鉴定。使用未经鉴定合格的包装容器的危险货物，不准出口。"

@[legal_model] structure PackagingResult where
  mustApplyPerformance : FactStatus
  mustApplyUse : FactStatus
  exportBar : FactStatus
  deriving DecidableEq

/-- 前两项针对被核企业，后两项针对本批货物及所用容器。 -/
@[legal_model] def packaging (containerMaker goodsMaker dangerous passed : FactStatus) :
    PackagingResult :=
  ⟨containerMaker, goodsMaker, dangerous.and passed.not⟩

@[legal_model] def dangerousGoods : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → PackagingResult) :=
  ⟨{ source := art17
     methods := [.literal]
     conclusion := "容器生产企业申请性能鉴定，货物生产企业申请使用鉴定；危险货物所用容器未经鉴定合格则禁止出口。"
     scopeNote := "生产角色可兼有。申请义务与出口禁令分别判断，不从申请或单项证书推定鉴定合格。"
     externalFacts := ["是否为出口危险货物生产容器、是否生产出口危险货物、危险货物属性、所用包装容器鉴定合格状态"] },
   packaging⟩

theorem packaging_bar_iff (c g h p : FactStatus) :
    (dangerousGoods.expected c g h p).exportBar = .established ↔
      h = .established ∧ p = .negated := by
  cases h <;> cases p <;> simp [dangerousGoods, packaging, FactStatus.and, FactStatus.not]

theorem dual_manufacturer (p : FactStatus) :
    dangerousGoods.expected .established .established .established p =
      ⟨.established, .established, p.not⟩ := by cases p <;> decide

theorem distinct_manufacturers :
    dangerousGoods.expected .established .negated .established .undetermined =
      ⟨.established, .negated, .undetermined⟩ ∧
    dangerousGoods.expected .negated .established .established .negated =
      ⟨.negated, .established, .established⟩ := by decide

/-! ## 第18条：申请先后与装运禁止独立 -/

@[legal_source] def art18 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_008", "2021-04-29", ⟨18, 0⟩, "1"⟩
  quotation := "对装运出口易腐烂变质食品的船舱和集装箱，承运人或者装箱单位必须在装货前申请检验。未经检验合格的，不准装运。"

/-- 核对一次已发生的申请。申请者身份与申请时点未核实时保留未定。 -/
@[legal_model] structure Loading where
  perishableExportFood : FactStatus
  holdOrContainer : FactStatus
  byCarrier : FactStatus
  byPacker : FactStatus
  times : Option (Nat × Nat)
  passed : FactStatus

@[legal_model] def loadingCheck (f : Loading) : FactStatus × FactStatus :=
  let scope := f.perishableExportFood.and f.holdOrContainer
  let before := match f.times with
    | none => FactStatus.undetermined
    | some (application, loading) => FactStatus.ofBool (decide (application < loading))
  (scope.and ((f.byCarrier.or f.byPacker).and before), scope.and f.passed.not)

@[legal_model] def shipment : LegalModel (Loading → FactStatus × FactStatus) :=
  ⟨{ source := art18
     methods := [.literal]
     conclusion := "承运人或装箱单位申请须先于装货；即使申请及时，未经检验合格仍禁止装运。"
     scopeNote := "仅核本条明列范围内的申请符合性和装运禁令，不排除实施条例另有要求。"
     assumptions := ["申请和装货按同一精度的可区分时点计数，仅知同日而先后不明时不输入相等时点。"]
     externalFacts := ["食品与运载工具类别、申请者身份、申请和装货时点、检验合格状态"] },
   loadingCheck⟩

theorem shipment_bar_iff (f : Loading) :
    (shipment.expected f).2 = .established ↔
    f.perishableExportFood = .established ∧ f.holdOrContainer = .established ∧
    f.passed = .negated := by
  have hn (p : FactStatus) : p.not = .established ↔ p = .negated := by cases p <;> decide
  simp only [shipment, loadingCheck, FactStatus.and_eq_established_iff, hn, and_assoc]

theorem application_order (food vessel carrier packer p : FactStatus) (a l : Nat) :
    (shipment.expected ⟨food, vessel, carrier, packer, some (a,l), p⟩).1 = .established ↔
      food = .established ∧ vessel = .established ∧
      (carrier = .established ∨ packer = .established) ∧ a < l := by
  have hor (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp only [shipment, loadingCheck, FactStatus.and_eq_established_iff, hor, and_assoc]
  by_cases h : a < l <;> simp [h, FactStatus.ofBool]

theorem unknown_order_never_confirms (food vessel carrier packer p : FactStatus) :
    (shipment.expected ⟨food, vessel, carrier, packer, none, p⟩).1 ≠ .established := by
  simp [shipment, loadingCheck, FactStatus.and_eq_established_iff]

theorem missing_order (p : FactStatus) :
    shipment.expected ⟨.established, .established, .established, .negated, none, p⟩ =
      (.undetermined, p.not) := by cases p <;> decide

theorem loading_edges :
    shipment.expected ⟨.established, .established, .established, .negated, some (0,1), .negated⟩ =
      (.established, .established) ∧
    shipment.expected ⟨.established, .established, .established, .negated, some (1,1), .established⟩ =
      (.negated, .negated) := by decide

end CnLaw.Semantics.ImportExportInspection
