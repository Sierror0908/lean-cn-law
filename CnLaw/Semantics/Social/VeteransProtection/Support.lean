import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国退役军人保障法》从报到到待遇处理
2020-11-11 通过，2021-01-01 施行。正文（北京市人民政府）：
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202609/t20260930_4887184.html

第14–16条分开核对报到、接收发证与交档。第26、42、44条区分安置、招录与工龄。
第78、79条分开核对骗取待遇、违法犯罪处理及救济。每次针对同一退役人员的一件事。
主体资格或材料一致性待核时用未定，否定只针对所问要件，不推论免责。
-/

namespace CnLaw.Semantics.VeteransProtection.Support
open CnLaw CnLaw.Organization

/-- 相同日序基准下，首末日均为已核定可以报到的日期。缺日不代表逾期。 -/
@[legal_model] def reporting : LegalModel
    (FactStatus → FactStatus → FactStatus → Option (Nat × Nat) → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 14 "1"
         "退役军人应当在规定时间内，持军队出具的退役证明到安置地人民政府退役军人工作主管部门报到。"
     methods := [.literal]
     conclusion := "核对退役军人是否在适用期间持军队退役证明向安置地主管部门报到。"
     scopeNote := "仅核本次报到。无统一天数假设，不判逾期后果。"
     assumptions := ["以同一连续日序输入已核定的首末可报到日，倒置区间不可用。"]
     externalFacts := ["主体、持证、向指定部门报到、适用区间和本次报到日。"] },
   fun veteran proof destination window day =>
     match veteran, window, day with
     | .established, some (a,b), some d =>
       if a ≤ b then (proof.and destination).and (.ofBool (decide (a ≤ d ∧ d ≤ b)))
       else .undetermined
     | _, _, _ => .undetermined⟩

theorem report_iff (v p r : FactStatus) (a b d : Nat) :
    reporting.expected v p r (some (a,b)) (some d) = .established ↔
      v = .established ∧ p = .established ∧ r = .established ∧ a ≤ d ∧ d ≤ b := by
  cases v <;> simp [reporting]
  split
  · by_cases ha : a ≤ d <;> by_cases hb : d ≤ b <;>
      simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, ha, hb]
  · simp
    omega

/-- 首日前、首日、末日、末日后均可区分，含单日区间。 -/
theorem report_edges (a b : Nat) (h : a + 1 ≤ b) :
    let check := reporting.expected .established .established .established (some (a+1,b))
    check (some a) = .negated ∧ check (some (a+1)) = .established ∧
    check (some b) = .established ∧ check (some (b+1)) = .negated := by
  simp [reporting, h, Nat.not_succ_le_self, FactStatus.ofBool, FactStatus.and]

/-- 日序从零起也可核对末日前一日、当天和后一日。 -/
theorem report_last (b : Nat) :
    let check := reporting.expected .established .established .established (some (0,b+1))
    check (some b) = .established ∧ check (some (b+1)) = .established ∧
    check (some (b+2)) = .negated := by
  simp [reporting, Nat.not_succ_le_self, FactStatus.ofBool, FactStatus.and]

theorem report_unresolved (v p r : FactStatus) (w : Option (Nat × Nat)) (d : Option Nat)
    (h : v ≠ .established ∨ w = none ∨ d = none ∨ ∃ a b, w = some (a,b) ∧ b < a) :
    reporting.expected v p r w d = .undetermined := by
  rcases h with hv | rfl | rfl | ⟨a,b,rfl,hab⟩
  · cases v <;> simp_all [reporting]
  · cases v <;> rfl
  · cases v <;> cases w <;> rfl
  · cases v <;> cases d <;> simp [reporting, Nat.not_le.mpr hab]

/-- 已接收却未发证这一事实组合。接收和发证均指安置地主管部门。 -/
@[legal_model] def cardPending : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 15 "1"
         "安置地人民政府退役军人工作主管部门在接收退役军人时，向退役军人发放退役军人优待证。"
     methods := [.literal]
     conclusion := "以实际接收退役军人为发证节点，不能从报到手续反推接收。"
     scopeNote := "只查接收时的发证状态，不判断申领程序或违法责任。"
     externalFacts := ["主管部门接收该退役军人、届时已发优待证。"] },
   fun received issued => received.and issued.not⟩

theorem pending_iff (r i : FactStatus) :
    cardPending.expected r i = .established ↔ r = .established ∧ i = .negated := by
  cases r <;> cases i <;> decide

/-- 部队交档与接收部门后续处理分别核对。 -/
@[legal_model] def fileTransfer : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 16 "1"
         "军人所在部队在军人退役时，应当及时将其人事档案移交安置地人民政府退役军人工作主管部门。"
     methods := [.literal]
     conclusion := "交档须核对退役时所在部队、移交目的地及及时性。"
     scopeNote := "不以个人报到日替代交档时限。"
     externalFacts := ["退役时所在部队身份、向安置地主管部门移交本人档案、及时性。"] },
   fun unit sent timely => match unit with
     | .established => sent.and timely
     | _ => .undetermined⟩

@[legal_model] def fileHandling : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 16 "2"
         "安置地人民政府退役军人工作主管部门应当按照国家人事档案管理有关规定，接收、保管并向有关单位移交退役军人人事档案。"
     methods := [.literal]
     conclusion := "分别核实主管部门依规接收、保管及向有关单位移交，全部确认才能肯定全程。"
     scopeNote := "只查全程是否完成，尚未到期不据此认定违法。"
     externalFacts := ["安置地主管部门身份、依规接收、保管、向有关单位移交。"] },
   fun dept received kept sent => match dept with
     | .established => (received.and kept).and sent
     | _ => .undetermined⟩

theorem files_iff (u s t g r k f : FactStatus) :
    fileTransfer.expected u s t = .established ∧ fileHandling.expected g r k f = .established ↔
      (u = .established ∧ s = .established ∧ t = .established) ∧
      (g = .established ∧ r = .established ∧ k = .established ∧ f = .established) := by
  cases u <;> cases g <;> simp [fileTransfer, fileHandling, FactStatus.and_eq_established_iff, and_assoc]

/-- 报到合规且部队及时交档，仍可能接收未明、后续转档未明。 -/
theorem separate_records (d : Nat) (issued : FactStatus) :
    reporting.expected .established .established .established (some (d,d)) (some d) = .established ∧
    fileTransfer.expected .established .established .established = .established ∧
    cardPending.expected .undetermined issued ≠ .established ∧
    fileHandling.expected .established .established .established .undetermined = .undetermined := by
  cases issued <;> simp [reporting, fileTransfer, cardPending, fileHandling] <;> decide

/-- 第26条接收单位及第42条招录单位的类别。 -/
@[legal_model, legal_non_action] inductive Employer where
  | agency | group | institution | stateEnterprise
  deriving DecidableEq

/-- 已核定的身份与安置方式配对。无法确认配对时不填。 -/
@[legal_model, legal_non_action] inductive Placement where
  | officer    -- 转业军官
  | nco        -- 安排工作的军士
  | conscript  -- 安排工作的义务兵
  deriving DecidableEq

@[legal_model] def staffUnits : LegalModel (List Employer) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 26 "1"
         "机关、群团组织、事业单位"
     methods := [.literal]
     conclusion := "三类单位承担编制保障。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.agency, .group, .institution]⟩

@[legal_model] def staffUnitsTerms : LegalModel.EnumerationMapping staffUnits :=
  { entries := [("机关", [.agency]),
                ("群团组织", [.group]),
                ("事业单位", [.institution])] }

@[legal_model] def staffRoutes : LegalModel (List Placement) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 26 "1"
         "转业军官、安排工作的军士和义务兵"
     methods := [.literal]
     conclusion := "转业限定军官，安排工作同时修饰军士和义务兵。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.officer, .nco, .conscript]⟩

@[legal_model] def staffRoutesTerms : LegalModel.EnumerationMapping staffRoutes :=
  { entries := [("转业军官", [.officer]),
                ("安排工作的军士和义务兵", [.nco, .conscript])] }

@[legal_model] def contractUnits : LegalModel (List Employer) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 26 "2"
         "国有企业"
     methods := [.literal]
     conclusion := "劳动合同与相应待遇保障由国有企业承担。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.stateEnterprise]⟩

@[legal_model] def contractUnitsTerms : LegalModel.EnumerationMapping contractUnits :=
  { entries := [("国有企业", [.stateEnterprise])] }

@[legal_model] def contractRoutes : LegalModel (List Placement) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 26 "2"
         "转业军官、安排工作的军士和义务兵"
     methods := [.literal]
     conclusion := "国有企业分支同样保留身份与安置方式的配对。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.officer, .nco, .conscript]⟩

@[legal_model] def contractRoutesTerms : LegalModel.EnumerationMapping contractRoutes :=
  { entries := [("转业军官", [.officer]),
                ("安排工作的军士和义务兵", [.nco, .conscript])] }

/-- 只核所问一款的正面条件，未识别单位或配对时不作排除判断。 -/
@[legal_model] def placementBasis (units : List Employer) (routes : List Placement)
    (unit : Option Employer) (route : Option Placement) (received : FactStatus) : FactStatus :=
  match unit, route with
  | some u, some r => (FactStatus.ofBool (decide (u ∈ units ∧ r ∈ routes))).and received
  | _, _ => .undetermined

@[legal_model] def staffing : LegalModel (Option Employer → Option Placement → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 26 "1"
         "机关、群团组织、事业单位接收安置转业军官、安排工作的军士和义务兵的，应当按照国家有关规定给予编制保障。"
     methods := [.literal]
     conclusion := "前三类单位实际接收相应安置对象时，依规定给予编制保障。"
     scopeNote := "不判断具体编制。"
     externalFacts := ["用人单位、配对、实际接收安置。"] },
   placementBasis staffUnits.expected staffRoutes.expected⟩

@[legal_model] def contracting : LegalModel (Option Employer → Option Placement → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 26 "2"
         "国有企业接收安置转业军官、安排工作的军士和义务兵的，应当按照国家规定与其签订劳动合同，保障相应待遇。"
     methods := [.literal]
     conclusion := "国有企业接收本款对象时应签订劳动合同并保障相应待遇。"
     scopeNote := "不推定合同已经签订。"
     externalFacts := ["用人单位、配对、实际接收安置。"] },
   placementBasis contractUnits.expected contractRoutes.expected⟩

/-- 第三款列明的安置方式，独立于前两款的身份配对。 -/
@[legal_model, legal_non_action] inductive Route where
  | transfer | assignedJob
  deriving DecidableEq

@[legal_model] def retainedRoutes : LegalModel (List Route) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 26 "3"
         "转业和安排工作的退役军人"
     methods := [.literal]
     conclusion := "两种安置方式择一即可。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.transfer, .assignedJob]⟩

@[legal_model] def retainedRoutesTerms : LegalModel.EnumerationMapping retainedRoutes :=
  { entries := [("转业", [.transfer]),
                ("安排工作", [.assignedJob])] }

/-- 第三款独立查转业或安排工作，不把前两款配对另加为条件。 -/
@[legal_model] def retention : LegalModel (Option Employer → Option Route → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 26 "3"
         "前两款规定的用人单位依法裁减人员时，应当优先留用接收安置的转业和安排工作的退役军人。"
     supporting := [⟨staffing.reading.source, .relatedProvision, "第一款单位。"⟩,
                    ⟨contracting.reading.source, .relatedProvision, "第二款单位。"⟩]
     methods := [.literal, .systematic]
     conclusion := "两类保障路径均可触发依法裁员时的优先留用。"
     scopeNote := "不推断绝对不得裁减。"
     externalFacts := ["单位、接收安置转业或安排工作的退役军人、依法裁减人员。"] },
   fun unit route placed cuts => match unit, route with
     | some u, some r =>
       if u ∈ staffUnits.expected ++ contractUnits.expected then
         if r ∈ retainedRoutes.expected then
           placed.and cuts
         else .undetermined
       else .undetermined
     | _, _ => .undetermined⟩

theorem placement_split (u : Employer) (r : Placement) (a : FactStatus) :
    (staffing.expected (some u) (some r) a, contracting.expected (some u) (some r) a) =
      if u = .stateEnterprise then (.negated, a) else (a, .negated) := by
  cases u <;> cases r <;> cases a <;> decide

theorem placement_unknown (u : Option Employer) (r : Option Placement) (a : FactStatus)
    (h : u = none ∨ r = none) :
    staffing.expected u r a = .undetermined ∧ contracting.expected u r a = .undetermined := by
  rcases h with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · cases u <;> exact ⟨rfl, rfl⟩

theorem retention_iff (u : Option Employer) (r : Option Route) (a c : FactStatus) :
    retention.expected u r a c = .established ↔
      u ≠ none ∧ r ≠ none ∧ a = .established ∧ c = .established := by
  cases u with
  | none => simp [retention]
  | some u =>
    cases r with
    | none => simp [retention]
    | some r => cases u <;> cases r <;> simp [retention, staffUnits, contractUnits, retainedRoutes,
        FactStatus.and_eq_established_iff]

example (u : Option Employer) (a c : FactStatus) :
    retention.expected u none a c = .undetermined := by
  cases u <;> rfl

@[legal_model] def recruiters : LegalModel (List Employer) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 42 "1"
         "机关、群团组织、事业单位和国有企业"
     methods := [.literal]
     conclusion := "招录与招聘均限这四类单位。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.agency, .group, .institution, .stateEnterprise]⟩

@[legal_model] def recruitersTerms : LegalModel.EnumerationMapping recruiters :=
  { entries := [("机关", [.agency]),
                ("群团组织", [.group]),
                ("事业单位", [.institution]),
                ("国有企业", [.stateEnterprise])] }

/-- 放宽许可的对象，不含工作年限。 -/
@[legal_model, legal_non_action] inductive Criterion where
  | age | education
  deriving DecidableEq

@[legal_model] def criteria : LegalModel (List Criterion) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 42 "1"
         "年龄和学历条件"
     methods := [.literal]
     conclusion := "只将年龄与学历列为可适当放宽的条件。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.age, .education]⟩

@[legal_model] def criteriaTerms : LegalModel.EnumerationMapping criteria :=
  { entries := [("年龄", [.age]),
                ("学历", [.education])] }

/-- 第一项给出可适当放宽的范围，第二项核对优先招录、招聘。 -/
@[legal_model] def hiring : LegalModel
    (Option Employer → FactStatus → FactStatus → FactStatus → Option (List Criterion) × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 42 "1"
         "机关、群团组织、事业单位和国有企业在招录或者招聘人员时，对退役军人的年龄和学历条件可以适当放宽，同等条件下优先招录、招聘退役军人。"
     methods := [.literal]
     conclusion := "同等条件限制优先，适当放宽的许可另行判断。"
     scopeNote := "仅核第一句，不计算幅度或保证录取。"
     externalFacts := ["单位、退役军人身份、正在招录或招聘、同等条件。"] },
   fun unit veteran recruiting equal => match unit, veteran with
     | some u, .established =>
       if u ∈ recruiters.expected then
         match recruiting with
         | .established => (some criteria.expected, equal)
         | .negated => (some [], .negated)
         | .undetermined => (none, .undetermined)
       else (none, .undetermined)
     | _, _ => (none, .undetermined)⟩

theorem hiring_split (u : Employer) (e : FactStatus) :
    hiring.expected (some u) .established .established e = (some [.age, .education], e) ∧
    hiring.expected (some u) .established .negated e = (some [], .negated) := by
  cases u <;> cases e <;> decide

theorem hiring_unknown (u : Option Employer) (v r e : FactStatus) :
    hiring.expected u v r e = (none, .undetermined) ↔
      u = none ∨ v ≠ .established ∨ r = .undetermined := by
  cases u with
  | none => simp [hiring]
  | some u => cases u <;> cases v <;> cases r <;> simp [hiring, recruiters]

/-- 同一精确时间单位，不取整。保留已核定的服役工龄和累计工龄两个结果。 -/
@[legal_model] def seniority : LegalModel
    (FactStatus → Option Nat → Option Nat → Option Nat × Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 44 "1"
         "退役军人服现役年限计算为工龄，退役后与所在单位工作年限累计计算。"
     methods := [.literal]
     conclusion := "先计入服现役年限，再与退役后所在单位工作年限相加。"
     scopeNote := "不处理社保缴费或报考资格。"
     assumptions := ["两段时间使用同一精确单位，重叠或矛盾记录须先核清。"]
     externalFacts := ["退役军人身份及期间记录一致性、服役时长、退役后本单位工作时长。"] },
   fun verified service work => match verified, service with
     | .established, some s => (some s, work.map (s + ·))
     | _, _ => (none, none)⟩

theorem credit_iff (v : FactStatus) (s w : Option Nat) (total : Nat) :
    (seniority.expected v s w).2 = some total ↔
      v = .established ∧ ∃ a b, s = some a ∧ w = some b ∧ total = a + b := by
  cases v <;> cases s <;> cases w <;> simp [seniority, eq_comm]

theorem credit_missing (v : FactStatus) (s w : Option Nat) :
    (seniority.expected v s w).2 = none ↔ v ≠ .established ∨ s = none ∨ w = none := by
  cases v <;> cases s <;> cases w <;> simp [seniority]

theorem credit_zero (s : Nat) :
    seniority.expected .established (some s) none = (some s, none) ∧
    seniority.expected .established (some s) (some 0) = (some s, some s) ∧
    seniority.expected .established (some s) (some 1) = (some s, some (s+1)) := by
  simp [seniority]

/-- 第78条只核取消相关待遇与追缴非法所得的共同事由。 -/
@[legal_model] def fraud : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 78 "1"
         "退役军人弄虚作假骗取退役相关待遇的，由县级以上地方人民政府退役军人工作主管部门取消相关待遇，追缴非法所得，"
     methods := [.literal]
     conclusion := "退役军人弄虚作假且借此取得相关待遇，触发县级以上地方主管部门取消和追缴。"
     scopeNote := "不计金额，不判处分或一般违法犯罪。"
     externalFacts := ["退役军人身份、弄虚作假、以该手段取得退役相关待遇。"] },
   fun veteran falsehood obtained =>
     match veteran, falsehood, obtained with
     | .established, .negated, .established => .undetermined
     | .established, f, o => f.and o
     | _, _, _ => .undetermined⟩

theorem fraud_iff (v f o : FactStatus) :
    fraud.expected v f o = .established ↔
      v = .established ∧ f = .established ∧ o = .established := by
  cases v <;> cases f <;> cases o <;> decide

/-- “借此取得”与手段被否定相矛盾，不能直接作否定判断。 -/
theorem fraud_evidence (v : FactStatus) :
    fraud.expected v .negated .established = .undetermined ∧
    fraud.expected v .established .undetermined = .undetermined := by
  cases v <;> decide

/-- 省级待遇处理决定的种类。 -/
@[legal_model, legal_non_action] inductive Decision where
  | suspension | reduction | cancellation
  deriving DecidableEq

@[legal_model] def measures : LegalModel (List Decision) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 79 "1"
         "中止、降低或者取消其退役相关待遇"
     methods := [.literal]
     conclusion := "三种处理结果并列，不从违法犯罪直接选定一种。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.suspension, .reduction, .cancellation]⟩

@[legal_model] def measuresTerms : LegalModel.EnumerationMapping measures :=
  { entries := [("中止", [.suspension]),
                ("降低", [.reduction]),
                ("取消", [.cancellation])] }

@[legal_model] def reviewable : LegalModel (List Decision) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 79 "2"
         "中止、降低或者取消其退役相关待遇的决定"
     methods := [.literal]
     conclusion := "三种决定均在本款救济范围。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.suspension, .reduction, .cancellation]⟩

@[legal_model] def reviewableTerms : LegalModel.EnumerationMapping reviewable :=
  { entries := [("中止", [.suspension]),
                ("降低", [.reduction]),
                ("取消", [.cancellation])] }

/-- 只核特定处理种类的依据，不把实际作出的决定当成其合法依据。 -/
@[legal_model] def treatment : LegalModel
    (FactStatus → FactStatus → (Decision → FactStatus) → Decision → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 79 "1"
         "退役军人违法犯罪的，由省级人民政府退役军人工作主管部门按照国家有关规定中止、降低或者取消其退役相关待遇，报国务院退役军人工作主管部门备案。"
     methods := [.literal]
     conclusion := "省级主管部门处理须有违法犯罪事实并按国家有关规定核对具体种类。"
     scopeNote := "只核正面依据，不判持续期间、实际决定或备案是否完成。"
     externalFacts := ["退役军人身份、违法犯罪、国家有关规定对本案各处理种类的适用依据。"] },
   fun veteran violation basis kind =>
     match veteran with
     | .established => if kind ∈ measures.expected then violation.and (basis kind) else .undetermined
     | _ => .undetermined⟩

/-- 本款列明的救济途径。 -/
@[legal_model, legal_non_action] inductive Remedy where
  | reconsideration | litigation
  deriving DecidableEq

@[legal_model] def remedies : LegalModel (List Remedy) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 79 "2"
         "可以依法申请行政复议或者提起行政诉讼"
     methods := [.literal]
     conclusion := "复议和诉讼分别是法定救济途径。"
     scopeNote := "只列本分句所指类别，个案归类须另核。" },
   [.reconsideration, .litigation]⟩

@[legal_model] def remediesTerms : LegalModel.EnumerationMapping remedies :=
  { entries := [("行政复议", [.reconsideration]),
                ("行政诉讼", [.litigation])] }

/-- 是否进入可依法申请行政复议或者提起行政诉讼的情形。 -/
@[legal_model] def challenge : LegalModel
    (FactStatus → FactStatus → Option Decision → FactStatus → Remedy → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ 79 "2"
         "退役军人对省级人民政府退役军人工作主管部门作出的中止、降低或者取消其退役相关待遇的决定不服的，可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal]
     conclusion := "退役军人不服省级主管部门已作的列明决定即可依法寻求两种救济之一，无须先证成实体依据。"
     scopeNote := "只识别本款救济入口，不判受理、期限、先后或胜诉。"
     externalFacts := ["本人身份、省级主管部门作出决定、决定种类、本人不服。"] },
   fun veteran provincial decision objection remedy =>
     match veteran, provincial, decision with
     | .established, .established, some d =>
       if d ∈ reviewable.expected then
         if remedy ∈ remedies.expected then objection else .undetermined
       else .undetermined
     | _, _, _ => .undetermined⟩

theorem treatment_iff (v x : FactStatus) (b : Decision → FactStatus) (d : Decision) :
    treatment.expected v x b d = .established ↔
      v = .established ∧ x = .established ∧ b d = .established := by
  cases v <;> cases d <;> simp [treatment, measures, FactStatus.and_eq_established_iff]

theorem challenge_iff (v p : FactStatus) (d : Option Decision) (o : FactStatus) (r : Remedy) :
    challenge.expected v p d o r = .established ↔
      v = .established ∧ p = .established ∧ d ≠ none ∧ o = .established := by
  cases d with
  | none => cases v <;> cases p <;> simp [challenge]
  | some d => cases v <;> cases p <;> cases d <;> cases r <;> simp [challenge, reviewable, remedies]

example (v p o : FactStatus) (r : Remedy) :
    challenge.expected v p none o r = .undetermined := by
  cases v <;> cases p <;> rfl

/-- 违法犯罪已明而配套依据未明，三种处理均不能径定，但已作决定仍可进入救济。 -/
theorem review_without_basis (d : Decision) (r : Remedy) :
    treatment.expected .established .established (fun _ => .undetermined) d = .undetermined ∧
    challenge.expected .established .established (some d) .established r = .established := by
  cases d <;> cases r <;> decide

example :
    let b : Decision → FactStatus
      | .reduction => .established
      | _ => .negated
    treatment.expected .established .established b .reduction = .established ∧
    treatment.expected .established .established b .cancellation = .negated ∧
    challenge.expected .established .negated (some .reduction) .established .litigation = .undetermined := by
  decide

/-- 逐组固定主法源条款，防止计算未变而引文错挂到相邻条款。 -/
example :
    [reporting.reading.source.provision].all
      (fun s => decide (s.article = 14 ∧ s.paragraph = "1")) = true ∧
    [cardPending.reading.source.provision].all
      (fun s => decide (s.article = 15 ∧ s.paragraph = "1")) = true ∧
    [fileTransfer.reading.source.provision].all
      (fun s => decide (s.article = 16 ∧ s.paragraph = "1")) = true ∧
    [fileHandling.reading.source.provision].all
      (fun s => decide (s.article = 16 ∧ s.paragraph = "2")) = true ∧
    [staffUnits.reading.source.provision,
     staffRoutes.reading.source.provision,
     staffing.reading.source.provision].all
      (fun s => decide (s.article = 26 ∧ s.paragraph = "1")) = true ∧
    [contractUnits.reading.source.provision,
     contractRoutes.reading.source.provision,
     contracting.reading.source.provision].all
      (fun s => decide (s.article = 26 ∧ s.paragraph = "2")) = true ∧
    [retainedRoutes.reading.source.provision,
     retention.reading.source.provision].all
      (fun s => decide (s.article = 26 ∧ s.paragraph = "3")) = true ∧
    [recruiters.reading.source.provision,
     criteria.reading.source.provision,
     hiring.reading.source.provision].all
      (fun s => decide (s.article = 42 ∧ s.paragraph = "1")) = true ∧
    [seniority.reading.source.provision].all
      (fun s => decide (s.article = 44 ∧ s.paragraph = "1")) = true ∧
    [fraud.reading.source.provision].all
      (fun s => decide (s.article = 78 ∧ s.paragraph = "1")) = true ∧
    [measures.reading.source.provision,
     treatment.reading.source.provision].all
      (fun s => decide (s.article = 79 ∧ s.paragraph = "1")) = true ∧
    [reviewable.reading.source.provision,
     remedies.reading.source.provision,
     challenge.reading.source.provision].all
      (fun s => decide (s.article = 79 ∧ s.paragraph = "2")) = true := by
  decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第14、15、16、26、42、44、78、79条） -/

/-- 第14条第1款：退役军人在规定时间内持退役证明报到。 -/
@[legal_model, legal_non_action] inductive Art14p1Clause where
  | reportWithCertificate
  deriving DecidableEq, Repr

@[legal_model] def art14p1Scope : LegalModel (List Art14p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 14) "1"
    "退役军人应当在规定时间内，持军队出具的退役证明到安置地人民政府退役军人工作主管部门报到。").literalModel
    "退役军人应当在规定时间内持军队出具的退役证明向安置地主管部门报到。"
    "对应第14条第1款。"
    [.reportWithCertificate]

@[legal_model] def art14p1Mapping : LegalModel.EnumerationMapping art14p1Scope :=
  art14p1Scope.mapSingle "退役军人应当在规定时间内，持军队出具的退役证明到安置地人民政府退役军人工作主管部门报到。"

@[norm_projection] def art14p1Projection :
    LegalModel.EnumerationProjection art14p1Scope :=
  art14p1Mapping.statement .duty "退役军人"
    (decode := art14p1Mapping.decodeExact
      "持军队出具的退役证明到安置地人民政府退役军人工作主管部门报到"
      "退役军人应当在规定时间内，持军队出具的退役证明到安置地人民政府退役军人工作主管部门报到。")
    (proceduralTiming := some "规定时间内")

/-- 第15条第1款：安置地主管部门接收退役军人时发放优待证。 -/
@[legal_model, legal_non_action] inductive Art15p1Clause where
  | issuePreferentialCard
  deriving DecidableEq, Repr

@[legal_model] def art15p1Scope : LegalModel (List Art15p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 15) "1"
    "安置地人民政府退役军人工作主管部门在接收退役军人时，向退役军人发放退役军人优待证。").literalModel
    "安置地主管部门在接收退役军人时向退役军人发放退役军人优待证。"
    "对应第15条第1款。"
    [.issuePreferentialCard]

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Scope :=
  art15p1Scope.mapSingle "安置地人民政府退役军人工作主管部门在接收退役军人时，向退役军人发放退役军人优待证。"

@[norm_projection] def art15p1Projection :
    LegalModel.EnumerationProjection art15p1Scope :=
  art15p1Mapping.statement .duty "安置地人民政府退役军人工作主管部门"
    (decode := art15p1Mapping.decodeExact
      "向退役军人发放退役军人优待证"
      "安置地人民政府退役军人工作主管部门在接收退役军人时，向退役军人发放退役军人优待证。")
    (prerequisites := ["接收退役军人时"])

/-- 第15条第2款：退役军人优待证管理使用办法制定（上游抽取省略「全国统一制发、统一编号」，该规范要件另作无投影字符映射，第15条诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art15p2Clause where
  | preferentialCardSubject
  | formulateCardRules
  deriving DecidableEq, Repr

@[legal_model] def art15p2Scope : LegalModel (List Art15p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 15) "2"
    "退役军人优待证全国统一制发、统一编号，管理使用办法由国务院退役军人工作主管部门会同有关部门制定。").literalModel
    "退役军人优待证管理使用办法由国务院退役军人工作主管部门会同有关部门制定（不含上游抽取省略的全国统一制发与统一编号要件）。"
    "仅核对第15条第2款上游抽取已提取的办法制定部分；「全国统一制发、统一编号」单独映射且不附投影。"
    [.preferentialCardSubject, .formulateCardRules]

@[legal_model] def art15p2Mapping : LegalModel.EnumerationMapping art15p2Scope :=
  art15p2Scope.mapAtoms
    [("退役军人优待证", .preferentialCardSubject),
     ("管理使用办法由国务院退役军人工作主管部门会同有关部门制定。", .formulateCardRules)]

theorem art15p2Mapping_decode_pinned :
    art15p2Mapping.decode "退役军人优待证" = some [.preferentialCardSubject] ∧
    art15p2Mapping.decode "管理使用办法由国务院退役军人工作主管部门会同有关部门制定。" = some [.formulateCardRules] := by
  decide


@[norm_projection] def art15p2Projection :
    LegalModel.EnumerationProjection art15p2Scope :=
  art15p2Mapping.statement .other "国务院退役军人工作主管部门会同有关部门"
    (decode := fun text => do
      guard (text == "制定退役军人优待证管理使用办法")
      let a ← art15p2Mapping.decode "退役军人优待证"
      let b ← art15p2Mapping.decode "管理使用办法由国务院退役军人工作主管部门会同有关部门制定。"
      return a ++ b)

/-- 第15条第2款全国统一制发编号字符映射（上游抽取省略，不附投影以防止支撑整条完整结论）。 -/
@[legal_model, legal_non_action] inductive Art15p2UnifiedGapClause where
  | nationwideUnifiedIssuanceAndNumbering
  deriving DecidableEq, Repr

@[legal_model] def art15p2UnifiedGapScope : LegalModel (List Art15p2UnifiedGapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 15) "2"
    "全国统一制发、统一编号").literalModel
    "退役军人优待证实行全国统一制发、统一编号。"
    "仅补齐第15条第2款上游抽取省略的全国统一制发编号原文字符映射，待复核且不计完整核验。"
    [.nationwideUnifiedIssuanceAndNumbering]

@[legal_model] def art15p2UnifiedGapMapping :
    LegalModel.EnumerationMapping art15p2UnifiedGapScope :=
  art15p2UnifiedGapScope.mapSingle "全国统一制发、统一编号"

/-- 第16条第1款：军人所在部队在军人退役时及时移交人事档案。 -/
@[legal_model, legal_non_action] inductive Art16p1Clause where
  | transferPersonnelFileTimely
  deriving DecidableEq, Repr

@[legal_model] def art16p1Scope : LegalModel (List Art16p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 16) "1"
    "军人所在部队在军人退役时，应当及时将其人事档案移交安置地人民政府退役军人工作主管部门。").literalModel
    "军人所在部队在军人退役时应当及时将人事档案移交安置地主管部门。"
    "对应第16条第1款。"
    [.transferPersonnelFileTimely]

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Scope :=
  art16p1Scope.mapSingle "军人所在部队在军人退役时，应当及时将其人事档案移交安置地人民政府退役军人工作主管部门。"

@[norm_projection] def art16p1Projection :
    LegalModel.EnumerationProjection art16p1Scope :=
  art16p1Mapping.statement .duty "军人所在部队"
    (decode := art16p1Mapping.decodeExact
      "及时将退役军人人事档案移交安置地人民政府退役军人工作主管部门"
      "军人所在部队在军人退役时，应当及时将其人事档案移交安置地人民政府退役军人工作主管部门。")
    (prerequisites := ["军人退役时"])
    (proceduralTiming := some "及时")

/-- 第16条第2款：安置地主管部门接收、保管并向有关单位移交人事档案（上游抽取省略「按照国家人事档案管理有关规定」，该依规限定另作无投影字符映射，第16条诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art16p2Clause where
  | settlementDeptDutySubject
  | receiveKeepForwardPersonnelFile
  deriving DecidableEq, Repr

@[legal_model] def art16p2Scope : LegalModel (List Art16p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 16) "2"
    "安置地人民政府退役军人工作主管部门应当按照国家人事档案管理有关规定，接收、保管并向有关单位移交退役军人人事档案。").literalModel
    "安置地主管部门接收、保管并向有关单位移交退役军人人事档案（不含上游抽取省略的国家人事档案管理有关规定限定）。"
    "仅核对第16条第2款上游抽取已提取的接收、保管与移交动作；「按照国家人事档案管理有关规定」单独映射且不附投影。"
    [.settlementDeptDutySubject, .receiveKeepForwardPersonnelFile]

@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Scope :=
  art16p2Scope.mapAtoms
    [("安置地人民政府退役军人工作主管部门应当", .settlementDeptDutySubject),
     ("接收、保管并向有关单位移交退役军人人事档案。", .receiveKeepForwardPersonnelFile)]

theorem art16p2Mapping_decode_pinned :
    art16p2Mapping.decode "安置地人民政府退役军人工作主管部门应当" = some [.settlementDeptDutySubject] ∧
    art16p2Mapping.decode "接收、保管并向有关单位移交退役军人人事档案。" = some [.receiveKeepForwardPersonnelFile] := by
  decide


@[norm_projection] def art16p2Projection :
    LegalModel.EnumerationProjection art16p2Scope :=
  art16p2Mapping.statement .duty "安置地人民政府退役军人工作主管部门"
    (decode := fun text => do
      guard (text == "接收、保管并向有关单位移交退役军人人事档案")
      let a ← art16p2Mapping.decode "安置地人民政府退役军人工作主管部门应当"
      let b ← art16p2Mapping.decode "接收、保管并向有关单位移交退役军人人事档案。"
      return a ++ b)

/-- 第16条第2款依规限定字符映射（上游抽取省略「按照国家人事档案管理有关规定」，不附投影以防止支撑整条完整结论）。 -/
@[legal_model, legal_non_action] inductive Art16p2RulesGapClause where
  | followNationalPersonnelFileRules
  deriving DecidableEq, Repr

@[legal_model] def art16p2RulesGapScope : LegalModel (List Art16p2RulesGapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 16) "2"
    "按照国家人事档案管理有关规定").literalModel
    "安置地主管部门处理退役军人人事档案须按照国家人事档案管理有关规定。"
    "仅补齐第16条第2款上游抽取省略的依规限定原文字符映射，待复核且不计完整核验。"
    [.followNationalPersonnelFileRules]

@[legal_model] def art16p2RulesGapMapping :
    LegalModel.EnumerationMapping art16p2RulesGapScope :=
  art16p2RulesGapScope.mapSingle "按照国家人事档案管理有关规定"

/-- 第26条第1款：机关、群团组织、事业单位接收安置给予编制保障。 -/
@[legal_model, legal_non_action] inductive Art26p1Clause where
  | guaranteeHeadcount
  deriving DecidableEq, Repr

@[legal_model] def art26p1Scope : LegalModel (List Art26p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 26) "1"
    "机关、群团组织、事业单位接收安置转业军官、安排工作的军士和义务兵的，应当按照国家有关规定给予编制保障。").literalModel
    "机关、群团组织、事业单位接收安置转业军官、安排工作的军士和义务兵应当给予编制保障。"
    "对应第26条第1款。"
    [.guaranteeHeadcount]

@[legal_model] def art26p1Mapping : LegalModel.EnumerationMapping art26p1Scope :=
  art26p1Scope.mapSingle
    "机关、群团组织、事业单位接收安置转业军官、安排工作的军士和义务兵的，应当按照国家有关规定给予编制保障。"

@[norm_projection] def art26p1Projection :
    LegalModel.EnumerationProjection art26p1Scope :=
  art26p1Mapping.statement .duty "机关、群团组织、事业单位"
    (decode := art26p1Mapping.decodeExact
      "按照国家有关规定给予编制保障"
      "机关、群团组织、事业单位接收安置转业军官、安排工作的军士和义务兵的，应当按照国家有关规定给予编制保障。")
    (prerequisites := ["接收安置转业军官、安排工作的军士和义务兵"])

/-- 第26条第2款：国有企业接收安置签订劳动合同并保障相应待遇。 -/
@[legal_model, legal_non_action] inductive Art26p2Clause where
  | signContractAndEnsureBenefits
  deriving DecidableEq, Repr

@[legal_model] def art26p2Scope : LegalModel (List Art26p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 26) "2"
    "国有企业接收安置转业军官、安排工作的军士和义务兵的，应当按照国家规定与其签订劳动合同，保障相应待遇。").literalModel
    "国有企业接收安置转业军官、安排工作的军士和义务兵应当签订劳动合同并保障相应待遇。"
    "对应第26条第2款。"
    [.signContractAndEnsureBenefits]

@[legal_model] def art26p2Mapping : LegalModel.EnumerationMapping art26p2Scope :=
  art26p2Scope.mapSingle
    "国有企业接收安置转业军官、安排工作的军士和义务兵的，应当按照国家规定与其签订劳动合同，保障相应待遇。"

@[norm_projection] def art26p2Projection :
    LegalModel.EnumerationProjection art26p2Scope :=
  art26p2Mapping.statement .duty "国有企业"
    (decode := art26p2Mapping.decodeExact
      "按照国家规定与其签订劳动合同，保障相应待遇"
      "国有企业接收安置转业军官、安排工作的军士和义务兵的，应当按照国家规定与其签订劳动合同，保障相应待遇。")
    (prerequisites := ["接收安置转业军官、安排工作的军士和义务兵"])

/-- 第26条第3款：前两款用人单位依法裁员时优先留用转业和安排工作的退役军人。 -/
@[legal_model, legal_non_action] inductive Art26p3Clause where
  | retainVeteransInLayoffs
  deriving DecidableEq, Repr

@[legal_model] def art26p3Scope : LegalModel (List Art26p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 26) "3"
    "前两款规定的用人单位依法裁减人员时，应当优先留用接收安置的转业和安排工作的退役军人。").literalModel
    "前两款用人单位依法裁员时应当优先留用接收安置的转业和安排工作的退役军人。"
    "对应第26条第3款。"
    [.retainVeteransInLayoffs]

@[legal_model] def art26p3Mapping : LegalModel.EnumerationMapping art26p3Scope :=
  art26p3Scope.mapSingle
    "前两款规定的用人单位依法裁减人员时，应当优先留用接收安置的转业和安排工作的退役军人。"

@[norm_projection] def art26p3Projection :
    LegalModel.EnumerationProjection art26p3Scope :=
  art26p3Mapping.statement .duty "前两款规定的用人单位"
    (decode := art26p3Mapping.decodeExact
      "优先留用接收安置的转业和安排工作的退役军人"
      "前两款规定的用人单位依法裁减人员时，应当优先留用接收安置的转业和安排工作的退役军人。")
    (prerequisites := ["依法裁减人员"])

/-- 第42条第1款前句：机关、群团组织、事业单位和国有企业招录招聘放宽条件与优先录用。 -/
@[legal_model, legal_non_action] inductive Art42p1aClause where
  | relaxConditionsAndPreferVeterans
  deriving DecidableEq, Repr

@[legal_model] def art42p1aScope : LegalModel (List Art42p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 42) "1"
    "机关、群团组织、事业单位和国有企业在招录或者招聘人员时，对退役军人的年龄和学历条件可以适当放宽，同等条件下优先招录、招聘退役军人。").literalModel
    "招录招聘人员时对退役军人年龄学历可适当放宽且同等条件优先招录招聘。"
    "对应第42条第1款第1句。"
    [.relaxConditionsAndPreferVeterans]

@[legal_model] def art42p1aMapping : LegalModel.EnumerationMapping art42p1aScope :=
  art42p1aScope.mapSingle
    "机关、群团组织、事业单位和国有企业在招录或者招聘人员时，对退役军人的年龄和学历条件可以适当放宽，同等条件下优先招录、招聘退役军人。"

@[norm_projection] def art42p1aProjection :
    LegalModel.EnumerationProjection art42p1aScope :=
  art42p1aMapping.statement .permission "机关、群团组织、事业单位和国有企业"
    (decode := art42p1aMapping.decodeExact
      "对退役军人的年龄和学历条件可以适当放宽，同等条件下优先招录、招聘退役军人"
      "机关、群团组织、事业单位和国有企业在招录或者招聘人员时，对退役军人的年龄和学历条件可以适当放宽，同等条件下优先招录、招聘退役军人。")
    (prerequisites := ["招录或者招聘人员时"])

/-- 第42条第1款后句：退役军士和义务兵服现役经历视为基层工作经历。 -/
@[legal_model, legal_non_action] inductive Art42p1bClause where
  | treatServiceAsGrassrootsExperience
  deriving DecidableEq, Repr

@[legal_model] def art42p1bScope : LegalModel (List Art42p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 42) "1"
    "退役的军士和义务兵服现役经历视为基层工作经历。").literalModel
    "退役的军士和义务兵服现役经历视为基层工作经历。"
    "对应第42条第1款第2句。"
    [.treatServiceAsGrassrootsExperience]

@[legal_model] def art42p1bMapping : LegalModel.EnumerationMapping art42p1bScope :=
  art42p1bScope.mapSingle "退役的军士和义务兵服现役经历视为基层工作经历。"

@[norm_projection] def art42p1bProjection :
    LegalModel.EnumerationProjection art42p1bScope :=
  art42p1bMapping.statement .composition "退役的军士和义务兵"
    (decode := art42p1bMapping.decodeExact
      "服现役经历视为基层工作经历"
      "退役的军士和义务兵服现役经历视为基层工作经历。")

/-- 第42条第2款：入伍前原单位人员退役后选择复职复工权利。 -/
@[legal_model, legal_non_action] inductive Art42p2Clause where
  | chooseReinstatementAfterService
  deriving DecidableEq, Repr

@[legal_model] def art42p2Scope : LegalModel (List Art42p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 42) "2"
    "退役的军士和义务兵入伍前是机关、群团组织、事业单位或者国有企业人员的，退役后可以选择复职复工。").literalModel
    "入伍前是机关、群团组织、事业单位或国有企业人员的军士和义务兵退役后可选择复职复工。"
    "对应第42条第2款。"
    [.chooseReinstatementAfterService]

@[legal_model] def art42p2Mapping : LegalModel.EnumerationMapping art42p2Scope :=
  art42p2Scope.mapSingle
    "退役的军士和义务兵入伍前是机关、群团组织、事业单位或者国有企业人员的，退役后可以选择复职复工。"

@[norm_projection] def art42p2Projection :
    LegalModel.EnumerationProjection art42p2Scope :=
  art42p2Mapping.statement .right "退役的军士和义务兵"
    (decode := art42p2Mapping.decodeExact
      "可以选择复职复工"
      "退役的军士和义务兵入伍前是机关、群团组织、事业单位或者国有企业人员的，退役后可以选择复职复工。")
    (prerequisites := ["入伍前是机关、群团组织、事业单位或者国有企业人员"])
    (proceduralTiming := some "退役后")

/-- 第44条第1款：退役军人服现役年限计算为工龄并累计计算。 -/
@[legal_model, legal_non_action] inductive Art44p1Clause where
  | accumulateServiceAsSeniority
  deriving DecidableEq, Repr

@[legal_model] def art44p1Scope : LegalModel (List Art44p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 44) "1"
    "退役军人服现役年限计算为工龄，退役后与所在单位工作年限累计计算。").literalModel
    "退役军人服现役年限计算为工龄，退役后与所在单位工作年限累计计算。"
    "对应第44条第1款。"
    [.accumulateServiceAsSeniority]

@[legal_model] def art44p1Mapping : LegalModel.EnumerationMapping art44p1Scope :=
  art44p1Scope.mapSingle "退役军人服现役年限计算为工龄，退役后与所在单位工作年限累计计算。"

@[norm_projection] def art44p1Projection :
    LegalModel.EnumerationProjection art44p1Scope :=
  art44p1Mapping.statement .composition "退役军人"
    (decode := art44p1Mapping.decodeExact
      "服现役年限计算为工龄，退役后与所在单位工作年限累计计算"
      "退役军人服现役年限计算为工龄，退役后与所在单位工作年限累计计算。")
    (proceduralTiming := some "退役后")

/-- 第78条第1款：弄虚作假骗取退役相关待遇的取消追缴与处分。 -/
@[legal_model, legal_non_action] inductive Art78p1Clause where
  | cancelRecoverAndDisciplineFraud
  deriving DecidableEq, Repr

@[legal_model] def art78p1Scope : LegalModel (List Art78p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 78) "1"
    "退役军人弄虚作假骗取退役相关待遇的，由县级以上地方人民政府退役军人工作主管部门取消相关待遇，追缴非法所得，并由其所在单位或者有关部门依法给予处分。").literalModel
    "退役军人弄虚作假骗取相关待遇的取消待遇、追缴非法所得并依法给予处分。"
    "对应第78条第1款。"
    [.cancelRecoverAndDisciplineFraud]

@[legal_model] def art78p1Mapping : LegalModel.EnumerationMapping art78p1Scope :=
  art78p1Scope.mapSingle
    "退役军人弄虚作假骗取退役相关待遇的，由县级以上地方人民政府退役军人工作主管部门取消相关待遇，追缴非法所得，并由其所在单位或者有关部门依法给予处分。"

@[norm_projection] def art78p1Projection :
    LegalModel.EnumerationProjection art78p1Scope :=
  art78p1Mapping.statement .penalty "弄虚作假骗取退役相关待遇的退役军人"
    (decode := art78p1Mapping.decodeExact
      "由县级以上地方人民政府退役军人工作主管部门取消相关待遇，追缴非法所得，并由其所在单位或者有关部门依法给予处分"
      "退役军人弄虚作假骗取退役相关待遇的，由县级以上地方人民政府退役军人工作主管部门取消相关待遇，追缴非法所得，并由其所在单位或者有关部门依法给予处分。")
    (prerequisites := ["弄虚作假骗取退役相关待遇"])

/-- 第79条第1款：退役军人违法犯罪的省级待遇中止降低取消与报备。 -/
@[legal_model, legal_non_action] inductive Art79p1Clause where
  | adjustBenefitsForUnlawfulAct
  deriving DecidableEq, Repr

@[legal_model] def art79p1Scope : LegalModel (List Art79p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 79) "1"
    "退役军人违法犯罪的，由省级人民政府退役军人工作主管部门按照国家有关规定中止、降低或者取消其退役相关待遇，报国务院退役军人工作主管部门备案。").literalModel
    "退役军人违法犯罪由省级主管部门中止、降低或取消待遇并报国务院主管部门备案。"
    "对应第79条第1款。"
    [.adjustBenefitsForUnlawfulAct]

@[legal_model] def art79p1Mapping : LegalModel.EnumerationMapping art79p1Scope :=
  art79p1Scope.mapSingle
    "退役军人违法犯罪的，由省级人民政府退役军人工作主管部门按照国家有关规定中止、降低或者取消其退役相关待遇，报国务院退役军人工作主管部门备案。"

@[norm_projection] def art79p1Projection :
    LegalModel.EnumerationProjection art79p1Scope :=
  art79p1Mapping.statement .penalty "违法犯罪的退役军人"
    (decode := art79p1Mapping.decodeExact
      "由省级人民政府退役军人工作主管部门按照国家有关规定中止、降低或者取消其退役相关待遇，报国务院退役军人工作主管部门备案"
      "退役军人违法犯罪的，由省级人民政府退役军人工作主管部门按照国家有关规定中止、降低或者取消其退役相关待遇，报国务院退役军人工作主管部门备案。")
    (prerequisites := ["退役军人违法犯罪"])

/-- 第79条第2款：不服省级待遇处理决定的行政复议与行政诉讼救济权。 -/
@[legal_model, legal_non_action] inductive Art79p2Clause where
  | seekAdministrativeReviewOrSuit
  deriving DecidableEq, Repr

@[legal_model] def art79p2Scope : LegalModel (List Art79p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_026", "2020-11-11"⟩ (.ordinary 79) "2"
    "退役军人对省级人民政府退役军人工作主管部门作出的中止、降低或者取消其退役相关待遇的决定不服的，可以依法申请行政复议或者提起行政诉讼。").literalModel
    "退役军人不服省级主管部门待遇处理决定可以依法申请行政复议或者提起行政诉讼。"
    "对应第79条第2款。"
    [.seekAdministrativeReviewOrSuit]

@[legal_model] def art79p2Mapping : LegalModel.EnumerationMapping art79p2Scope :=
  art79p2Scope.mapSingle
    "退役军人对省级人民政府退役军人工作主管部门作出的中止、降低或者取消其退役相关待遇的决定不服的，可以依法申请行政复议或者提起行政诉讼。"

@[norm_projection] def art79p2Projection :
    LegalModel.EnumerationProjection art79p2Scope :=
  art79p2Mapping.statement .right "退役军人"
    (decode := art79p2Mapping.decodeExact
      "对省级人民政府退役军人工作主管部门作出的中止、降低或者取消其退役相关待遇的决定不服的，可以依法申请行政复议或者提起行政诉讼"
      "退役军人对省级人民政府退役军人工作主管部门作出的中止、降低或者取消其退役相关待遇的决定不服的，可以依法申请行政复议或者提起行政诉讼。")
    (prerequisites := ["对省级人民政府退役军人工作主管部门作出的中止、降低或者取消其退役相关待遇的决定不服"])

end CnLaw.Semantics.VeteransProtection.Support
