import Init

/-!
# CnLaw.Semantics.EmployeeRepresentativeDirector — 《公司法》职工董事强制设置语义建模与守恒证明

版本与口径：本模块依据《中华人民共和国公司法》（2023 年 12 月 29 日第十四届全国人民代表大会常务委员会
第七次会议第二次修订，2024 年 7 月 1 日起施行）第六十八条第一款（语料 `corpus/company_law.md` 第 385 行）
及第一百二十条第一款、第二款（第 669–671 行），对有限责任公司与股份有限公司董事会成员人数下限、
职工人数三百人以上强制设置职工董事的义务及依法设监事会并有公司职工代表的豁免情形进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 68 条、第 120 条简称指代。

计量口径：本模块不涉货币金额；职工人数与董事会成员人数均以 `Option Nat` 承载（`none` 表示尚未核定，
不静默归零）。

1. **三百人以上强制设置与监事会豁免规则**（第 68 条第 1 款）：“有限责任公司董事会成员为三人以上，其成员中可以有公司职工代表。职工人数三百人以上的有限责任公司，除依法设监事会并有公司职工代表的外，其董事会成员中应当有公司职工代表。”经证明：豁免强制设置职工董事当且仅当公司依法设监事会并有公司职工代表
   （`art68_exempt_iff_supervisory_board_with_rep`）；仅设审计委员会而不设监事会不构成豁免
   （`art68_audit_committee_not_exempt`）；职工人数不足 300 人时为可以而非应当（`art68_below_300_optional`）；
   职工人数达到 300 人以上且不具豁免情形时应当有公司职工代表，反之具备豁免情形时非强制
   （`art68_300_or_more_non_exempt_mandatory`、`art68_300_or_more_exempt_optional`、`art68_mandatory_iff`）；
   职工人数缺失（`none`）时返回 `none`（`art68_missing_employee_count_req_none`）。

2. **董事会合规核验与股份有限公司准用**（第 68 条第 1 款、第 120 条）：“股份有限公司设董事会，本法第一百二十八条另有规定的除外。”“本法第六十七条、第六十八条第一款、第七十条、第七十一条的规定，适用于股份有限公司。”经证明：
   职工人数或董事会人数缺失时合规核验返回 `none`（`art68_missing_board_or_emp_compliance_none`）；董事会成员少于
   3 人直接判定不合规（`art68_board_below_three_noncompliant`）；强制情形下董事会无职工代表不合规，至少设 1 名
   职工代表且总人数不少于 3 人时合规（`art68_mandatory_zero_emp_director_noncompliant`、
   `art68_mandatory_with_emp_director_compliant`）；非强制情形下董事会人数不少于 3 人即合规
   （`art68_optional_board_at_least_three_compliant`）；股份有限公司与有限责任公司适用完全一致的判定规则
   （`art120_joint_stock_same_as_llc`）；职工董事席位与非职工董事席位之和恒等于董事会总人数
   （`art68_board_seat_partition_conserved`）。

3. **具体算例**（第 68 条第 1 款、第 120 条）：设公司仅设审计委员会而不设监事会、董事会成员 5 人：职工人数
   299 人时设职工董事为非强制且零职工董事合规，职工人数 300 人时转为强制、零职工董事不合规而设 1 名职工董事
   合规；职工人数或董事会人数为 `none` 时返回 `none`（`art68_300_employee_boundary_concrete`）。另设职工
   500 人的有限责任公司与股份有限公司：依法设监事会并有职工代表时零职工董事仍合规；设监事会但无职工代表或
   仅设审计委员会时零职工董事不合规；董事会成员仅 2 人时不合规（`art68_art120_exemption_and_form_concrete`）。

建模边界：本模块不建模职工代表大会、职工大会或其他民主选举产生程序，不建模第 128 条规模较小或股东人数较少
股份有限公司不设董事会的例外，亦不重复建模董事会表决与关联回避（见既有 `Company/BoardRecusal.lean`）。
-/

namespace CnLaw.Semantics.EmployeeRepresentativeDirector

/-! ## 一、公司形态、监督机构与合规状态定义（第 68 条第 1 款、第 120 条） -/

/-- 公司组织形态（第 68 条第 1 款、第 120 条）。 -/
inductive CompanyForm where
  /-- 有限责任公司（直接适用第 68 条第 1 款） -/
  | limitedLiability
  /-- 股份有限公司（依第 120 条第 2 款准用第 68 条第 1 款） -/
  | jointStock
  deriving Repr, DecidableEq

/-- 公司监督机构设置情形（第 68 条第 1 款、第 69 条、第 121 条）。 -/
inductive SupervisoryStructure where
  /-- 依法设监事会并有公司职工代表（豁免强制职工董事） -/
  | supervisoryBoardWithEmployeeRep
  /-- 设监事会但无公司职工代表 -/
  | supervisoryBoardWithoutEmployeeRep
  /-- 在董事会中设审计委员会，不设监事会 -/
  | auditCommitteeOnly
  /-- 仅设一名监事或不设监事会 -/
  | soleSupervisorOrNone
  deriving Repr, DecidableEq

/-- 监事会职工代表豁免判定（第 68 条第 1 款）：仅依法设监事会并有公司职工代表时豁免。 -/
def isExemptBySupervisoryBoard (s : SupervisoryStructure) : Bool :=
  match s with
  | .supervisoryBoardWithEmployeeRep => true
  | _ => false

/-- 董事会职工代表设置义务等级（第 68 条第 1 款）。 -/
inductive EmployeeDirectorRequirement where
  /-- 应当有公司职工代表（强制） -/
  | mandatory
  /-- 可以有公司职工代表（非强制） -/
  | optional
  deriving Repr, DecidableEq

/-- 职工董事设置义务判定（第 68 条第 1 款、第 120 条第 2 款）：职工人数缺失时返回 `none`。 -/
def evalEmployeeDirectorRequirement (employeeCount : Option Nat)
    (sup : SupervisoryStructure) : Option EmployeeDirectorRequirement :=
  match employeeCount with
  | none => none
  | some emp =>
    if emp ≥ 300 && !isExemptBySupervisoryBoard sup then
      some .mandatory
    else
      some .optional

/-- 董事会组成合规核验输入：职工人数与董事会成员人数均以 `Option Nat` 承载。 -/
structure BoardEmployeeRepInput where
  /-- 公司形态 -/
  companyForm : CompanyForm
  /-- 公司职工人数 -/
  employeeCount : Option Nat
  /-- 董事会成员总人数 -/
  boardMemberCount : Option Nat
  /-- 监督机构设置情形 -/
  supervisoryStructure : SupervisoryStructure
  /-- 董事会中公司职工代表人数 -/
  employeeDirectorCount : Nat
  deriving Repr, DecidableEq

/-- 董事会组成合规核验结果（第 68 条第 1 款、第 120 条）。 -/
inductive BoardComplianceStatus where
  /-- 强制情形且董事会人数不少于 3 人、含有职工代表，合规 -/
  | compliantMandatory
  /-- 非强制情形且董事会人数不少于 3 人，合规 -/
  | compliantOptional
  /-- 董事会成员少于 3 人，违反第 68 条第 1 款 -/
  | nonCompliantBoardTooSmall
  /-- 职工人数 300 人以上且无豁免，但董事会中无公司职工代表，不合规 -/
  | nonCompliantMissingEmployeeDirector
  /-- 职工董事人数超过董事会总人数，数据无效 -/
  | invalidEmployeeDirectorExceedsBoard
  deriving Repr, DecidableEq

/-- 董事会非职工董事席位数（用于席位守恒校验）。 -/
def nonEmployeeDirectorCount (boardMemberCount employeeDirectorCount : Nat) : Nat :=
  boardMemberCount - employeeDirectorCount

/-- 董事会职工代表合规核验函数（第 68 条第 1 款、第 120 条）：人数缺失时返回 `none`。 -/
def evalBoardCompliance (inp : BoardEmployeeRepInput) : Option BoardComplianceStatus :=
  match evalEmployeeDirectorRequirement inp.employeeCount inp.supervisoryStructure,
        inp.boardMemberCount with
  | none, _ => none
  | _, none => none
  | some req, some board =>
    if inp.employeeDirectorCount > board then
      some .invalidEmployeeDirectorExceedsBoard
    else if board < 3 then
      some .nonCompliantBoardTooSmall
    else
      match req with
      | .mandatory =>
        if inp.employeeDirectorCount ≥ 1 then
          some .compliantMandatory
        else
          some .nonCompliantMissingEmployeeDirector
      | .optional =>
        some .compliantOptional

/-! ## 二、规则定理、准用定理、席位守恒与具体算例 -/

/-- 监事会豁免充要定理（第 68 条第 1 款）：豁免当且仅当依法设监事会并有公司职工代表。 -/
theorem art68_exempt_iff_supervisory_board_with_rep (s : SupervisoryStructure) :
    isExemptBySupervisoryBoard s = true ↔ s = .supervisoryBoardWithEmployeeRep := by
  cases s <;> simp [isExemptBySupervisoryBoard]

/-- 审计委员会不构成豁免定理（第 68 条第 1 款、第 69 条、第 121 条）：设审计委员会不设监事会不豁免职工董事义务。 -/
theorem art68_audit_committee_not_exempt :
    isExemptBySupervisoryBoard .auditCommitteeOnly = false := by
  decide

/-- 职工人数缺失保留定理（第 68 条第 1 款）：职工人数为 `none` 时返回 `none`。 -/
theorem art68_missing_employee_count_req_none (sup : SupervisoryStructure) :
    evalEmployeeDirectorRequirement none sup = none := by
  simp [evalEmployeeDirectorRequirement]

/-- 职工人数不足三百人非强制定理（第 68 条第 1 款）。 -/
theorem art68_below_300_optional (emp : Nat) (sup : SupervisoryStructure) (hlt : emp < 300) :
    evalEmployeeDirectorRequirement (some emp) sup = some .optional := by
  have hnot : ¬ emp ≥ 300 := by omega
  simp [evalEmployeeDirectorRequirement, hnot]

/-- 三百人以上具备监事会豁免非强制定理（第 68 条第 1 款）。 -/
theorem art68_300_or_more_exempt_optional (emp : Nat) :
    evalEmployeeDirectorRequirement (some emp) .supervisoryBoardWithEmployeeRep = some .optional := by
  simp [evalEmployeeDirectorRequirement, isExemptBySupervisoryBoard]

/-- 三百人以上无豁免强制设置定理（第 68 条第 1 款）。 -/
theorem art68_300_or_more_non_exempt_mandatory (emp : Nat) (sup : SupervisoryStructure)
    (hge : emp ≥ 300) (hnot : isExemptBySupervisoryBoard sup = false) :
    evalEmployeeDirectorRequirement (some emp) sup = some .mandatory := by
  simp [evalEmployeeDirectorRequirement, hge, hnot]

/-- 强制设置职工董事充要定理（第 68 条第 1 款）。 -/
theorem art68_mandatory_iff (emp : Nat) (sup : SupervisoryStructure) :
    evalEmployeeDirectorRequirement (some emp) sup = some .mandatory ↔
      emp ≥ 300 ∧ sup ≠ .supervisoryBoardWithEmployeeRep := by
  cases sup <;> simp [evalEmployeeDirectorRequirement, isExemptBySupervisoryBoard]

/-- 合规核验人数缺失保留定理（第 68 条第 1 款）：职工人数或董事会人数为 `none` 时返回 `none`。 -/
theorem art68_missing_board_or_emp_compliance_none (inp : BoardEmployeeRepInput)
    (h : inp.employeeCount = none ∨ inp.boardMemberCount = none) :
    evalBoardCompliance inp = none := by
  rcases h with he | hb
  · simp [evalBoardCompliance, evalEmployeeDirectorRequirement, he]
  · cases hreq : evalEmployeeDirectorRequirement inp.employeeCount inp.supervisoryStructure <;>
      simp [evalBoardCompliance, hreq, hb]

/-- 董事会人数下限不合规定理（第 68 条第 1 款）：董事会成员少于 3 人不合规。 -/
theorem art68_board_below_three_noncompliant (inp : BoardEmployeeRepInput) (emp board : Nat)
    (he : inp.employeeCount = some emp) (hb : inp.boardMemberCount = some board)
    (hle : inp.employeeDirectorCount ≤ board) (hlt : board < 3) :
    evalBoardCompliance inp = some .nonCompliantBoardTooSmall := by
  have hngt : ¬ inp.employeeDirectorCount > board := by omega
  cases hreq : evalEmployeeDirectorRequirement (some emp) inp.supervisoryStructure with
  | none => simp [evalEmployeeDirectorRequirement] at hreq; split at hreq <;> cases hreq
  | some r => simp [evalBoardCompliance, he, hb, hreq, hngt, hlt]

/-- 强制情形零职工董事不合规定理（第 68 条第 1 款）。 -/
theorem art68_mandatory_zero_emp_director_noncompliant (inp : BoardEmployeeRepInput)
    (emp board : Nat)
    (he : inp.employeeCount = some emp) (hb : inp.boardMemberCount = some board)
    (h300 : emp ≥ 300) (hnot : isExemptBySupervisoryBoard inp.supervisoryStructure = false)
    (hboard : board ≥ 3) (hzero : inp.employeeDirectorCount = 0) :
    evalBoardCompliance inp = some .nonCompliantMissingEmployeeDirector := by
  have hreq : evalEmployeeDirectorRequirement (some emp) inp.supervisoryStructure =
      some .mandatory := art68_300_or_more_non_exempt_mandatory emp _ h300 hnot
  have hnlt : ¬ board < 3 := by omega
  simp [evalBoardCompliance, he, hb, hreq, hnlt, hzero]

/-- 强制情形设职工董事合规定理（第 68 条第 1 款）。 -/
theorem art68_mandatory_with_emp_director_compliant (inp : BoardEmployeeRepInput)
    (emp board : Nat)
    (he : inp.employeeCount = some emp) (hb : inp.boardMemberCount = some board)
    (h300 : emp ≥ 300) (hnot : isExemptBySupervisoryBoard inp.supervisoryStructure = false)
    (hboard : board ≥ 3) (hge1 : inp.employeeDirectorCount ≥ 1)
    (hle : inp.employeeDirectorCount ≤ board) :
    evalBoardCompliance inp = some .compliantMandatory := by
  have hreq : evalEmployeeDirectorRequirement (some emp) inp.supervisoryStructure =
      some .mandatory := art68_300_or_more_non_exempt_mandatory emp _ h300 hnot
  have hngt : ¬ inp.employeeDirectorCount > board := by omega
  have hnlt : ¬ board < 3 := by omega
  simp [evalBoardCompliance, he, hb, hreq, hngt, hnlt, hge1]

/-- 非强制情形合规定理（第 68 条第 1 款）：非强制情形下董事会成员不少于 3 人即合规。 -/
theorem art68_optional_board_at_least_three_compliant (inp : BoardEmployeeRepInput)
    (board : Nat)
    (hreq : evalEmployeeDirectorRequirement inp.employeeCount inp.supervisoryStructure =
      some .optional)
    (hb : inp.boardMemberCount = some board)
    (hboard : board ≥ 3) (hle : inp.employeeDirectorCount ≤ board) :
    evalBoardCompliance inp = some .compliantOptional := by
  have hngt : ¬ inp.employeeDirectorCount > board := by omega
  have hnlt : ¬ board < 3 := by omega
  simp [evalBoardCompliance, hreq, hb, hngt, hnlt]

/-- 股份有限公司准用一致定理（第 120 条第 2 款）：股份有限公司与有限责任公司适用完全一致的合规判定。 -/
theorem art120_joint_stock_same_as_llc (emp board : Option Nat)
    (sup : SupervisoryStructure) (empDir : Nat) :
    evalBoardCompliance
      { companyForm := .jointStock, employeeCount := emp,
        boardMemberCount := board, supervisoryStructure := sup,
        employeeDirectorCount := empDir } =
    evalBoardCompliance
      { companyForm := .limitedLiability, employeeCount := emp,
        boardMemberCount := board, supervisoryStructure := sup,
        employeeDirectorCount := empDir } := by
  rfl

/-- 董事会席位守恒定理：职工董事人数与非职工董事人数之和恒等于董事会总人数。 -/
theorem art68_board_seat_partition_conserved (board empDir : Nat) (hle : empDir ≤ board) :
    empDir + nonEmployeeDirectorCount board empDir = board := by
  unfold nonEmployeeDirectorCount
  omega

/-- 具体算例一（第 68 条第 1 款）：仅设审计委员会、董事会 5 人时，职工 299 人非强制且零职工董事合规，
职工 300 人强制且零职工董事不合规、设 1 名职工董事合规；人数为 `none` 时返回 `none`。 -/
theorem art68_300_employee_boundary_concrete :
    evalEmployeeDirectorRequirement (some 299) .auditCommitteeOnly = some .optional ∧
    evalEmployeeDirectorRequirement (some 300) .auditCommitteeOnly = some .mandatory ∧
    evalBoardCompliance
      { companyForm := .limitedLiability, employeeCount := some 299,
        boardMemberCount := some 5, supervisoryStructure := .auditCommitteeOnly,
        employeeDirectorCount := 0 } = some .compliantOptional ∧
    evalBoardCompliance
      { companyForm := .limitedLiability, employeeCount := some 300,
        boardMemberCount := some 5, supervisoryStructure := .auditCommitteeOnly,
        employeeDirectorCount := 0 } = some .nonCompliantMissingEmployeeDirector ∧
    evalBoardCompliance
      { companyForm := .limitedLiability, employeeCount := some 300,
        boardMemberCount := some 5, supervisoryStructure := .auditCommitteeOnly,
        employeeDirectorCount := 1 } = some .compliantMandatory ∧
    evalBoardCompliance
      { companyForm := .limitedLiability, employeeCount := none,
        boardMemberCount := some 5, supervisoryStructure := .auditCommitteeOnly,
        employeeDirectorCount := 0 } = none ∧
    evalBoardCompliance
      { companyForm := .limitedLiability, employeeCount := some 300,
        boardMemberCount := none, supervisoryStructure := .auditCommitteeOnly,
        employeeDirectorCount := 1 } = none := by
  decide

/-- 具体算例二（第 68 条第 1 款、第 120 条）：职工 500 人的有限责任公司与股份有限公司，
依法设监事会并有职工代表时零职工董事仍合规；设监事会但无职工代表时不合规；董事会仅 2 人不合规。 -/
theorem art68_art120_exemption_and_form_concrete :
    evalBoardCompliance
      { companyForm := .limitedLiability, employeeCount := some 500,
        boardMemberCount := some 5, supervisoryStructure := .supervisoryBoardWithEmployeeRep,
        employeeDirectorCount := 0 } = some .compliantOptional ∧
    evalBoardCompliance
      { companyForm := .jointStock, employeeCount := some 500,
        boardMemberCount := some 7, supervisoryStructure := .supervisoryBoardWithEmployeeRep,
        employeeDirectorCount := 0 } = some .compliantOptional ∧
    evalBoardCompliance
      { companyForm := .jointStock, employeeCount := some 500,
        boardMemberCount := some 7, supervisoryStructure := .supervisoryBoardWithoutEmployeeRep,
        employeeDirectorCount := 0 } = some .nonCompliantMissingEmployeeDirector ∧
    evalBoardCompliance
      { companyForm := .jointStock, employeeCount := some 500,
        boardMemberCount := some 7, supervisoryStructure := .auditCommitteeOnly,
        employeeDirectorCount := 1 } = some .compliantMandatory ∧
    evalBoardCompliance
      { companyForm := .limitedLiability, employeeCount := some 100,
        boardMemberCount := some 2, supervisoryStructure := .soleSupervisorOrNone,
        employeeDirectorCount := 0 } = some .nonCompliantBoardTooSmall := by
  decide

/-- Main.lean 演示输出入口：展示第 68 条第 1 款与第 120 条职工董事强制设置算例。 -/
def demoOutput : IO Unit := do
  let emp299 : BoardEmployeeRepInput :=
    { companyForm := .limitedLiability, employeeCount := some 299,
      boardMemberCount := some 5, supervisoryStructure := .auditCommitteeOnly,
      employeeDirectorCount := 0 }
  let emp300Fail : BoardEmployeeRepInput :=
    { companyForm := .limitedLiability, employeeCount := some 300,
      boardMemberCount := some 5, supervisoryStructure := .auditCommitteeOnly,
      employeeDirectorCount := 0 }
  let emp500Exempt : BoardEmployeeRepInput :=
    { companyForm := .jointStock, employeeCount := some 500,
      boardMemberCount := some 7, supervisoryStructure := .supervisoryBoardWithEmployeeRep,
      employeeDirectorCount := 0 }
  IO.println ""
  IO.println "《公司法》第68条第1款、第120条职工董事强制设置"
  IO.println s!"    - 审计委员会模式下职工299人(零职工董事): {repr (evalBoardCompliance emp299)}"
  IO.println s!"    - 审计委员会模式下职工300人(零职工董事): {repr (evalBoardCompliance emp300Fail)}"
  IO.println s!"    - 股份有限公司500人设含职工代表监事会(零职工董事): {repr (evalBoardCompliance emp500Exempt)}"

end CnLaw.Semantics.EmployeeRepresentativeDirector
