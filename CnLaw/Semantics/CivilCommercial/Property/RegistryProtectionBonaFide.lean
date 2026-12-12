/-!
# 《民法典》物权编不动产异议登记、预告登记失效与善意取得阻断

基于 `corpus/civil_code_property.md` 第二百二十、二百二十一、三百一十一条及
`corpus/civil_code_property_interp1.md` 第四、五、十四、十五、二十条，形式化以下核心规则：
1. 异议登记自登记之日起十五日内不起诉即失效（第 220 条第 2 款）；
2. 预告登记后未经预告登记权利人同意处分不动产不发生物权效力（第 221 条第 1 款、解释第 4 条）；
3. 债权消灭（含买卖协议无效、被撤销或放弃债权，解释第 5 条）或自能够进行不动产登记之日起九十日内未申请登记的，预告登记失效（第 221 条第 2 款）；
4. 不动产善意取得要件（第 311 条、解释第 14、20 条）与有效异议登记、有效预告登记及查封限制对善意认定的法定阻断（解释第 15 条）。

## 建模边界（未建模范围）
- 异议登记不当损害赔偿数额（第 220 条第 2 款后段）与无处分权人损害赔偿责任（第 311 条第 2 款）属外部侵权/违约损害量化；
- “合理的价格”（解释第 18 条）与受让人是否实际知情或具有重大过失（解释第 14、15 条第 4–5 项）由外部布尔前提传入；
- “能够进行不动产登记之日”的事实认定及登记机构审查程序不在本模块内。
-/

namespace CnLaw.Semantics.RegistryProtectionBonaFide

/-- 异议登记状态输入（日单位）。 -/
structure ObjectionReg where
  /-- 异议登记日，`none` 表示登记簿上未记载异议登记。 -/
  registeredDay : Option Nat
  /-- 申请人提起诉讼之日，`none` 表示尚未起诉。 -/
  lawsuitFiledDay : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第二百二十条第二款：
"不动产登记簿记载的权利人不同意更正的，利害关系人可以申请异议登记。
登记机构予以异议登记，申请人自异议登记之日起十五日内不提起诉讼的，异议登记失效。"

判定在 `queryDay` 当日异议登记是否有效：
- 无登记（`none`）或 `queryDay < d` 时无效；
- 若在 `[d, d + 15]` 内已起诉，则不因 15 日届满而自动失效；
- 否则仅在 `d ≤ queryDay ∧ queryDay ≤ d + 15` 期间有效，第 `d + 16` 日起自动失效。 -/
def isObjectionValid (o : ObjectionReg) (queryDay : Nat) : Bool :=
  match o.registeredDay with
  | none => false
  | some d =>
      if queryDay < d then
        false
      else
        let suedInTime : Bool :=
          match o.lawsuitFiledDay with
          | none => false
          | some f => decide (d ≤ f ∧ f ≤ d + 15)
        suedInTime || decide (queryDay ≤ d + 15)

/-- 预告登记状态输入（日单位）。 -/
structure PreNoticeReg where
  /-- 预告登记日，`none` 表示未办理预告登记。 -/
  registeredDay : Option Nat
  /-- 债权是否已消灭（含合同无效、被撤销或放弃债权，解释第 5 条）。 -/
  claimExtinguished : Bool
  /-- 能够进行不动产登记之日，`none` 表示尚未具备办理本登记条件。 -/
  canRegisterDay : Option Nat
  /-- 预告登记权利人申请本登记之日，`none` 表示尚未申请。 -/
  appliedRegisterDay : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第二百二十一条第二款与《物权编解释（一）》第五条：
"预告登记后，债权消灭或者自能够进行不动产登记之日起九十日内未申请登记的，预告登记失效。"

判定在 `queryDay` 当日预告登记是否仍处于有效期内。 -/
def isPreNoticeValid (p : PreNoticeReg) (queryDay : Nat) : Bool :=
  match p.registeredDay with
  | none => false
  | some d =>
      if queryDay < d || p.claimExtinguished then
        false
      else
        match p.canRegisterDay with
        | none => true
        | some c =>
            let appliedInTime : Bool :=
              match p.appliedRegisterDay with
              | none => false
              | some a => decide (c ≤ a ∧ a ≤ c + 90)
            appliedInTime || decide (queryDay ≤ c + 90)

/-- 《民法典》第二百二十一条第一款与《物权编解释（一）》第四条：
"预告登记后，未经预告登记的权利人同意，处分该不动产的，不发生物权效力。" -/
def preNoticeAllowsPropertyEffect
    (p : PreNoticeReg) (disposalDay : Nat) (holderConsented : Bool) : Bool :=
  if isPreNoticeValid p disposalDay then
    holderConsented
  else
    true

/-- 不动产无权处分受让人善意取得审查输入。 -/
structure ImmovableTransferCase where
  /-- 转让登记完成日（解释第 17 条善意认定基准时）。 -/
  transferRegDay : Nat
  /-- 登记簿异议登记状态。 -/
  objection : ObjectionReg
  /-- 登记簿预告登记状态。 -/
  preNotice : PreNoticeReg
  /-- 预告登记权利人是否同意本次处分。 -/
  preNoticeHolderConsented : Bool
  /-- 登记簿是否已记载司法/行政查封或限制权利事项（解释第 15 条第 3 项）。 -/
  hasJudicialSeizure : Bool
  /-- 转让合同是否有效（未无效且未被撤销，解释第 20 条）。 -/
  contractValid : Bool
  /-- 是否以合理价格转让（第 311 条第 1 款第 2 项）。 -/
  reasonablePrice : Bool
  /-- 是否已完成不动产转移登记（第 311 条第 1 款第 3 项）。 -/
  registrationCompleted : Bool
  /-- 受让人是否不具备其他实际知情或重大过失情形（解释第 14、15 条第 4–5 项）。 -/
  noOtherBadFaithOrGrossNegligence : Bool
  deriving Repr, DecidableEq

/-- 《物权编解释（一）》第十四、十五条：不动产受让人是否构成善意。 -/
def isImmovableTransfereeGoodFaith (c : ImmovableTransferCase) : Bool :=
  c.noOtherBadFaithOrGrossNegligence &&
  !(isObjectionValid c.objection c.transferRegDay) &&
  !(isPreNoticeValid c.preNotice c.transferRegDay && !c.preNoticeHolderConsented) &&
  !c.hasJudicialSeizure

/-- 《民法典》第三百一十一条、第二百二十一条与《物权编解释（一）》第四、十五、二十条：
受让人最终能否善意取得不动产所有权。 -/
def immovableBonaFideAcquires (c : ImmovableTransferCase) : Bool :=
  c.contractValid &&
  c.reasonablePrice &&
  c.registrationCompleted &&
  preNoticeAllowsPropertyEffect c.preNotice c.transferRegDay c.preNoticeHolderConsented &&
  isImmovableTransfereeGoodFaith c

/-! ### 核心核验定理 -/

/-- 定理 1（第 220 条第 2 款 15 日异议登记失效断崖）：第 100 日办理异议登记且未起诉时，
第 115 日仍有效并阻断善意取得；第 116 日起自动失效，阻断解除；若于第 115 日起诉则第 200 日仍有效。 -/
theorem art220_objection_15day_cliff_concrete :
    let objNoSuit : ObjectionReg := ⟨some 100, none⟩
    let objSued : ObjectionReg := ⟨some 100, some 115⟩
    isObjectionValid objNoSuit 115 = true ∧
    isObjectionValid objNoSuit 116 = false ∧
    isObjectionValid objSued 200 = true ∧
    isObjectionValid ⟨none, some 100⟩ 100 = false := by
  decide

/-- 定理 2（第 221 条第 2 款 90 日预告登记失效断崖与债权消灭立即失效）：
第 50 日办理预告登记、第 100 日具备本登记条件且未申请时，第 190 日仍有效并阻断未经同意处分，
第 191 日起自动失效；债权消灭时即使在第 100 日亦立即失效。 -/
theorem art221_prenotice_90day_cliff_concrete :
    let pn : PreNoticeReg := ⟨some 50, false, some 100, none⟩
    let pnApplied : PreNoticeReg := ⟨some 50, false, some 100, some 190⟩
    let pnExting : PreNoticeReg := ⟨some 50, true, some 100, none⟩
    isPreNoticeValid pn 190 = true ∧
    preNoticeAllowsPropertyEffect pn 190 false = false ∧
    isPreNoticeValid pn 191 = false ∧
    preNoticeAllowsPropertyEffect pn 191 false = true ∧
    isPreNoticeValid pnApplied 300 = true ∧
    isPreNoticeValid pnExting 100 = false := by
  decide

/-- 定理 3（有效异议登记绝对阻断不动产善意取得）：只要转移登记当日登记簿存在有效异议登记，
无论价款与合同如何，受让人恒不能善意取得不动产所有权（解释第 15 条第 1 项）。 -/
theorem interp1_art15_valid_objection_blocks_bona_fide
    (c : ImmovableTransferCase)
    (hObj : isObjectionValid c.objection c.transferRegDay = true) :
    immovableBonaFideAcquires c = false := by
  simp [immovableBonaFideAcquires, isImmovableTransfereeGoodFaith, hObj]

/-- 定理 4（有效预告登记未经同意绝对阻断物权效力与善意取得）：预告登记有效期内未经权利人同意，
处分恒不发生物权效力且受让人恒不能善意取得（第 221 条第 1 款、解释第 4 条、第 15 条第 2 项）。 -/
theorem art221_valid_prenotice_unconsented_blocks_both
    (c : ImmovableTransferCase)
    (hPn : isPreNoticeValid c.preNotice c.transferRegDay = true)
    (hNoConsent : c.preNoticeHolderConsented = false) :
    preNoticeAllowsPropertyEffect c.preNotice c.transferRegDay c.preNoticeHolderConsented = false ∧
    immovableBonaFideAcquires c = false := by
  simp [preNoticeAllowsPropertyEffect, immovableBonaFideAcquires,
        isImmovableTransfereeGoodFaith, hPn, hNoConsent]

/-- 定理 5（查封限制绝对阻断善意取得）：登记簿已记载查封限制时，受让人恒不能善意取得（解释第 15 条第 3 项）。 -/
theorem interp1_art15_seizure_blocks_bona_fide
    (c : ImmovableTransferCase)
    (hSeiz : c.hasJudicialSeizure = true) :
    immovableBonaFideAcquires c = false := by
  simp [immovableBonaFideAcquires, isImmovableTransfereeGoodFaith, hSeiz]

/-- 定理 6（合同无效/被撤销阻断善意取得）：转让合同无效或被撤销时，即便无异议/预告登记，
受让人仍恒不能善意取得（解释第 20 条）。 -/
theorem interp1_art20_invalid_contract_blocks_bona_fide
    (c : ImmovableTransferCase)
    (hInv : c.contractValid = false) :
    immovableBonaFideAcquires c = false := by
  simp [immovableBonaFideAcquires, hInv]

/-- 定理 7（债权消灭立即终止预告登记）：一旦债权消灭（解释第 5 条），任意查询日预告登记恒无效。 -/
theorem interp1_art5_extinguished_claim_invalidates_prenotice
    (p : PreNoticeReg) (q : Nat)
    (hExt : p.claimExtinguished = true) :
    isPreNoticeValid p q = false := by
  unfold isPreNoticeValid
  cases p.registeredDay with
  | none => rfl
  | some d => simp [hExt]

/-- 定理 8（`Option.none` 未登记与未具备本登记条件分支）：
无异议登记（`none`）恒无效；预告登记已办理且债权未消灭、尚未具备本登记条件（`canRegisterDay = none`）时，
在登记日及之后恒有效。 -/
theorem option_none_registry_branches
    (d q : Nat) (hge : d ≤ q) (suit app : Option Nat) :
    isObjectionValid ⟨none, suit⟩ q = false ∧
    isPreNoticeValid ⟨none, false, none, app⟩ q = false ∧
    isPreNoticeValid ⟨some d, false, none, app⟩ q = true := by
  refine ⟨rfl, rfl, ?_⟩
  have hlt : ¬ (q < d) := Nat.not_lt.mpr hge
  simp [isPreNoticeValid, hlt]

/-- 定理 9（第 220 条未起诉超 15 日全称失效）：未起诉（`lawsuitFiledDay = none`）且查询日超过登记日 15 日时，
异议登记恒失效。 -/
theorem art220_no_lawsuit_after_15_days_expires
    (d q : Nat) (hOver : q > d + 15) :
    isObjectionValid ⟨some d, none⟩ q = false := by
  have h1 : ¬ (q < d) := by omega
  have h2 : ¬ (q ≤ d + 15) := by omega
  simp [isObjectionValid, h1, h2]

/-- 定理 10（善意取得阻断与解除完整联验算例）：
同一不动产转让在异议登记第 15 日被阻断，第 16 日无起诉失效后满足全部要件即构成善意取得；
而在预告登记第 90 日未经同意被阻断，第 91 日失效后解除阻断。 -/
theorem bona_fide_block_and_release_concrete :
    let cleanCase (day : Nat) (obj : ObjectionReg) (pn : PreNoticeReg) : ImmovableTransferCase :=
      { transferRegDay := day, objection := obj, preNotice := pn,
        preNoticeHolderConsented := false, hasJudicialSeizure := false,
        contractValid := true, reasonablePrice := true, registrationCompleted := true,
        noOtherBadFaithOrGrossNegligence := true }
    let obj : ObjectionReg := ⟨some 100, none⟩
    let pn : PreNoticeReg := ⟨some 50, false, some 100, none⟩
    immovableBonaFideAcquires (cleanCase 115 obj ⟨none, false, none, none⟩) = false ∧
    immovableBonaFideAcquires (cleanCase 116 obj ⟨none, false, none, none⟩) = true ∧
    immovableBonaFideAcquires (cleanCase 190 ⟨none, none⟩ pn) = false ∧
    immovableBonaFideAcquires (cleanCase 191 ⟨none, none⟩ pn) = true := by
  decide

end CnLaw.Semantics.RegistryProtectionBonaFide
