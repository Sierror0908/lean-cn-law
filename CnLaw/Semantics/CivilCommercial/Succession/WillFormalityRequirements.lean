import Init.Omega

/-!
# 《民法典》遗嘱形式要件与见证人资格排除核验（第 1134–1140 条）

本模块基于仓库已收录的 `corpus/civil_code_succession.md`（第 1134–1140 条），对六类法定遗嘱
（自书遗嘱第 1134 条、代书遗嘱第 1135 条、打印遗嘱第 1136 条逐页签名与注明日期、录音录像遗嘱第 1137 条、
口头遗嘱第 1138 条危急消除且能以书面/录音录像立遗嘱失效、公证遗嘱第 1139 条）的形式要件，以及
第 1140 条三类见证人资格排除规则进行了 Lean 4 正面核验。

## 未建模范围声明
- 遗嘱人立遗嘱时是否具有完全民事行为能力、是否存在欺诈胁迫（第 1143 条）、是否保留必留份（第 1141 条）、
  数份遗嘱内容抵触以最后遗嘱为准（第 1142 条）以及笔迹/录音录像真伪鉴定均属外部实体与证据审查范围。
- 本模型不校验具体公历日期是否合法（如 2 月 30 日），仅通过 `Option Nat` 严格校验年、月、日三项均已注明。
-/

namespace CnLaw.Semantics.WillFormalityRequirements

/-- 《民法典》第 1140 条遗嘱见证人候选人的三类排除情形。 -/
structure WitnessCandidate where
  lacksWitnessCapacity : Bool
  isHeirOrLegatee : Bool
  hasInterestWithHeirOrLegatee : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 1140 条见证人资格判定。

> “第一千一百四十条 下列人员不能作为遗嘱见证人：
> （一）无民事行为能力人、限制民事行为能力人以及其他不具有见证能力的人；
> （二）继承人、受遗赠人；
> （三）与继承人、受遗赠人有利害关系的人。”
-/
def isQualifiedWitness (w : WitnessCandidate) : Bool :=
  !w.lacksWitnessCapacity && !w.isHeirOrLegatee && !w.hasInterestWithHeirOrLegatee

/-- 统计在场见证人列表中符合第 1140 条资格的人数。 -/
def countQualifiedWitnesses (ws : List WitnessCandidate) : Nat :=
  (ws.filter isQualifiedWitness).length

/-- 遗嘱注明年、月、日记录（全 `Option Nat`，任一项缺失即视为未完整注明年月日）。 -/
structure WillDate where
  year : Option Nat
  month : Option Nat
  day : Option Nat
  deriving Repr, DecidableEq

/-- 校验年、月、日三项均已注明。 -/
def hasCompleteYMD (d : WillDate) : Bool :=
  d.year.isSome && d.month.isSome && d.day.isSome

/-- 打印遗嘱单页签名与日期记录（第 1136 条）。 -/
structure PrintedPageRecord where
  testatorSigned : Bool
  qualifiedWitnessesSignedCount : Nat
  date : WillDate
  deriving Repr, DecidableEq

/-- 《民法典》第 1136 条打印遗嘱单页要件校验（遗嘱人和两名以上合格见证人签名并注明年、月、日）。

> “第一千一百三十六条 打印遗嘱应当有两个以上见证人在场见证。遗嘱人和见证人应当在遗嘱每一页签名，注明年、月、日。”
-/
def isValidPrintedPage (p : PrintedPageRecord) : Bool :=
  p.testatorSigned && decide (2 ≤ p.qualifiedWitnessesSignedCount) && hasCompleteYMD p.date

/-- 《民法典》第 1134–1139 条六类法定遗嘱形式数据模型。 -/
inductive WillForm where
  /-- 第 1134 条：自书遗嘱 -/
  | holographic (handwrittenByTestator testatorSigned : Bool) (date : WillDate)
  /-- 第 1135 条：代书遗嘱 -/
  | scribed (witnesses : List WitnessCandidate)
      (scribedByOneWitness testatorSigned scriberSigned otherWitnessSigned : Bool)
      (date : WillDate)
  /-- 第 1136 条：打印遗嘱（逐页签名与日期） -/
  | printed (witnesses : List WitnessCandidate) (pages : List PrintedPageRecord)
  /-- 第 1137 条：录音录像遗嘱 -/
  | audioVideo (witnesses : List WitnessCandidate)
      (testatorNameOrLikenessRecorded witnessesNameOrLikenessRecorded : Bool)
      (date : WillDate)
  /-- 第 1138 条：口头遗嘱 -/
  | oral (inEmergency : Bool) (witnesses : List WitnessCandidate)
      (emergencyEnded : Bool) (canMakeWrittenOrAudioVideo : Bool)
  /-- 第 1139 条：公证遗嘱 -/
  | notarized (handledByNotaryOffice : Bool)
  deriving Repr, DecidableEq

/-- 《民法典》第 1134–1139 条六类遗嘱形式要件统一判定。

> “第一千一百三十四条 自书遗嘱由遗嘱人亲笔书写，签名，注明年、月、日。
> 第一千一百三十五条 代书遗嘱应当有两个以上见证人在场见证，由其中一人代书，并由遗嘱人、代书人和其他见证人签名，注明年、月、日。
> 第一千一百三十六条 打印遗嘱应当有两个以上见证人在场见证。遗嘱人和见证人应当在遗嘱每一页签名，注明年、月、日。
> 第一千一百三十七条 以录音录像形式立的遗嘱，应当有两个以上见证人在场见证。遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日。
> 第一千一百三十八条 遗嘱人在危急情况下，可以立口头遗嘱。口头遗嘱应当有两个以上见证人在场见证。危急情况消除后，遗嘱人能够以书面或者录音录像形式立遗嘱的，所立的口头遗嘱无效。
> 第一千一百三十九条 公证遗嘱由遗嘱人经公证机构办理。”

未建模范围：遗嘱实质效力、多份遗嘱冲突顺位、笔迹或音视频真伪鉴定及公证程序内部瑕疵由外部审查。
-/
def isFormallyValidWill (w : WillForm) : Bool :=
  match w with
  | .holographic hw sig date =>
      hw && sig && hasCompleteYMD date
  | .scribed ws scribedByOne tSig sSig oSig date =>
      decide (2 ≤ countQualifiedWitnesses ws) &&
      scribedByOne && tSig && sSig && oSig && hasCompleteYMD date
  | .printed ws pages =>
      decide (2 ≤ countQualifiedWitnesses ws) &&
      !pages.isEmpty &&
      pages.all isValidPrintedPage
  | .audioVideo ws tRec wRec date =>
      decide (2 ≤ countQualifiedWitnesses ws) &&
      tRec && wRec && hasCompleteYMD date
  | .oral inEmergency ws emergencyEnded canRewrite =>
      inEmergency &&
      decide (2 ≤ countQualifiedWitnesses ws) &&
      !(emergencyEnded && canRewrite)
  | .notarized byNotary =>
      byNotary

/-! ### 公开核验定理（10 条） -/

/-- 第 1140 条全称定理：具备三类法定排除情形之一的，恒不能作为合格遗嘱见证人。 -/
theorem art1140_disqualified_witness_never_counts (w : WitnessCandidate)
    (h : w.lacksWitnessCapacity = true ∨ w.isHeirOrLegatee = true ∨ w.hasInterestWithHeirOrLegatee = true) :
    isQualifiedWitness w = false := by
  rcases h with h1 | h2 | h3 <;> simp [isQualifiedWitness, *]

/-- 第 1134 条全称定理：自书遗嘱缺少亲笔书写、签名或年/月/日任一项（`none`）时恒不满足形式要件。 -/
theorem art1134_holographic_requires_all_three_and_ymd (hw sig : Bool) (y m d : Option Nat) :
    (hw = false → isFormallyValidWill (.holographic hw sig ⟨y, m, d⟩) = false) ∧
    (sig = false → isFormallyValidWill (.holographic hw sig ⟨y, m, d⟩) = false) ∧
    (y = none → isFormallyValidWill (.holographic hw sig ⟨y, m, d⟩) = false) ∧
    (m = none → isFormallyValidWill (.holographic hw sig ⟨y, m, d⟩) = false) ∧
    (d = none → isFormallyValidWill (.holographic hw sig ⟨y, m, d⟩) = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [isFormallyValidWill, hasCompleteYMD, h]

/-- 第 1135 条全称定理：代书遗嘱在场合格见证人不足 2 人时，即使签名日期齐全仍不满足形式要件。 -/
theorem art1135_scribed_requires_two_qualified_witnesses (ws : List WitnessCandidate)
    (sb ts ss os : Bool) (date : WillDate) (h : countQualifiedWitnesses ws < 2) :
    isFormallyValidWill (.scribed ws sb ts ss os date) = false := by
  have hnot : ¬ (2 ≤ countQualifiedWitnesses ws) := by omega
  simp [isFormallyValidWill, hnot]

/-- 第 1136 条具体边界锚：3 页打印遗嘱第 2 页缺遗嘱人签名整体无效；全部 3 页签字注日期则有效。 -/
theorem art1136_printed_missing_page2_signature_invalid_concrete :
    let wOk : WitnessCandidate := ⟨false, false, false⟩
    let dt : WillDate := ⟨some 2026, some 12, some 11⟩
    let pOk : PrintedPageRecord := ⟨true, 2, dt⟩
    let pMissTestator : PrintedPageRecord := ⟨false, 2, dt⟩
    let pOnlyOneWitness : PrintedPageRecord := ⟨true, 1, dt⟩
    isFormallyValidWill (.printed [wOk, wOk] [pOk, pMissTestator, pOk]) = false ∧
    isFormallyValidWill (.printed [wOk, wOk] [pOk, pOnlyOneWitness, pOk]) = false ∧
    isFormallyValidWill (.printed [wOk, wOk] [pOk, pOk, pOk]) = true := by
  decide

/-- 第 1136 条全称定理：打印遗嘱只要存在任意一页不满足单页签名与日期要件，整份遗嘱即不满足第 1136 条。 -/
theorem art1136_printed_any_invalid_page_invalidates_will (ws : List WitnessCandidate)
    (pages : List PrintedPageRecord) (p : PrintedPageRecord)
    (hmem : p ∈ pages) (hbad : isValidPrintedPage p = false) :
    isFormallyValidWill (.printed ws pages) = false := by
  have hall : pages.all isValidPrintedPage = false := by
    rw [List.all_eq_false]
    exact ⟨p, hmem, by simp [hbad]⟩
  simp [isFormallyValidWill, hall]

/-- 第 1136 条全称定理：空白页列表（`pages = []`）恒不构成有效打印遗嘱。 -/
theorem art1136_printed_empty_pages_invalid (ws : List WitnessCandidate) :
    isFormallyValidWill (.printed ws []) = false := by
  simp [isFormallyValidWill]

/-- 第 1137 条全称定理：录音录像遗嘱缺失遗嘱人或见证人姓名/肖像记录，或合格见证人不足 2 人，均无效。 -/
theorem art1137_audiovideo_requires_identity_date_and_witnesses (ws : List WitnessCandidate)
    (tRec wRec : Bool) (date : WillDate) :
    (tRec = false → isFormallyValidWill (.audioVideo ws tRec wRec date) = false) ∧
    (wRec = false → isFormallyValidWill (.audioVideo ws tRec wRec date) = false) ∧
    (countQualifiedWitnesses ws < 2 → isFormallyValidWill (.audioVideo ws tRec wRec date) = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [isFormallyValidWill, h]
  · intro h; simp [isFormallyValidWill, h]
  · intro h
    have hnot : ¬ (2 ≤ countQualifiedWitnesses ws) := by omega
    simp [isFormallyValidWill, hnot]

/-- 第 1138 条全称定理：危急情况消除且遗嘱人能够以书面或录音录像形式立遗嘱的，所立口头遗嘱恒无效。 -/
theorem art1138_oral_invalid_when_emergency_ended_and_capable (inEmergency : Bool)
    (ws : List WitnessCandidate) :
    isFormallyValidWill (.oral inEmergency ws true true) = false := by
  simp [isFormallyValidWill]

/-- 第 1138 条具体边界锚：危急存续或消除后仍无能力改立书面/录音录像的口头遗嘱有效；非危急或消除且有能力改立则无效。 -/
theorem art1138_oral_survives_if_emergency_ongoing_or_incapable_concrete :
    let wOk : WitnessCandidate := ⟨false, false, false⟩
    isFormallyValidWill (.oral true [wOk, wOk] false false) = true ∧
    isFormallyValidWill (.oral true [wOk, wOk] true false) = true ∧
    isFormallyValidWill (.oral true [wOk, wOk] true true) = false ∧
    isFormallyValidWill (.oral false [wOk, wOk] false false) = false := by
  decide

/-- 第 1139–1140 条具体边界锚：公证遗嘱经公证机构办理有效；1 名合格见证人 + 1 名继承人见证人不足 2 名合格见证人而无效。 -/
theorem art1139_1140_notarized_and_witness_exclusion_concrete :
    let wOk : WitnessCandidate := ⟨false, false, false⟩
    let wHeir : WitnessCandidate := ⟨false, true, false⟩
    let dt : WillDate := ⟨some 2026, some 12, some 11⟩
    isFormallyValidWill (.notarized true) = true ∧
    isFormallyValidWill (.notarized false) = false ∧
    countQualifiedWitnesses [wOk, wHeir] = 1 ∧
    isFormallyValidWill (.scribed [wOk, wHeir] true true true true dt) = false ∧
    isFormallyValidWill (.audioVideo [wOk, wHeir] true true dt) = false ∧
    isFormallyValidWill (.oral true [wOk, wHeir] false false) = false := by
  decide

end CnLaw.Semantics.WillFormalityRequirements
