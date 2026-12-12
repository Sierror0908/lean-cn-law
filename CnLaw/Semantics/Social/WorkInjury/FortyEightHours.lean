import Init

/-!
# 《工伤保险条例》突发疾病48小时视同工伤悬崖与上下班途中工伤认定要件核验

本模块对《工伤保险条例》（中华人民共和国国务院令第586号，2010年修订，现行有效；条文文本经聚法数据库现行有效版本核对，未收录于仓库 `corpus/`）中三组相互衔接的规范作正面核验。其一，第十五条第一款第（一）项将职工在工作时间和工作岗位突发疾病死亡、或者在48小时之内经抢救无效死亡的情形视同工伤，本模块以自发病（送医）时点起算的分钟数承载死亡时点，核验48小时窗口的双向边界：第2879分钟（47:59）与第2880分钟（48小时整）死亡均视同工伤，第2881分钟（48:01）死亡不再视同。其二，第十四条第一款第（六）项将职工在上下班途中受到非本人主要责任的交通事故或者城市轨道交通、客运轮渡、火车事故伤害的情形认定为工伤，本模块核验其上下班途中（合理时间与合理路线）、交通事故、非本人主要责任三要素缺一不可的合取结构。其三，第十六条第一款第（一）项规定职工虽符合第十四条、第十五条要件但有故意犯罪情形的，不得认定为工伤或者视同工伤，本模块核验该排除对认定与视同双轨的优先效力。最高人民法院《关于审理工伤保险行政案件若干问题的规定》（法释〔2014〕9号，已收录于 `corpus/work_injury_admin_interp.md`）第一条为其中本人主要责任与故意犯罪等事实认定设定证据标准，第六条列举上下班途中的四种情形，本模块一并逐字收录并建模。

与既有 `CnLaw/Semantics/Social/WorkInjury/ThirdPartyRecognitionAndBenefits.lean` 的分工边界：既有模块建模法释〔2014〕9号第八条，处理职工因第三人原因受到伤害时工伤认定申请受理、不予认定决定与工伤保险待遇支付的衔接审查；本模块建模条例第十五条第一款第（一）项、第十四条第一款第（六）项、第十六条第一款与法释〔2014〕9号第一条、第六条，两者条文不重叠、功能互补。其余社会保险模块（Pension、Unemployment、Annuity 等）不涉及上述条文。

## 期间口径声明
- 48小时窗口以分钟计：设发病（送医）时点为第 0 分钟，第十五条第一款第（一）项的48小时之内按闭区间建模，死亡时点 m 满足 m ≤ 2880（48 × 60）即属之内，含第 2880 分钟端点。该窗口为时长算术而非自然历日期间，不涉及《民法典》第 201 条次日起算与整日近似问题，与 `CivilTimeLimits.lean`、`DivorceCoolingOff.lean` 的期间口径互不冲突。
- 死亡时点以 `Option Nat` 承载：`none` 表示职工尚未死亡、仍在抢救之中，此时不满足死亡或者在48小时之内经抢救无效死亡的死亡要件，不视同工伤，并以专设定理显式固定该分支。

## 建模边界与未建模范围声明
- 合理时间、合理路线、非本人主要责任、交通事故、故意犯罪等事实均以布尔参数承载为外部认定结果，本模块不建模其内部判断逻辑。其中非本人主要责任与故意犯罪的认定依法释〔2014〕9号第一条应以有权机构出具的法律文书为依据（详见相应结构文档）。
- 法释〔2014〕9号第六条第（一）至（四）项四种上下班途中情形以枚举承载，四情形共用合理时间与合理路线两项外部事实要件。
- 工伤保险待遇给付数额、诊疗项目目录、第十五条第一款第（二）（三）项视同情形（抢险救灾等维护国家利益公共利益活动、伤残军人旧伤复发）以及第十六条第（二）（三）项排除情形（醉酒或者吸毒、自残或者自杀）均不在本模块建模。
-/

namespace CnLaw.Semantics.WorkInjuryFortyEightHours

/-- 第十五条第一款第（一）项48小时窗口上限：48 小时 × 60 分钟 = 2880 分钟。 -/
def fortyEightHoursMinutes : Nat := 2880

/-- 自发病（送医）时点起算的死亡时点是否落入48小时之内：闭区间建模，m ≤ 2880 即为之内（含第 2880 分钟端点），m ≥ 2881 不属于之内。 -/
def withinFortyEightHours (m : Nat) : Bool :=
  decide (m ≤ fortyEightHoursMinutes)

/-- 视同工伤与认定工伤双轨结论。同一伤亡事件经轨别分派后仅得出其一。 -/
inductive InjuryConclusion where
  | deemedWorkInjury      -- 视同工伤（第十五条第一款第（一）项）
  | recognizedWorkInjury  -- 认定工伤（第十四条第一款第（六）项）
  | notWorkInjury         -- 不予认定亦不予视同
  deriving Repr, DecidableEq

/-- 同一伤亡事件的轨别：突发疾病轨（第十五条第一款第（一）项）或通勤事故轨（第十四条第一款第（六）项），两轨互斥。 -/
inductive InjuryKind where
  | suddenIllness
  | commuteAccident
  deriving Repr, DecidableEq

/-- 《工伤保险条例》第十五条第一款第（一）项：职工有下列情形之一的，视同工伤：
“职工有下列情形之一的，视同工伤：（一）在工作时间和工作岗位，突发疾病死亡或者在48小时之内经抢救无效死亡的；”
（第十五条第一款，聚法现行有效版本；本模块仅建模第（一）项。）
死亡时点以自发病（送医）时点起算的分钟数承载，`none` 表示职工尚未死亡、仍在抢救之中。 -/
structure SuddenIllnessCase where
  atWorkTimeAndPost : Bool
  suddenIllness : Bool
  deathMinutesAfterOnset : Option Nat
  deriving Repr, DecidableEq

/-- 最高人民法院法释〔2014〕9号第六条：对社会保险行政部门认定下列四种情形为“上下班途中”的，人民法院应予支持：
“（一）在合理时间内往返于工作地与住所地、经常居住地、单位宿舍的合理路线的上下班途中；”
“（二）在合理时间内往返于工作地与配偶、父母、子女居住地的合理路线的上下班途中；”
“（三）从事属于日常工作生活所需要的活动，且在合理时间和合理路线的上下班途中；”
“（四）在合理时间内其他合理路线的上下班途中。”
（逐字引自 `corpus/work_injury_admin_interp.md` 第六条。）四种情形共用合理时间与合理路线两项外部事实要件。 -/
inductive CommutePattern where
  | homeDormitory
  | familyResidence
  | dailyLifeErrand
  | otherReasonableRoute
  deriving Repr, DecidableEq

/-- 《工伤保险条例》第十四条第一款第（六）项：
“职工有下列情形之一的，应当认定为工伤：（六）在上下班途中，受到非本人主要责任的交通事故或者城市轨道交通、客运轮渡、火车事故伤害的；”
（第十四条第一款第（六）项，聚法现行有效版本。）
非本人主要责任以有权机构出具的事故责任认定文书等法律文书为依据（法释〔2014〕9号第一条），作为外部认定结果以布尔承载。 -/
structure CommuteAccidentCase where
  pattern : CommutePattern
  withinReasonableTime : Bool
  onReasonableRoute : Bool
  trafficAccident : Bool
  notPrimarilyAtFault : Bool
  deriving Repr, DecidableEq

/-- 双轨事实输入。《工伤保险条例》第十六条第一款第（一）项排除事实一并承载：
“职工符合本条例第十四条、第十五条的规定，但是有下列情形之一的，不得认定为工伤或者视同工伤：（一）故意犯罪的；”
（第十六条第一款第（一）项，聚法现行有效版本。）
法释〔2014〕9号第一条为其设定证据标准：本人主要责任等情形的认定，
“应当以有权机构出具的事故责任认定书、结论性意见和人民法院生效裁判等法律文书为依据，但有相反证据足以推翻事故责任认定书和结论性意见的除外。”
就故意犯罪，“应当以刑事侦查机关、检察机关和审判机关的生效法律文书或者结论性意见为依据。”
（两处引文逐字引自 `corpus/work_injury_admin_interp.md` 第一条。） -/
structure WorkInjuryEvent where
  kind : InjuryKind
  sudden : SuddenIllnessCase
  commute : CommuteAccidentCase
  intentionalCrime : Bool
  deriving Repr, DecidableEq

/-- 第十五条第一款第（一）项视同工伤判定，按轨别分派：仅突发疾病轨适用，通勤事故轨恒不适用。
构成要件为在工作时间和工作岗位、突发疾病、死亡或者在48小时之内经抢救无效死亡三项同时成立；
尚未死亡（`none`）不满足死亡要件。 -/
def deemedSuddenIllness (kind : InjuryKind) (s : SuddenIllnessCase) : Bool :=
  match kind with
  | .suddenIllness =>
    s.atWorkTimeAndPost && s.suddenIllness &&
      (match s.deathMinutesAfterOnset with
       | none => false
       | some m => withinFortyEightHours m)
  | .commuteAccident => false

/-- 法释〔2014〕9号第六条四种情形下上下班途中的构成判定：第（一）至（四）项任一情形，
均以在合理时间内与合理路线两项外部事实同时成立为要件。 -/
def commuteOnWay (pattern : CommutePattern) (withinReasonableTime onReasonableRoute : Bool) : Bool :=
  match pattern with
  | .homeDormitory => withinReasonableTime && onReasonableRoute
  | .familyResidence => withinReasonableTime && onReasonableRoute
  | .dailyLifeErrand => withinReasonableTime && onReasonableRoute
  | .otherReasonableRoute => withinReasonableTime && onReasonableRoute

/-- 第十四条第一款第（六）项认定工伤判定，按轨别分派：仅通勤事故轨适用，突发疾病轨恒不适用。
构成要件为上下班途中、交通事故、非本人主要责任三项同时成立，缺一不可。 -/
def recognizedCommuteAccident (kind : InjuryKind) (c : CommuteAccidentCase) : Bool :=
  match kind with
  | .commuteAccident =>
    commuteOnWay c.pattern c.withinReasonableTime c.onReasonableRoute &&
      c.trafficAccident && c.notPrimarilyAtFault
  | .suddenIllness => false

/-- 双轨结论判定：第十六条第一款第（一）项故意犯罪排除优先适用，成立时不得认定为工伤或者视同工伤；
未排除时按轨别分派得出视同工伤、认定工伤或者不予认定亦不予视同的结论。 -/
def concludeWorkInjury (evt : WorkInjuryEvent) : InjuryConclusion :=
  if evt.intentionalCrime then .notWorkInjury
  else if deemedSuddenIllness evt.kind evt.sudden then .deemedWorkInjury
  else if recognizedCommuteAccident evt.kind evt.commute then .recognizedWorkInjury
  else .notWorkInjury

/-- 边界核验：第十五条第一款第（一）项48小时闭区间双向悬崖与构成要件分支。
发病后第 2879 分钟（47:59）与第 2880 分钟（48小时整）死亡均视同工伤；第 2881 分钟（48:01）死亡、
抢救中尚未死亡（`none`）、非在工作时间和工作岗位、非突发疾病情形均不视同；通勤事故轨恒不经本项视同。 -/
theorem forty_eight_hour_boundary_anchors :
    deemedSuddenIllness .suddenIllness ⟨true, true, some 2879⟩ = true ∧
    deemedSuddenIllness .suddenIllness ⟨true, true, some 2880⟩ = true ∧
    deemedSuddenIllness .suddenIllness ⟨true, true, some 2881⟩ = false ∧
    deemedSuddenIllness .suddenIllness ⟨true, true, none⟩ = false ∧
    deemedSuddenIllness .suddenIllness ⟨false, true, some 60⟩ = false ∧
    deemedSuddenIllness .suddenIllness ⟨true, false, some 60⟩ = false ∧
    deemedSuddenIllness .commuteAccident ⟨true, true, some 60⟩ = false := by
  decide

/-- 全称充要条件：死亡时点为发病后第 m 分钟时，第十五条第一款第（一）项视同工伤成立当且仅当
m ≤ 2880，即48小时之内为闭区间、含第 2880 分钟（48小时整）端点。 -/
theorem deemed_within_window_iff (m : Nat) :
    deemedSuddenIllness .suddenIllness ⟨true, true, some m⟩ = true ↔
      m ≤ fortyEightHoursMinutes := by
  simp [deemedSuddenIllness, withinFortyEightHours]

/-- 全称规格：职工尚未死亡、仍在抢救之中（死亡时点未定）的，不满足第十五条第一款第（一）项
死亡或者在48小时之内经抢救无效死亡的死亡要件，不视同工伤。 -/
theorem sudden_illness_undetermined_death_not_deemed (atPost illness : Bool) :
    deemedSuddenIllness .suddenIllness ⟨atPost, illness, none⟩ = false := by
  cases atPost <;> cases illness <;> rfl

/-- 边界核验：第十四条第一款第（六）项三要素缺一不可与法释〔2014〕9号第六条四情形分支。
法释第六条第（一）至（四）项四种情形在合理时间、合理路线、交通事故、非本人主要责任全部成立时均认定为工伤；
合理时间、合理路线、交通事故、非本人主要责任任一不成立均不认定；突发疾病轨恒不经本项认定。 -/
theorem commute_accident_all_branches_concrete :
    recognizedCommuteAccident .commuteAccident ⟨.homeDormitory, true, true, true, true⟩ = true ∧
    recognizedCommuteAccident .commuteAccident ⟨.familyResidence, true, true, true, true⟩ = true ∧
    recognizedCommuteAccident .commuteAccident ⟨.dailyLifeErrand, true, true, true, true⟩ = true ∧
    recognizedCommuteAccident .commuteAccident ⟨.otherReasonableRoute, true, true, true, true⟩ = true ∧
    recognizedCommuteAccident .commuteAccident ⟨.homeDormitory, false, true, true, true⟩ = false ∧
    recognizedCommuteAccident .commuteAccident ⟨.homeDormitory, true, false, true, true⟩ = false ∧
    recognizedCommuteAccident .commuteAccident ⟨.homeDormitory, true, true, false, true⟩ = false ∧
    recognizedCommuteAccident .commuteAccident ⟨.homeDormitory, true, true, true, false⟩ = false ∧
    recognizedCommuteAccident .suddenIllness ⟨.homeDormitory, true, true, true, true⟩ = false := by
  decide

/-- 全称规格：法释〔2014〕9号第六条第（一）至（四）项四种情形均可构成上下班途中，其充要条件
均为在合理时间内与合理路线两项外部事实同时成立，四情形之间不产生结论差异。 -/
theorem commute_pattern_all_four_admissible (p : CommutePattern) (rt rr : Bool) :
    commuteOnWay p rt rr = (rt && rr) := by
  cases p <;> rfl

/-- 全称充要条件：第十四条第一款第（六）项认定工伤成立，当且仅当事件属通勤事故轨，
且上下班途中（合理时间与合理路线成立）、发生交通事故、非本人主要责任三要素同时成立。 -/
theorem recognized_commute_iff_three_elements (kind : InjuryKind) (c : CommuteAccidentCase) :
    recognizedCommuteAccident kind c = true ↔
      kind = .commuteAccident ∧
      commuteOnWay c.pattern c.withinReasonableTime c.onReasonableRoute = true ∧
      c.trafficAccident = true ∧ c.notPrimarilyAtFault = true := by
  cases kind with
  | suddenIllness => simp [recognizedCommuteAccident, commuteOnWay]
  | commuteAccident => simp [recognizedCommuteAccident, commuteOnWay, and_assoc]

/-- 边界核验：第十六条第一款第（一）项故意犯罪排除优先于双轨要件，以及双轨结论路径。
突发疾病轨要件齐备的事件视同工伤；同一事件故意犯罪一经认定即不予认定亦不予视同；
通勤事故轨要件齐备的事件认定为工伤；轨内要件不足的不予认定亦不予视同。 -/
theorem conclusion_paths_and_exclusion_anchors :
    concludeWorkInjury ⟨.suddenIllness, ⟨true, true, some 2880⟩,
      ⟨.homeDormitory, true, true, true, true⟩, false⟩ = .deemedWorkInjury ∧
    concludeWorkInjury ⟨.suddenIllness, ⟨true, true, some 2880⟩,
      ⟨.homeDormitory, true, true, true, true⟩, true⟩ = .notWorkInjury ∧
    concludeWorkInjury ⟨.commuteAccident, ⟨true, true, some 2880⟩,
      ⟨.homeDormitory, true, true, true, true⟩, false⟩ = .recognizedWorkInjury ∧
    concludeWorkInjury ⟨.commuteAccident, ⟨false, false, none⟩,
      ⟨.homeDormitory, false, false, false, false⟩, false⟩ = .notWorkInjury := by
  decide

/-- 全称排除规则：第十六条第一款第（一）项故意犯罪一经有权机构文书认定，即使职工符合
第十四条、第十五条的实体要件，亦不得认定为工伤或者视同工伤，排除优先于双轨结论。 -/
theorem intentional_crime_excludes_both_tracks (evt : WorkInjuryEvent)
    (h : evt.intentionalCrime = true) :
    concludeWorkInjury evt = .notWorkInjury := by
  simp [concludeWorkInjury, h]

/-- 全称互斥规则：同一事件不可能同时经第十五条第一款第（一）项视同工伤又经
第十四条第一款第（六）项认定为工伤——突发疾病轨恒不经第十四条第（六）项认定，
通勤事故轨恒不经第十五条第（一）项视同。 -/
theorem track_predicates_disjoint (evt : WorkInjuryEvent) :
    ¬ (deemedSuddenIllness evt.kind evt.sudden = true ∧
       recognizedCommuteAccident evt.kind evt.commute = true) := by
  cases evt.kind <;> simp [deemedSuddenIllness, recognizedCommuteAccident, commuteOnWay]

/-- 全称互斥规则：双轨结论唯一，同一事件不可能既被视同工伤又被认定为工伤。 -/
theorem conclude_mutually_exclusive (evt : WorkInjuryEvent) :
    ¬ (concludeWorkInjury evt = .deemedWorkInjury ∧
       concludeWorkInjury evt = .recognizedWorkInjury) := by
  unfold concludeWorkInjury
  cases hc : evt.intentionalCrime <;>
    cases hd : deemedSuddenIllness evt.kind evt.sudden <;>
    cases hr : recognizedCommuteAccident evt.kind evt.commute <;>
    simp_all

end CnLaw.Semantics.WorkInjuryFortyEightHours
