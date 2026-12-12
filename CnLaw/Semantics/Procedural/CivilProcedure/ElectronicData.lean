import Init

/-!
《最高人民法院关于民事诉讼证据的若干规定》2019 年修正，2020-05-01 起施行。
https://www.court.gov.cn/zixun/xiangqing/212721.html
仅处理当事人提交电子数据的原件形式与真实性确认规则，不判断待证事实。
-/
namespace CnLaw.Semantics.ElectronicData

/-- 第十五条第二款。其他输出介质须能显示、识别。 -/
inductive Form where
  | original
  | copy (byCreator identical : Bool)
  | printout (direct : Bool)
  | otherOutput (direct displayable recognizable : Bool)

def meetsOriginal : Form → Bool
  | .original => true
  | .copy creator identical => creator && identical
  | .printout direct => direct
  | .otherOutput direct displayable recognizable => direct && displayable && recognizable

theorem original_iff (f : Form) :
    meetsOriginal f = true ↔ f = .original ∨ f = .copy true true ∨
      f = .printout true ∨ f = .otherOutput true true true := by
  cases f <;> simp [meetsOriginal, and_assoc]

/-- 第九十三条第一款各项均留给法院综合判断，不按通过项数打分。 -/
inductive Factor where
  | systemIntegrityAndReliability
  | operationAndImpactOfAbnormalities
  | errorMonitoringAndChecks
  | preservationTransmissionExtractionIntegrityAndMethods
  | formedAndStoredInNormalDealings
  | appropriateHandlers
  | otherIntegrityOrReliabilityFactors
  deriving DecidableEq, Repr

open Factor in
def checklist : List Factor :=
  [systemIntegrityAndReliability, operationAndImpactOfAbnormalities, errorMonitoringAndChecks,
   preservationTransmissionExtractionIntegrityAndMethods, formedAndStoredInNormalDealings,
   appropriateHandlers, otherIntegrityOrReliabilityFactors]

theorem covers_all_factors (f : Factor) : f ∈ checklist := by
  cases f <;> decide

/-- 第九十三条第二款列举的方法，非穷尽。法院认为必要时可以采用。 -/
inductive Method where
  | appraisal
  | inspection
  deriving DecidableEq

def listedMethods (courtFindsNecessary : Bool) : List Method :=
  if courtFindsNecessary then [.appraisal, .inspection] else []

theorem listed_methods_iff (necessary : Bool) (m : Method) :
    m ∈ listedMethods necessary ↔ necessary = true := by
  cases necessary <;> cases m <;> decide

/-- 第九十四条第一款。同一当事人、同一平台和同一份数据的事实由调用方核实。 -/
structure Grounds where
  adverseToParty : Bool := false
  submittedByParty : Bool := false
  keptByParty : Bool := false
  neutralThirdParty : Bool := false
  recordsData : Bool := false
  preservesData : Bool := false
  providesData : Bool := false
  confirmsData : Bool := false
  formedInOrdinaryBusiness : Bool := false
  keptAsArchives : Bool := false
  savedTransmittedExtractedAsAgreed : Bool := false

def ordinary (g : Grounds) : Bool :=
  (g.adverseToParty && (g.submittedByParty || g.keptByParty)) ||
  (g.neutralThirdParty && g.recordsData && g.preservesData && (g.providesData || g.confirmsData)) ||
  g.formedInOrdinaryBusiness || g.keptAsArchives || g.savedTransmittedExtractedAsAgreed

theorem ordinary_iff (g : Grounds) :
    ordinary g = true ↔
      (g.adverseToParty ∧ (g.submittedByParty ∨ g.keptByParty)) ∨
      (g.neutralThirdParty ∧ g.recordsData ∧ g.preservesData ∧ (g.providesData ∨ g.confirmsData)) ∨
      g.formedInOrdinaryBusiness ∨ g.keptAsArchives ∨ g.savedTransmittedExtractedAsAgreed := by
  simp [ordinary, and_assoc, or_assoc]

/-- 同一真实性争点的外部评价。模型假定足以推翻时也足以反驳。 -/
inductive Counter where
  | absentOrInsufficient
  | rebutsOnly
  | overturns
  deriving DecidableEq, Repr

/-- 仅表示第九十四条的效力。review 保留第九十三条审查，并不否定真实性。 -/
inductive Effect where
  | review
  | mayConfirm
  | mustConfirm
  deriving DecidableEq, Repr

def effect (g : Grounds) (contentNotarized : Bool) (c : Counter) : Effect :=
  if contentNotarized && c != .overturns then .mustConfirm
  else if ordinary g && c == .absentOrInsufficient then .mayConfirm
  else .review

theorem must_iff (g : Grounds) (n : Bool) (c : Counter) :
    effect g n c = .mustConfirm ↔ n ∧ c ≠ .overturns := by
  cases n <;> cases c <;> simp [effect] <;> split <;> simp

theorem may_iff (g : Grounds) (n : Bool) (c : Counter) :
    effect g n c = .mayConfirm ↔ n = false ∧ ordinary g ∧ c = .absentOrInsufficient := by
  cases n <;> cases c <;> simp [effect]

theorem review_iff (g : Grounds) (n : Bool) (c : Counter) :
    effect g n c = .review ↔ c = .overturns ∨
      (n = false ∧ (ordinary g = false ∨ c = .rebutsOnly)) := by
  cases n <;> cases c <;> simp [effect]

theorem rebuttal_separates_routes (g : Grounds) (h : ordinary g = true) :
    effect g false .absentOrInsufficient = .mayConfirm ∧
    effect g false .rebutsOnly = .review ∧ effect g true .rebutsOnly = .mustConfirm ∧
    effect g true .overturns = .review := by
  simp [may_iff, review_iff, must_iff, h]

/-- 两列独立输出。第二列不解除第一列的提交义务。 -/
def assess (f : Form) (g : Grounds) (n : Bool) (c : Counter) : Bool × Effect :=
  (meetsOriginal f, effect g n c)

theorem form_alone (f : Form) (h : meetsOriginal f = true) (c : Counter) :
    assess f {} false c = (true, .review) := by
  simp [assess, h, review_iff, ordinary]

theorem confirmation_ladder (f : Form) (g : Grounds) (h : ordinary g = true) :
    assess f g false .absentOrInsufficient = (meetsOriginal f, .mayConfirm) ∧
    assess f g true .absentOrInsufficient = (meetsOriginal f, .mustConfirm) := by
  simp [assess, may_iff, must_iff, h]

def platform : Grounds :=
  { neutralThirdParty := true, recordsData := true, preservesData := true, confirmsData := true }

theorem printout_ladder :
    assess (.printout true) {} false .absentOrInsufficient = (true, .review) ∧
    assess (.printout true) platform false .absentOrInsufficient = (true, .mayConfirm) ∧
    assess (.printout true) platform true .absentOrInsufficient = (true, .mustConfirm) :=
  ⟨rfl, rfl, rfl⟩

def demoOutput : IO Unit := do
  IO.println "民事证据规定第 15、93、94 条（无相反证据）"
  for (label, g, n) in [("直接打印件", {}, false), ("加符合条件的平台确认", platform, false),
      ("再加内容公证", platform, true)] do
    let (ok, result) := assess (.printout true) g n .absentOrInsufficient
    let conclusion := match result with
      | .review => "综合判断"
      | .mayConfirm => "可以确认"
      | .mustConfirm => "应当确认"
    IO.println s!"  {label}，符合原件要求={ok}，真实性={conclusion}"

end CnLaw.Semantics.ElectronicData
