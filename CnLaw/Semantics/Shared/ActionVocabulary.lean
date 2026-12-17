import CnLaw.Kernel.LegalModel.Attributes

/-!
# 跨专题动作概念

只共享抽象行为概念及有限词组组合工具，不定义全仓中文同义词字典，
也不赋予具体主体任何权限。调用方必须以自己的法源、解释和模型决定
动作对应的对象、条件及法律效果。新增通用概念不会扩大既有条文的名单。
-/
namespace CnLaw.Semantics.Shared.ActionVocabulary

/-- 抽象动作概念。复合表达可记录有序的词义成分；不从成分名单推断合取、
析取、执行顺序或实际授权。具体法律解释由调用方绑定。 -/
@[legal_auxiliary "跨法抽象行为概念，不代表任何具体法定职权"]
inductive Action where
  | examine | approve | change | revoke | decide | prescribe
  | invest | leaseOut | contractOut | distribute
  | elect | appoint | remove | nominate | submit | file | enact | amend | supplement
  | publish | sign | issue | interpret | supervise | implement | lead | manage | assign
  | divide | prepare | execute | protect | guarantee | represent | conduct
  | receive | dispatch | recall | announce | mobilize | pardon | succeed | actTemporarily
  | preside | convene | assist | beResponsible | report | research | deliberate | draft
  | encroach | misappropriate | withhold
  | comply | preserveSecret | contact | hear | convey | serve | speak | vote
  | establish | organize | train | assess | reward | discipline | abrogate | award
  | forge | fraudulentlyClaim | sell
  | conclude | takeMeasure | pass | request | mediate
  | exerciseAuthority | exerciseDelegatedAuthority | takeOffice
  | cooperate | constrain | divideResponsibility | exerciseLegislativePower | electReplacement | receiveDefense | translate | useLanguageInProceedings
  | postpone | extend
  | suspendPayment | withholdPayment | appropriate | divert
  deriving DecidableEq, Repr

/-- 只在调用者明示的有限前缀中选择唯一最长词组。复合表达的原子词项
仍由专题映射提供；不存在已核对词组或候选不唯一时保留未知。 -/
@[legal_auxiliary "有限表驱动的词组切分，不从自然语言判定法律含义"]
def leadingWords (forms : List (String × List String)) (text : String) :
    Option (List String × String) := do
  let found := forms.filterMap fun (phrase, words) =>
    (text.dropPrefix? phrase).map fun rest => (phrase.length, words, rest.toString)
  let longest := found.foldl (fun n item => max n item.1) 0
  let [(_, words, rest)] := found.filter (fun item => item.1 == longest) | none
  return (words, rest)

end CnLaw.Semantics.Shared.ActionVocabulary
