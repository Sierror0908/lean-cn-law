import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence

/-!
# CnLaw.Generated.JudicialInterpAuthority — 727 件两高司法解释形式授权三值核验内核证书

镜像锚点：`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` · 基准日：`2026-12-12`
全量对账 727 目录（最高法 681 + 最高检 46，另排除 180 个历史非末端树；沿用 `#1769` 冻结覆盖表的镜像筛选待核集合 576 件，非官本全量现行有效证明）。
将 576 件镜像筛选待核记录逐件编码为 `MirrorEvidenceInput` 并通过 `toAuthorization` 映射至
`CnLaw.InterpretiveAuthority.authorize`，以内核证明全部缺少官本/备案证据的镜像条目均为
`.pendingVerification`（且 `effectOf = .none`、`bindingForConclusion = false`），同时证明
通用定理与 8 项验收/驳回算例。
请勿手工修改；重生成运行 `python scripts/ji_authority_audit.py --mirror <path> --write`。
-/

namespace CnLaw.Generated.JudicialInterpAuthority

open CnLaw.Interpretation
open CnLaw.InterpretiveAuthority
open CnLaw.Organization
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence

def asOfDay : Nat := 20261212
def mirrorDirectoriesTotal : Nat := 727
def spcDirectoriesCount : Nat := 681
def sppDirectoriesCount : Nat := 46
def liveActiveCount : Nat := 576
def repealedCount : Nat := 137
def amendedOrSupersededCount : Nat := 7
def undeterminedCount : Nat := 7

def liveCarrierExplainCount : Nat := 192
def liveCarrierRuleCount : Nat := 182
def liveCarrierRegCount : Nat := 7
def liveCarrierReplyCount : Nat := 128
def liveCarrierDecisionCount : Nat := 3
def liveCarrierNoticeCount : Nat := 19
def liveCarrierOpinionCount : Nat := 2
def liveCarrierAnswerCount : Nat := 0
def liveCarrierLetterCount : Nat := 7
def liveCarrierOtherCount : Nat := 36

def liveDocFaShiCount : Nat := 6
def liveDocSppShiCount : Nat := 33
def liveDocFaFaCount : Nat := 8
def liveDocFaFuCount : Nat := 10
def liveDocHistJudicialCount : Nat := 20
def liveDocOtherJointCount : Nat := 0
def liveDocMissingCount : Nat := 499

def liveWithCommitteeCount : Nat := 20
def liveWithoutCommitteeCount : Nat := 556

structure FormalAnomalyWitness where
  faultId : String
  kind : String
  relPath : String
  severityCode : Nat
  deriving DecidableEq, Repr

structure MirrorEvidenceInput where
  recordId : String
  issuer : IssuerRef
  matter : InterpretiveMatter
  formalCarrier : Bool
  hasDocNumber : Bool
  docNumber : String
  docIssuer : Option OrgId
  passedCommittee : Bool
  publishedOn : Nat
  effectiveOn : Nat
  officialGazetteVerified : Bool
  filingEvidenceKnown : Bool
  textAndFactsVerified : Bool
  deriving DecidableEq, Repr

def MirrorEvidenceInput.toAuthorization (m : MirrorEvidenceInput) : InterpretiveAuthorization :=
  { basis := {
      kind := if m.formalCarrier then .judicialInterpretation else .adminNormative
      sourceTitle := m.recordId
      documentNumber := m.docNumber
      effectiveDate := if m.effectiveOn == 0 then none else some m.effectiveOn
    }
    issuer := m.issuer
    matter := m.matter
    procedure := {
      passedJudicialCommittee := m.passedCommittee
      publishedAsOfficialGazette := m.officialGazetteVerified
      documentNumber := m.docNumber
      documentNumberIssuer := m.docIssuer
      numberMatchesForm := m.hasDocNumber
      formIsRecognized := m.formalCarrier
    }
    publication := {
      publishedOn := m.publishedOn
      effectiveOn := m.effectiveOn
      filingDeadlineOn := m.publishedOn
      evidenceKnownOn := if m.filingEvidenceKnown then some m.publishedOn else none
    }
    issuerVerified := .established
    textVerified := if m.textAndFactsVerified then .established else .undetermined
    factsVerified := if m.textAndFactsVerified then .established else .undetermined }

private theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) :
    (xs ++ ys).all p = true := by
  simp [List.all_append, hx, hy]

/-- Court directory partition sums to 727 mirror tip directories. -/
theorem court_partition_sound :
    spcDirectoriesCount + sppDirectoriesCount = mirrorDirectoriesTotal := by decide

/-- Reconciled four-state status partition sums to 727 directories. -/
theorem reconciled_status_partition_sound :
    liveActiveCount + repealedCount + amendedOrSupersededCount + undeterminedCount = mirrorDirectoriesTotal := by decide

/-- Live-active carrier form partition sums to all 576 active JIs. -/
theorem live_carrier_partition_sound :
    liveCarrierExplainCount + liveCarrierRuleCount + liveCarrierRegCount + liveCarrierReplyCount +
    liveCarrierDecisionCount + liveCarrierNoticeCount + liveCarrierOpinionCount + liveCarrierAnswerCount +
    liveCarrierLetterCount + liveCarrierOtherCount = liveActiveCount := by decide

/-- Live-active document number series partition sums to 576 active JIs. -/
theorem live_doc_series_partition_sound :
    liveDocFaShiCount + liveDocSppShiCount + liveDocFaFaCount + liveDocFaFuCount +
    liveDocHistJudicialCount + liveDocOtherJointCount + liveDocMissingCount = liveActiveCount := by decide

/-- Live-active committee passage extraction partition sums to 576 active JIs. -/
theorem live_committee_partition_sound :
    liveWithCommitteeCount + liveWithoutCommitteeCount = liveActiveCount := by decide

/-- Any mirror record lacking verified official text/facts fails closed to `.pendingVerification` with zero binding effect. -/
theorem mirror_unverified_always_pending (policy : CompetencePolicy) (m : MirrorEvidenceInput) (day : Nat)
    (h : m.textAndFactsVerified = false) :
    authorize policy m.toAuthorization day = .pendingVerification ∧
    effectOf m.toAuthorization (authorize policy m.toAuthorization day) = .none ∧
    bindingForConclusion policy m.toAuthorization day = false := by
  simp [MirrorEvidenceInput.toAuthorization, authorize, evidenceComplete, effectOf, bindingForConclusion, h]

def formalAnomalyWitnesses : List FormalAnomalyWitness := [
]

/-- Structural invariant guard: every anomaly emitted by Python carries severity >= 1 (vacuous on 0 items). -/
theorem all_formal_anomalies_well_formed :
    formalAnomalyWitnesses.all (fun w => w.severityCode >= 1) = true := by decide

def liveMirrorEvidenceInputs_chunk_0 : List MirrorEvidenceInput := [
  ⟨"6429b62f4240", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, false, "", none, false, 0, 20210701, false, false, false⟩,
  ⟨"02444b67c915", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, false, "", none, false, 20191230, 20191230, false, false, false⟩,
  ⟨"ef0d2ba2bed9", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2001〕4号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"34199b8017ea", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, false, "", none, false, 20200803, 0, false, false, false⟩,
  ⟨"8496618775c5", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, false, "", none, false, 20190226, 0, false, false, false⟩,
  ⟨"6d36549c5ab1", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, false, "", none, false, 20210702, 20210801, false, false, false⟩,
  ⟨"f67f74f8f625", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, false, "", none, false, 0, 20210901, false, false, false⟩,
  ⟨"02054a4904b1", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔1998〕3号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"23a6cfc384c6", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b6e8af263d13", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2000〕2号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"51c47bf9e1e4", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2015〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"1ff172caf311", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2002〕3号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"42f021e04aff", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2022〕2号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"ce2874a8684b", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2009〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"57755df98683", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2002〕5号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"83ec464c1c5c", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2000〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"6bd2a6dc00ea", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2015〕4号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"9cd086151431", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2013〕4号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"1e63d8270d2b", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔1998〕2号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"20955688438d", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔1998〕5号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"40ca2c648ecf", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2007〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"c39ba1030e1a", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2011〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"6d30b43fdb4a", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔1998〕6号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"5bc8eaf2575a", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔1998〕4号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"86b357bf53df", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2001〕2号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"e7dcfab73533", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2015〕2号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"61b1128d6f52", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2014〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"50e6842b4589", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2008〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"6d21b5949be9", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2018〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"24f476065430", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔1997〕5号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"4c0c6f6d4baf", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2003〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"3b701ec8f2ed", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2000〕3号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_1 : List MirrorEvidenceInput := [
  ⟨"75c2620cd3ad", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2006〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"34531ada1a6c", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2001〕3号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"de21de1782d0", .organization supremeProcuratorateOrgId, .procuratorateApplication, false, true, "高检发释字〔1997〕4号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"d0283731147f", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2002〕4号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"34775d213fe0", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"d1972fd5d5f3", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2017〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"2c49b2d6fda4", .organization supremeProcuratorateOrgId, .procuratorateApplication, false, true, "高检发释字〔1997〕3号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"fed3d8c80b3b", .organization supremeProcuratorateOrgId, .procuratorateApplication, true, true, "高检发释字〔2002〕1号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"02abc8d5cebc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 0, 20210801, false, false, false⟩,
  ⟨"456a93a49a1f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 0, 20220101, false, false, false⟩,
  ⟨"f2fd6a6f3c28", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1fee1abba4ff", .organization supremeCourtOrgId, .trialApplication, false, true, "法（经）发〔1986〕30号", some supremeCourtOrgId, false, 19861025, 0, false, false, false⟩,
  ⟨"2fa47dcd5378", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"398e7ea77fbc", .organization supremeCourtOrgId, .trialApplication, false, true, "法发〔1994〕9号", some supremeCourtOrgId, false, 19940422, 0, false, false, false⟩,
  ⟨"894d40b874bc", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19960813, 0, false, false, false⟩,
  ⟨"fdd5029f6ac6", .organization supremeCourtOrgId, .trialApplication, false, true, "〔84〕法研字第9号", some supremeCourtOrgId, false, 19840615, 0, false, false, false⟩,
  ⟨"ce22bfef59f7", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"14d042b4a48b", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19890907, 0, false, false, false⟩,
  ⟨"9b34dcd17572", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20191125, 20191206, false, false, false⟩,
  ⟨"b5bce741fbf3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8fb73063c856", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e50a30ba9820", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"dc1bcb674c5e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b18e474339ed", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"0d7a50fc8f52", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170601, false, false, false⟩,
  ⟨"eda1324300e6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200914, false, false, false⟩,
  ⟨"a1f065e3ab64", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"05bb06634eaa", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250426, false, false, false⟩,
  ⟨"89c4e1758ac4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"d27058dc8a79", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20160101, false, false, false⟩,
  ⟨"70eba34f14dc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"035e185563ed", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_2 : List MirrorEvidenceInput := [
  ⟨"63c26fc21c51", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b2f04e9a6ac9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190701, false, false, false⟩,
  ⟨"309262c4aa4d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260409, false, false, false⟩,
  ⟨"da841235e36c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20151216, false, false, false⟩,
  ⟨"d9aba4ac0054", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20221219, false, false, false⟩,
  ⟨"ae988a3c5de3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"4dd18e0c8117", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240320, false, false, false⟩,
  ⟨"306b064e72c2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220306, false, false, false⟩,
  ⟨"ed53791a4dd6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"0531fc417fbf", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220101, false, false, false⟩,
  ⟨"e79c22d6068c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"3a784c1ed82b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"4df2abb29f60", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20160101, false, false, false⟩,
  ⟨"78c3c8ee8c94", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"9795538fcd1e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e03b66ba3b7d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"bf4cf4d2411a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230601, false, false, false⟩,
  ⟨"b106bfdfc577", .organization supremeCourtOrgId, .trialApplication, true, true, "法释〔2017〕11号", some supremeCourtOrgId, true, 20170627, 20170701, false, false, false⟩,
  ⟨"b764e744b1dc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ea535d2e2766", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20241201, false, false, false⟩,
  ⟨"1c24396504f4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250826, false, false, false⟩,
  ⟨"ba11ba705591", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190701, false, false, false⟩,
  ⟨"8dc0284e9928", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"35a1710cdcb9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240820, false, false, false⟩,
  ⟨"12d6c2a127f6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220515, false, false, false⟩,
  ⟨"ab18d52c9008", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"3401a9da4b85", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230815, false, false, false⟩,
  ⟨"14819cd41429", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1bcb3333fb5f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a6694f9c816d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ca1f8e6ddd74", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"cbe475e8778e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220409, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_3 : List MirrorEvidenceInput := [
  ⟨"6885c1161d1e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250506, false, false, false⟩,
  ⟨"81a85158b008", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210811, false, false, false⟩,
  ⟨"024e8e6a016a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170201, false, false, false⟩,
  ⟨"0608c7437822", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170725, false, false, false⟩,
  ⟨"9812363db9c9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190904, false, false, false⟩,
  ⟨"88528219c8ae", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170901, false, false, false⟩,
  ⟨"121b3e650956", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20181001, false, false, false⟩,
  ⟨"f5d3ea1c169e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"821eb387d775", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250118, false, false, false⟩,
  ⟨"d6b035983919", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"841cee5b91af", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20160418, 20160418, false, false, false⟩,
  ⟨"d6d8132d9ae4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260501, false, false, false⟩,
  ⟨"3d7664d456c7", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f29e1191a834", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"9178df4bf279", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190201, false, false, false⟩,
  ⟨"d59a4d6ab41d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20191101, false, false, false⟩,
  ⟨"e3ceea4f374f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"5b8f3738d854", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260518, false, false, false⟩,
  ⟨"85698e1393da", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"090bdf50c258", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b1a5c313db64", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ad30236e077e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20161201, false, false, false⟩,
  ⟨"e26ad86caebd", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"fd6a4eccd32e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1eae3ec320f6", .organization supremeCourtOrgId, .trialApplication, false, true, "高检会〔1994〕37号", some supremeCourtOrgId, false, 19940829, 0, false, false, false⟩,
  ⟨"c1a5ae011c15", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8e5e62a25675", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210301, false, false, false⟩,
  ⟨"75300f31c66a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"951b68850a99", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"87feec7c7bc8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"96f652321290", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240301, false, false, false⟩,
  ⟨"79cd8459decb", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20151101, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_4 : List MirrorEvidenceInput := [
  ⟨"2c42e7f26b7d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"5e304c87618a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180302, false, false, false⟩,
  ⟨"d315aac42139", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8c141cfe4136", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20200319, 20200321, false, false, false⟩,
  ⟨"cc7087c44101", .organization supremeCourtOrgId, .trialApplication, true, true, "高检发释字〔2001〕5号", some supremeProcuratorateOrgId, false, 0, 0, false, false, false⟩,
  ⟨"ffb3d4209bf2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260522, false, false, false⟩,
  ⟨"3c091c7d349f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170105, false, false, false⟩,
  ⟨"875292b076f4", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ee8fed39d115", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"12aecebc38af", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"994deed4bba6", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"30d9123b28d3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"196061b17619", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20151101, false, false, false⟩,
  ⟨"fdc7d46af4b1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7985aa343af9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ffd37004353a", .organization supremeCourtOrgId, .trialApplication, true, true, "法释〔2015〕19号", some supremeCourtOrgId, false, 0, 20151101, false, false, false⟩,
  ⟨"a1f71d63d402", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e92813bb0ab9", .organization supremeCourtOrgId, .trialApplication, true, true, "法复〔1995〕1号", some supremeCourtOrgId, false, 19950129, 0, false, false, false⟩,
  ⟨"557e84e34ca8", .organization supremeCourtOrgId, .trialApplication, true, true, "〔1992〕民他字第10号", some supremeCourtOrgId, false, 19930215, 0, false, false, false⟩,
  ⟨"61020351ae62", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180810, false, false, false⟩,
  ⟨"035ee5250f1f", .organization supremeCourtOrgId, .trialApplication, false, true, "法函〔1993〕33号", some supremeCourtOrgId, false, 19930417, 0, false, false, false⟩,
  ⟨"809dc903cac6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"0bc5e5f1a824", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180426, false, false, false⟩,
  ⟨"3a6a7b886a10", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8db88060d8ae", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"4f648078561e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180907, false, false, false⟩,
  ⟨"5a235f2cd99d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20251101, false, false, false⟩,
  ⟨"ba7e51fc4ab4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"76ec22d2579b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ef4a2221a725", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"d6788404b40e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"42ac5d34a74f", .organization supremeCourtOrgId, .trialApplication, true, true, "法复〔1995〕7号", some supremeCourtOrgId, false, 19951006, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_5 : List MirrorEvidenceInput := [
  ⟨"8268e55c931b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"dcdaf3e90791", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180301, false, false, false⟩,
  ⟨"a1903fce265f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ed1cbcba939d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20160427, 20160501, false, false, false⟩,
  ⟨"94b38f1cf18c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6479912b8c8b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20130901, false, false, false⟩,
  ⟨"9fd43b22b833", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20161201, false, false, false⟩,
  ⟨"a4e14e555518", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"46806ec46638", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220101, false, false, false⟩,
  ⟨"c217eb90cc70", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"3abd60882288", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"d16dc0b8a2a7", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20161001, false, false, false⟩,
  ⟨"9cc981fbe4a7", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"005627212c1f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20120101, false, false, false⟩,
  ⟨"92727b77cf9a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"9781e3f9f1a4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"54bc9a0e4232", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f0ff1fd40a50", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170301, false, false, false⟩,
  ⟨"28b23f01af45", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220101, false, false, false⟩,
  ⟨"7f5a6a0a03b5", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1143c0ede391", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e5deddf90ae3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20050101, false, false, false⟩,
  ⟨"0ec39032a859", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20050101, false, false, false⟩,
  ⟨"92b83be8888b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20041101, false, false, false⟩,
  ⟨"e58278ed1123", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20160701, false, false, false⟩,
  ⟨"91c22d7ae52d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20150415, 20150501, false, false, false⟩,
  ⟨"9a23c923e629", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180901, false, false, false⟩,
  ⟨"f7b9229a309c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170101, false, false, false⟩,
  ⟨"8b731f913f46", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8b5876706121", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f487b0d35c7a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"72316412427d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20140301, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_6 : List MirrorEvidenceInput := [
  ⟨"44ee315bd5e6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180901, false, false, false⟩,
  ⟨"940c44c05940", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"01ee3c4dff88", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20160711, 20160713, false, false, false⟩,
  ⟨"ac848f1f83f6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20050101, false, false, false⟩,
  ⟨"f5195913a3ae", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180101, false, false, false⟩,
  ⟨"aa9a37e09fc9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"18e882578573", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a24810e96ee7", .organization supremeCourtOrgId, .trialApplication, true, true, "法释〔2016〕7号", some supremeCourtOrgId, false, 0, 20160501, false, false, false⟩,
  ⟨"eaa177a0a334", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"0024db02928d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f2eddfe27895", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1ff8ddb6f7ac", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"afdd685c465b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8566f527d34e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20181001, false, false, false⟩,
  ⟨"daa93f5845a2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230801, false, false, false⟩,
  ⟨"43f8aca3c6e0", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8a595ce1be16", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 20220325, false, false, false⟩,
  ⟨"f0efde22f68b", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"297c34aac2cc", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"bbecfb68fd2a", .organization supremeCourtOrgId, .trialApplication, false, true, "法释〔2017〕4号", some supremeCourtOrgId, false, 0, 0, false, false, false⟩,
  ⟨"9ef15b62c858", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"846af4810c58", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"aa1f2835c126", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 20220215, false, false, false⟩,
  ⟨"632596dbda6b", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 20240129, false, false, false⟩,
  ⟨"da432f39ea3e", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b8708e587495", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"30621aae9e80", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250501, false, false, false⟩,
  ⟨"53d05226d8dc", .organization supremeCourtOrgId, .trialApplication, true, true, "法（经）复〔1990〕15号", some supremeCourtOrgId, false, 19901009, 0, false, false, false⟩,
  ⟨"e60d15c1caa7", .organization supremeCourtOrgId, .trialApplication, false, true, "〔1990〕民他字第56号", some supremeCourtOrgId, false, 19910131, 0, false, false, false⟩,
  ⟨"a31893cc3f6b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6a21da038347", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f99d74234488", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_7 : List MirrorEvidenceInput := [
  ⟨"f5af0ce57575", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a2f38599ee70", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"c25c2e5c8fca", .organization supremeCourtOrgId, .trialApplication, true, true, "法复〔1993〕3号", some supremeCourtOrgId, false, 19930416, 0, false, false, false⟩,
  ⟨"a795212efb1c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"5f77b146b8dd", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220801, false, false, false⟩,
  ⟨"58c245775e6d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190601, false, false, false⟩,
  ⟨"dcab319830bd", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170101, false, false, false⟩,
  ⟨"6a928f45e9ec", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240501, false, false, false⟩,
  ⟨"f56647b7095c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"2d66bfa81e79", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210401, false, false, false⟩,
  ⟨"59ab42689567", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a9ce02905ad8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210316, false, false, false⟩,
  ⟨"77a94479b0dc", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19931119, 0, false, false, false⟩,
  ⟨"3ff30dbd0e41", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"0f1a232e72b8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6403ba279fbd", .organization supremeCourtOrgId, .trialApplication, true, true, "法释〔2017〕14号", some supremeCourtOrgId, false, 0, 0, false, false, false⟩,
  ⟨"791e2e0a72ae", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"839adc017841", .organization supremeCourtOrgId, .trialApplication, true, true, "法释〔2017〕9号", some supremeCourtOrgId, false, 0, 20170501, false, false, false⟩,
  ⟨"b10e862eadfd", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"c072e9818ed6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7960cdccf256", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e28207b0323d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ffca7f5a62b3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"075cd488a989", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"96fe95d7d8a5", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"87a05db2cec4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"316d6dc42a8c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1f104312bb4a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e4d44cec82f1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"4f19167f2482", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a24d1f0d0428", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 20030115, 0, false, false, false⟩,
  ⟨"64daad3c65fa", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_8 : List MirrorEvidenceInput := [
  ⟨"13f2406893b8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"aefa0a76604a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"790662fee696", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8103bfeb42a9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"437781ab5faa", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"c922bdae06d8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e3cfdef2f5a1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6f6bb41e7cc1", .organization supremeCourtOrgId, .trialApplication, true, true, "〔81〕法研字第23号", some supremeCourtOrgId, false, 19810804, 0, false, false, false⟩,
  ⟨"02ab41c1a199", .organization supremeCourtOrgId, .trialApplication, true, true, "法复〔1996〕17号", some supremeCourtOrgId, false, 19961122, 0, false, false, false⟩,
  ⟨"adafafc9c8c7", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"4e82e2fc9d25", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190101, false, false, false⟩,
  ⟨"d67ff6b76c8e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"4e6bad66a5a2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"3b0a514a890c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200912, false, false, false⟩,
  ⟨"a3dde9d8df52", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b5fd44a697e1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6414c687835f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f0f5b273e981", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"162583ac6ceb", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220501, false, false, false⟩,
  ⟨"0e3eb6e74447", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180101, false, false, false⟩,
  ⟨"cc81eb2ffaf4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"920490cb6f32", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"0fa7072b0f4f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20020901, false, false, false⟩,
  ⟨"6f1d37bc6d3a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"acb424d5e860", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6b97d918e5fe", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210801, false, false, false⟩,
  ⟨"87fecf5bb03c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e775d7f57d46", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7aca2d8c5032", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210707, false, false, false⟩,
  ⟨"23381085d8bf", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210303, false, false, false⟩,
  ⟨"426f6acfcdfe", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260501, false, false, false⟩,
  ⟨"6cbf2e7d8810", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_9 : List MirrorEvidenceInput := [
  ⟨"e4093a9a9c0d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20160401, false, false, false⟩,
  ⟨"dcd292b526f5", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200912, false, false, false⟩,
  ⟨"6b6972e5f76c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20060101, false, false, false⟩,
  ⟨"ec4e072dab4d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"05b6afcd332b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"2734dad4ebca", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8a2c04143899", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"2097f91ed8b8", .organization supremeCourtOrgId, .trialApplication, true, true, "法（经）复〔1988〕50号", some supremeCourtOrgId, false, 19881019, 0, false, false, false⟩,
  ⟨"539449273456", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"74178def9acc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 0, 0, false, false, false⟩,
  ⟨"ebdcc001a2c1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"87d53512e1a0", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"88445048d5a3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250901, false, false, false⟩,
  ⟨"6335645247c6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"fd85704a7094", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a3394bf406a1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"def4aa26d80b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"2abccad965b9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20030101, false, false, false⟩,
  ⟨"49bf220d30e2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20030101, false, false, false⟩,
  ⟨"5f8c6ad4b159", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20160801, 20160802, false, false, false⟩,
  ⟨"c16a40fe7dea", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20160801, 20160802, false, false, false⟩,
  ⟨"e1738eb2554a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230601, false, false, false⟩,
  ⟨"de87727af260", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20030601, false, false, false⟩,
  ⟨"50b10bb57905", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"055c4ab4624e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"0fc0e2c8f749", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210401, false, false, false⟩,
  ⟨"7c3a845d3f44", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20021001, false, false, false⟩,
  ⟨"a5f13c6ed901", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240701, false, false, false⟩,
  ⟨"1f48b856f66a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"c933c3485903", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"572c9ea13dfe", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"06ed3bbbcc8b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_10 : List MirrorEvidenceInput := [
  ⟨"58aa9214ac30", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20091001, false, false, false⟩,
  ⟨"5ccac89d678f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"cbc97500b5e1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260630, false, false, false⟩,
  ⟨"f668bb36bda6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"55bcaf31d1db", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8f065bf107bb", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250724, false, false, false⟩,
  ⟨"86403c39fae9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"95a9cf8c2f7f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20050101, false, false, false⟩,
  ⟨"d51ef7df9e26", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e2fda73aed0a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20161221, 20170101, false, false, false⟩,
  ⟨"ac8a09c9325a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"db37bf7f70c0", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"2923add037a5", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ab258158c6df", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"82306c01160f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f22c4914aa99", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250601, false, false, false⟩,
  ⟨"05b35e6a7d95", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"61817a85bcd7", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20030701, false, false, false⟩,
  ⟨"5bcdf7f5bc5c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a82ff7eeda73", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"4b277cf63eea", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220615, false, false, false⟩,
  ⟨"82b39346f4cd", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20160411, false, false, false⟩,
  ⟨"bebb571e33b9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20160907, 20161001, false, false, false⟩,
  ⟨"8a55b085144b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"cc8f399af47a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b5bb77199185", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"af3383108064", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 0, 0, false, false, false⟩,
  ⟨"d50f7f037cf2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20070101, false, false, false⟩,
  ⟨"6ee894ac309a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7a110e2c9486", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180115, false, false, false⟩,
  ⟨"0edbd6eac8cf", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"092b2b33b21d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_11 : List MirrorEvidenceInput := [
  ⟨"cf71742bdfe4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20050901, false, false, false⟩,
  ⟨"64ed3a232d08", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e0440860a6af", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"eb74b6c95e36", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260922, false, false, false⟩,
  ⟨"b25332f22b6a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20050801, false, false, false⟩,
  ⟨"91cbb6da138f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"93fdf86f064b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8507bfb5adb3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240101, false, false, false⟩,
  ⟨"e958d5fc106a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240201, false, false, false⟩,
  ⟨"417788952928", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220301, false, false, false⟩,
  ⟨"c6a34c6f0a1c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20200927, 20200929, false, false, false⟩,
  ⟨"c4be6e4ae73e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20091001, false, false, false⟩,
  ⟨"9ca80bd08a0d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20161201, false, false, false⟩,
  ⟨"3322cdf6b3ef", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"5f52248b2178", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"2fe533c4c361", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220120, false, false, false⟩,
  ⟨"953047c9b726", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230901, false, false, false⟩,
  ⟨"57ec6ba3444c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190605, false, false, false⟩,
  ⟨"304bf133731e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"62c4c99e48f8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210705, false, false, false⟩,
  ⟨"f7b5b9df53ed", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a50ae5366978", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260201, false, false, false⟩,
  ⟨"7c2fff564e85", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"3736028757ea", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f961e5e0a791", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b619526c021c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230815, false, false, false⟩,
  ⟨"257f04fab931", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"94dc720fd94d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a000bdf72c18", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"fae9f990c341", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"5dfde9a12f47", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220315, false, false, false⟩,
  ⟨"a289cfb1217c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_12 : List MirrorEvidenceInput := [
  ⟨"b79b419eeb28", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"98fa297e0b5d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"9de384faaecd", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20140301, false, false, false⟩,
  ⟨"41382ad90d7c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200101, false, false, false⟩,
  ⟨"7448f34c7b49", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ad01b37b0c90", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220501, false, false, false⟩,
  ⟨"1827a0ff4c66", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220122, false, false, false⟩,
  ⟨"d46bba292ff1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"838e8c4052dc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200101, false, false, false⟩,
  ⟨"1dbe30c9a2ca", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1d5d30b22e85", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"d8709f269b34", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260630, false, false, false⟩,
  ⟨"176d841943c6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"691c8013b7fc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"153e076f9593", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"79c319dca568", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6c716fcf1261", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a3fff033cc11", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a258941e8868", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250501, false, false, false⟩,
  ⟨"c7b0c7d289af", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"f91933aca36b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240822, false, false, false⟩,
  ⟨"ee384e3f891e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e31f9f740bfe", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a07fce1ce92d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7f99e3a40517", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19950614, 0, false, false, false⟩,
  ⟨"925ef75e35e8", .organization supremeCourtOrgId, .trialApplication, false, true, "〔80〕法研字第7号", some supremeCourtOrgId, false, 19800215, 0, false, false, false⟩,
  ⟨"4056545b8190", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20150715, 20150717, false, false, false⟩,
  ⟨"8188a6d9f609", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"c5ab69a555ff", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7cae29c871fb", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"fced6e19d86b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"89daa242dd0f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_13 : List MirrorEvidenceInput := [
  ⟨"944885ad3da9", .organization supremeCourtOrgId, .trialApplication, false, true, "〔1996〕法行字第5号", some supremeCourtOrgId, false, 19960506, 0, false, false, false⟩,
  ⟨"538b98a4d5d4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e9330076446d", .organization supremeCourtOrgId, .trialApplication, true, true, "法复〔1995〕5号", some supremeCourtOrgId, false, 19950810, 0, false, false, false⟩,
  ⟨"8b880c72b43d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"fb407a310ce1", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7a9539ed2f85", .organization supremeCourtOrgId, .trialApplication, false, true, "〔1995〕法行字第9号", some supremeCourtOrgId, false, 19950906, 0, false, false, false⟩,
  ⟨"c9c5ed77e3c5", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"9923dee61ac0", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8e1850bba769", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"3021f72725eb", .organization supremeCourtOrgId, .trialApplication, true, true, "法复〔1995〕8号", some supremeCourtOrgId, false, 19951106, 0, false, false, false⟩,
  ⟨"39cda6ef56a1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ce250cb138b6", .organization supremeCourtOrgId, .trialApplication, true, true, "〔78〕法办研字第19号", some supremeCourtOrgId, false, 19780905, 0, false, false, false⟩,
  ⟨"68e742f0643c", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19861107, 0, false, false, false⟩,
  ⟨"36f55efd5faf", .organization supremeCourtOrgId, .trialApplication, false, true, "法发〔1996〕34号", some supremeCourtOrgId, false, 19961231, 0, false, false, false⟩,
  ⟨"e9cef0e7310c", .organization supremeCourtOrgId, .trialApplication, false, true, "法发〔1994〕16号", some supremeCourtOrgId, false, 19940727, 0, false, false, false⟩,
  ⟨"ac9a57e25fa6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"19227f795673", .organization supremeCourtOrgId, .trialApplication, false, true, "法函〔1994〕34号", some supremeCourtOrgId, false, 19940627, 0, false, false, false⟩,
  ⟨"ecae6d1f99c7", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8040f09a56dc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1797b93e8af9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230101, false, false, false⟩,
  ⟨"002e9c639296", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"712c419926d4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a1a4197daed7", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180301, false, false, false⟩,
  ⟨"888dedb44cc3", .organization supremeCourtOrgId, .trialApplication, false, true, "法（经）发〔1987〕5号", some supremeCourtOrgId, false, 19870410, 0, false, false, false⟩,
  ⟨"dba6a4877ead", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180301, false, false, false⟩,
  ⟨"f277381c258d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"aa9196d27b8a", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19940114, 0, false, false, false⟩,
  ⟨"dfdbb7e14eea", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"dde398c12967", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20190318, 20190501, false, false, false⟩,
  ⟨"7854a64416ff", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"d222b8de9247", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6c41867f7adc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_14 : List MirrorEvidenceInput := [
  ⟨"79d437c11ab5", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"894a2ef70076", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20050606, false, false, false⟩,
  ⟨"2e30702d681e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6fd8895e9a54", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"4df2adab311e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210401, false, false, false⟩,
  ⟨"255a4eaa0b1d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f035446f85bf", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190901, false, false, false⟩,
  ⟨"05f679ea2a91", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"25e495ca4e4a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6a6b5ba1b714", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20161201, false, false, false⟩,
  ⟨"405cffc68313", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170501, false, false, false⟩,
  ⟨"cfe9637e586d", .organization supremeCourtOrgId, .trialApplication, true, true, "法复〔1997〕1号", some supremeCourtOrgId, false, 19970123, 0, false, false, false⟩,
  ⟨"2c118a93b542", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200501, false, false, false⟩,
  ⟨"7ababb700f56", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"c4fbb4d8a84d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"90c562af7114", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20160301, false, false, false⟩,
  ⟨"fdb1aa43d5e6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"9108e8c32075", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20160301, false, false, false⟩,
  ⟨"c228949b3cb1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"58b6065b7282", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"d88e77bfb1f8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230101, false, false, false⟩,
  ⟨"8a28142eea13", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7305a5077545", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"17e8ae09fca3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220101, false, false, false⟩,
  ⟨"11b11834f00f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230901, false, false, false⟩,
  ⟨"742704e72eb7", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"27c94f00d0c4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20201118, false, false, false⟩,
  ⟨"fc8edeeb40e8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190101, false, false, false⟩,
  ⟨"f8a2329056a3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"90f4a922583e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"6331152365d2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"bb0e96f9ee79", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_15 : List MirrorEvidenceInput := [
  ⟨"13ccbfc9b7e2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220501, false, false, false⟩,
  ⟨"1fff076b3abc", .organization supremeCourtOrgId, .trialApplication, true, true, "法民〔1990〕8号", some supremeCourtOrgId, false, 19900414, 0, false, false, false⟩,
  ⟨"f003200f241c", .organization supremeCourtOrgId, .trialApplication, true, true, "法经〔1990〕45号", some supremeCourtOrgId, false, 19900725, 0, false, false, false⟩,
  ⟨"9511ecc695d2", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19950128, 0, false, false, false⟩,
  ⟨"0165de2a311b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"37d191ee6020", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20231116, false, false, false⟩,
  ⟨"17364c490829", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"da209d185b1c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b84012d14191", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ecbdb01e8e2e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200701, false, false, false⟩,
  ⟨"428860f3eb48", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180101, false, false, false⟩,
  ⟨"aadc6aa6a85d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"526054c945d4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20021001, false, false, false⟩,
  ⟨"3485fee26556", .organization supremeCourtOrgId, .trialApplication, true, true, "法（研）复〔1987〕32号", some supremeCourtOrgId, false, 19870826, 0, false, false, false⟩,
  ⟨"a4051250af20", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b867de403d40", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"0fab259b8d8c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20150701, false, false, false⟩,
  ⟨"126b1f941c49", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20150701, false, false, false⟩,
  ⟨"13ff9eb48460", .organization supremeCourtOrgId, .trialApplication, false, true, "法发〔1997〕3号", some supremeCourtOrgId, false, 19970325, 0, false, false, false⟩,
  ⟨"cfc5541ef151", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180701, false, false, false⟩,
  ⟨"f74fb407fd65", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200731, false, false, false⟩,
  ⟨"e6c69acab16e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"a671fa5ea7a4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"42296e311e93", .organization supremeCourtOrgId, .trialApplication, false, true, "法（研）函〔1991〕142号", some supremeCourtOrgId, false, 19911128, 0, false, false, false⟩,
  ⟨"4f657d740ed2", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"20674a8f917d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"33020c823e19", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190501, false, false, false⟩,
  ⟨"a1bc6c48b2c5", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 0, 0, false, false, false⟩,
  ⟨"8b62cee46a97", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1be499519d08", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190328, false, false, false⟩,
  ⟨"4b600f5e04ad", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7b9b643fb744", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_16 : List MirrorEvidenceInput := [
  ⟨"d37b37d59888", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"9c70f4fa90d9", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1a0329c65597", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240701, false, false, false⟩,
  ⟨"eb93428a763b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f08770afab94", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"8435d9d62f17", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"41f33ba179a5", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190429, false, false, false⟩,
  ⟨"1bc688f2c6f8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20170901, false, false, false⟩,
  ⟨"74d6b1fda52a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"1f32a8e83144", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220320, false, false, false⟩,
  ⟨"0af647531f55", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200101, false, false, false⟩,
  ⟨"d682093169ff", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"96af29a53f58", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"62c0cc5fa638", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240927, false, false, false⟩,
  ⟨"d59361be77ab", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20231205, false, false, false⟩,
  ⟨"a565ea084454", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"5f640c049e49", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20250201, false, false, false⟩,
  ⟨"d3faa2037f1c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20220301, false, false, false⟩,
  ⟨"a886fee1767d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"f8d90c9b8f20", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"0245ae93e1cd", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"6007ec1a4329", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20210101, false, false, false⟩,
  ⟨"60fd676c64a4", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20030201, false, false, false⟩,
  ⟨"80bed99fd650", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260501, false, false, false⟩,
  ⟨"65a613f0ba17", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b878d9b1778a", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20240101, false, false, false⟩,
  ⟨"b9162507605c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260815, false, false, false⟩,
  ⟨"27946a3e22a8", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20180208, false, false, false⟩,
  ⟨"7bea42ce2c7f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"3b22c78d0aa6", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"28ecee351c1c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"ca5e2ccef134", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 20131021, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs_chunk_17 : List MirrorEvidenceInput := [
  ⟨"c4b904f8562d", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"34cb8e79c4c3", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20260501, false, false, false⟩,
  ⟨"7efed3722077", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"05064284c69e", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"bec1b0420f4f", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f792121905dc", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"20089138fb4c", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"cb75f799b5b1", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, true, 20160412, 20160414, false, false, false⟩,
  ⟨"96cee71b6bce", .organization supremeCourtOrgId, .trialApplication, false, true, "法办〔1996〕36号", some supremeCourtOrgId, false, 19960508, 0, false, false, false⟩,
  ⟨"d5e5bae9673e", .organization supremeCourtOrgId, .trialApplication, false, true, "法发〔1996〕15号", some supremeCourtOrgId, false, 19960506, 0, false, false, false⟩,
  ⟨"6e1b59567a4a", .organization supremeCourtOrgId, .trialApplication, false, true, "法发〔2002〕13号", some supremeCourtOrgId, false, 20020910, 20021101, false, false, false⟩,
  ⟨"0749cbfb190e", .organization supremeCourtOrgId, .trialApplication, false, true, "〔81〕法民字第2号", some supremeCourtOrgId, false, 19810127, 0, false, false, false⟩,
  ⟨"801c61cd5931", .organization supremeCourtOrgId, .trialApplication, false, true, "法行〔1995〕12号", some supremeCourtOrgId, false, 19950822, 0, false, false, false⟩,
  ⟨"9a516627b222", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20230601, false, false, false⟩,
  ⟨"cc0b1406a39b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190701, false, false, false⟩,
  ⟨"4241e9115f0b", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20190201, false, false, false⟩,
  ⟨"7c45adc89111", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"309fcff39753", .organization supremeCourtOrgId, .trialApplication, true, false, "", none, false, 0, 20200321, false, false, false⟩,
  ⟨"3d37a31b3457", .organization supremeCourtOrgId, .trialApplication, false, true, "法明传〔1995〕16号", some supremeCourtOrgId, false, 19950117, 0, false, false, false⟩,
  ⟨"8fc6166d087a", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"78cd3d33e082", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"9b19d4688dd5", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"be90f71f7405", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"f8ce9deb27ac", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"c912189ab85c", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"e89f3419c25a", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19960923, 0, false, false, false⟩,
  ⟨"c56866fa4fd3", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"7aa7c9c370c5", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"166c55ec14b8", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 0, 0, false, false, false⟩,
  ⟨"b0baeb8de291", .organization supremeCourtOrgId, .trialApplication, false, true, "〔1997〕法行字第6号", some supremeCourtOrgId, false, 19970604, 0, false, false, false⟩,
  ⟨"3b407e246d25", .organization supremeCourtOrgId, .trialApplication, false, false, "", none, false, 19960725, 0, false, false, false⟩,
  ⟨"fce0ed0cdd70", .organization supremeCourtOrgId, .trialApplication, false, true, "〔1996〕法行字第10号", some supremeCourtOrgId, false, 19960824, 0, false, false, false⟩
]

def liveMirrorEvidenceInputs : List MirrorEvidenceInput := liveMirrorEvidenceInputs_chunk_0 ++ (liveMirrorEvidenceInputs_chunk_1 ++ (liveMirrorEvidenceInputs_chunk_2 ++ (liveMirrorEvidenceInputs_chunk_3 ++ (liveMirrorEvidenceInputs_chunk_4 ++ (liveMirrorEvidenceInputs_chunk_5 ++ (liveMirrorEvidenceInputs_chunk_6 ++ (liveMirrorEvidenceInputs_chunk_7 ++ (liveMirrorEvidenceInputs_chunk_8 ++ (liveMirrorEvidenceInputs_chunk_9 ++ (liveMirrorEvidenceInputs_chunk_10 ++ (liveMirrorEvidenceInputs_chunk_11 ++ (liveMirrorEvidenceInputs_chunk_12 ++ (liveMirrorEvidenceInputs_chunk_13 ++ (liveMirrorEvidenceInputs_chunk_14 ++ (liveMirrorEvidenceInputs_chunk_15 ++ (liveMirrorEvidenceInputs_chunk_16 ++ (liveMirrorEvidenceInputs_chunk_17)))))))))))))))))

/-- Every one of the 576 mirror-filtered candidate JIs (frozen #1769 baseline; not an official in-force claim) executes `authorize` to `.pendingVerification` with `.none` binding. -/
theorem all_live_mirror_jis_kernel_pending :
    liveMirrorEvidenceInputs.all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by
  unfold liveMirrorEvidenceInputs
  have h0 : (liveMirrorEvidenceInputs_chunk_0).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h1 : (liveMirrorEvidenceInputs_chunk_1).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h2 : (liveMirrorEvidenceInputs_chunk_2).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h3 : (liveMirrorEvidenceInputs_chunk_3).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h4 : (liveMirrorEvidenceInputs_chunk_4).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h5 : (liveMirrorEvidenceInputs_chunk_5).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h6 : (liveMirrorEvidenceInputs_chunk_6).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h7 : (liveMirrorEvidenceInputs_chunk_7).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h8 : (liveMirrorEvidenceInputs_chunk_8).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h9 : (liveMirrorEvidenceInputs_chunk_9).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h10 : (liveMirrorEvidenceInputs_chunk_10).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h11 : (liveMirrorEvidenceInputs_chunk_11).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h12 : (liveMirrorEvidenceInputs_chunk_12).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h13 : (liveMirrorEvidenceInputs_chunk_13).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h14 : (liveMirrorEvidenceInputs_chunk_14).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h15 : (liveMirrorEvidenceInputs_chunk_15).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h16 : (liveMirrorEvidenceInputs_chunk_16).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  have h17 : (liveMirrorEvidenceInputs_chunk_17).all (fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) && decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) && !bindingForConclusion competence m.toAuthorization asOfDay) = true := by decide
  exact list_all_append h0 (list_all_append h1 (list_all_append h2 (list_all_append h3 (list_all_append h4 (list_all_append h5 (list_all_append h6 (list_all_append h7 (list_all_append h8 (list_all_append h9 (list_all_append h10 (list_all_append h11 (list_all_append h12 (list_all_append h13 (list_all_append h14 (list_all_append h15 (list_all_append h16 (h17)))))))))))))))))

/-- All 576 mirror-filtered candidate JIs (frozen #1769 baseline; not an official in-force claim) are represented 1-to-1 in `liveMirrorEvidenceInputs`. -/
theorem live_mirror_count_matches :
    liveMirrorEvidenceInputs.length = liveActiveCount := by
  unfold liveMirrorEvidenceInputs liveActiveCount
  have c0 : liveMirrorEvidenceInputs_chunk_0.length = 32 := by decide
  have c1 : liveMirrorEvidenceInputs_chunk_1.length = 32 := by decide
  have c2 : liveMirrorEvidenceInputs_chunk_2.length = 32 := by decide
  have c3 : liveMirrorEvidenceInputs_chunk_3.length = 32 := by decide
  have c4 : liveMirrorEvidenceInputs_chunk_4.length = 32 := by decide
  have c5 : liveMirrorEvidenceInputs_chunk_5.length = 32 := by decide
  have c6 : liveMirrorEvidenceInputs_chunk_6.length = 32 := by decide
  have c7 : liveMirrorEvidenceInputs_chunk_7.length = 32 := by decide
  have c8 : liveMirrorEvidenceInputs_chunk_8.length = 32 := by decide
  have c9 : liveMirrorEvidenceInputs_chunk_9.length = 32 := by decide
  have c10 : liveMirrorEvidenceInputs_chunk_10.length = 32 := by decide
  have c11 : liveMirrorEvidenceInputs_chunk_11.length = 32 := by decide
  have c12 : liveMirrorEvidenceInputs_chunk_12.length = 32 := by decide
  have c13 : liveMirrorEvidenceInputs_chunk_13.length = 32 := by decide
  have c14 : liveMirrorEvidenceInputs_chunk_14.length = 32 := by decide
  have c15 : liveMirrorEvidenceInputs_chunk_15.length = 32 := by decide
  have c16 : liveMirrorEvidenceInputs_chunk_16.length = 32 := by decide
  have c17 : liveMirrorEvidenceInputs_chunk_17.length = 32 := by decide
  simp [List.length_append, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17]

/-! ## 《人民法院在线诉讼规则》与三值形式授权核验算例（#454 阶段 3 验收） -/

-- 镜像 `序言.md` 载明：2021年5月18日最高人民法院审判委员会第1838次会议通过，自2021年8月1日起施行；
-- 官方公告（https://www.court.gov.cn/zixun/xiangqing/309551.html）补充发文字号 `法释〔2021〕12号`、公布日 `2021-06-16`；
-- `evidenceKnownOn := some 20210710` 为受控按期备案夹具日期，用以分离 `.authorized` 与 `.authorizedPendingFiling`。
private def onlineLitigationBasis : AuthorityBasis :=
  { kind := .judicialInterpretation, sourceTitle := "人民法院在线诉讼规则"
    documentNumber := "法释〔2021〕12号", effectiveDate := some 20210801 }

private def onlineLitigationProc : ProcedureMarks :=
  { passedJudicialCommittee := true, publishedAsOfficialGazette := true
    documentNumber := "法释〔2021〕12号", documentNumberIssuer := some supremeCourtOrgId,
    numberMatchesForm := true, formIsRecognized := true }

private def onlineLitigationWithFiling : InterpretiveAuthorization :=
  { basis := onlineLitigationBasis, issuer := .organization supremeCourtOrgId, matter := .trialApplication
    procedure := onlineLitigationProc
    publication := { publishedOn := 20210616, effectiveOn := 20210801, filingDeadlineOn := 20210716, evidenceKnownOn := some 20210710 }
    issuerVerified := .established, textVerified := .established, factsVerified := .established }

private def onlineLitigationNoFiling : InterpretiveAuthorization :=
  { onlineLitigationWithFiling with
      publication := { publishedOn := 20210616, effectiveOn := 20210801, filingDeadlineOn := 20210716, evidenceKnownOn := none } }

private def onlineLitigationMirrorUnverified : InterpretiveAuthorization :=
  { onlineLitigationWithFiling with
      issuerVerified := .established, textVerified := .undetermined, factsVerified := .undetermined }

/-- Before 2021-08-01 effective date, `authorize` rejects with `.beforeEffective`. -/
theorem online_litigation_before_effective :
    authorize competence onlineLitigationWithFiling 20210731 = .unauthorized .beforeEffective ∧
    effectOf onlineLitigationWithFiling (authorize competence onlineLitigationWithFiling 20210731) = .none := by decide

/-- On 2021-08-01 with timely filing evidence, `authorize` yields `.authorized` and `.binding`. -/
theorem online_litigation_authorized_with_filing :
    authorize competence onlineLitigationWithFiling 20210801 = .authorized ∧
    effectOf onlineLitigationWithFiling (authorize competence onlineLitigationWithFiling 20210801) = .binding := by decide

/-- On 2021-08-01 without filing record, `authorize` yields `.authorizedPendingFiling`. -/
theorem online_litigation_authorized_pending_filing :
    authorize competence onlineLitigationNoFiling 20210801 = .authorizedPendingFiling ∧
    bindingForConclusion competence onlineLitigationNoFiling 20210801 = true := by decide

/-- Mirror-only text lacking official verification fails closed to `.pendingVerification` with `.none` binding. -/
theorem online_litigation_pending_verification :
    authorize competence onlineLitigationMirrorUnverified 20210801 = .pendingVerification ∧
    effectOf onlineLitigationMirrorUnverified (authorize competence onlineLitigationMirrorUnverified 20210801) = .none ∧
    bindingForConclusion competence onlineLitigationMirrorUnverified 20210801 = false := by decide

-- 镜像 `全文.md` 载明 `高检发释字〔2009〕1号`、发布落款 `2009-01-07`（Git `event_date: 2009-01-15`）；
-- 审委会/公报核验字段为受控已核验输入假设，因无备案日期故得出 `.authorizedPendingFiling`。
private def sppSampleAuth : InterpretiveAuthorization :=
  { basis := { kind := .judicialInterpretation, sourceTitle := "最高人民检察院关于公证员出具公证书有重大失实行为如何适用法律问题的批复"
               documentNumber := "高检发释字〔2009〕1号", effectiveDate := some 20090115 }
    issuer := .organization supremeProcuratorateOrgId, matter := .procuratorateApplication
    procedure := { passedJudicialCommittee := true, publishedAsOfficialGazette := true
                   documentNumber := "高检发释字〔2009〕1号", documentNumberIssuer := some supremeProcuratorateOrgId
                   numberMatchesForm := true, formIsRecognized := true }
    publication := { publishedOn := 20090107, effectiveOn := 20090115, filingDeadlineOn := 20090206, evidenceKnownOn := none }
    issuerVerified := .established, textVerified := .established, factsVerified := .established }

/-- SPP judicial interpretation (`高检发释字`) satisfies `procuratorateApplication` authorization rules. -/
theorem spp_valid_authorization :
    authorize competence sppSampleAuth 20261212 = .authorizedPendingFiling ∧
    effectOf sppSampleAuth (authorize competence sppSampleAuth 20261212) = .binding := by decide

private def wrongCarrierAuth : InterpretiveAuthorization :=
  { onlineLitigationWithFiling with basis := { onlineLitigationBasis with kind := .counterfactualOrDraft } }

/-- Non-formal draft/counterfactual carrier is deterministically rejected with `.carrierMismatch`. -/
theorem carrier_mismatch_rejected :
    authorize competence wrongCarrierAuth 20210801 = .unauthorized .carrierMismatch ∧
    effectOf wrongCarrierAuth (authorize competence wrongCarrierAuth 20210801) = .none := by decide

private def wrongDocIssuerAuth : InterpretiveAuthorization :=
  { onlineLitigationWithFiling with procedure := { onlineLitigationProc with documentNumber := "高检发释字〔2021〕1号", documentNumberIssuer := some supremeProcuratorateOrgId } }

/-- Cross-organ document number mismatch fails deterministically with `.documentNumberMismatch`. -/
theorem doc_number_issuer_mismatch_rejected :
    authorize competence wrongDocIssuerAuth 20210801 = .unauthorized .documentNumberMismatch ∧
    effectOf wrongDocIssuerAuth (authorize competence wrongDocIssuerAuth 20210801) = .none := by decide

private def repealedJiAuth : InterpretiveAuthorization :=
  { onlineLitigationWithFiling with basis := { onlineLitigationBasis with endDate := some 20250101 } }

/-- Repealed judicial interpretation queried on/after repeal date yields `.expiredOrRepealed` with `.none`. -/
theorem repealed_ji_rejected :
    authorize competence repealedJiAuth 20250101 = .unauthorized .expiredOrRepealed ∧
    effectOf repealedJiAuth (authorize competence repealedJiAuth 20250101) = .none := by decide

end CnLaw.Generated.JudicialInterpAuthority
