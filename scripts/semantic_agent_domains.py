"""Typed one-variable slices of the benchmark. No mutant IDs, witnesses or answers."""
from dataclasses import dataclass
from itertools import product
import re


NAMESPACES = {
    "constitutional": "CnLaw.Semantics.Legislation.RecordReview",
    "economic": "CnLaw.Semantics.IncomeTax",
    "social": "CnLaw.Semantics.LaborContract",
    "ecology": "CnLaw.Findings.NationalAudit.Ecological",
}

# Keep the grammar small. For each assignment of the other arguments,
# enumerate one whole finite argument or a bounded set of natural numbers.
ENUMS = {
    "Bool": "false true",
    "Instrument": ".law .admin .localRegulation .autonomy .departmentalRule .provincialGovRule "
                  ".otherLocalGovRule .otherNormativeDocument",
    "Applicant": ".stateCouncil .militaryCommission .supervisionCommission .supremeCourt "
                 ".supremeProcuratorate .provincialLevelStanding .otherStateOrgan "
                 ".socialGroup .enterpriseOrInstitution .citizen",
    "Intake": ".requestJointReview .suggestionWorkingBody .suggestionAlsoToCommittee .outsideArt110",
    "ReviewOffice": ".npcCommitteeOrWorkingBody .councilFilingOffice",
    "OpinionRoute": ".directWritten .jointMeetingThenWritten",
    "Submission": ".request .suggestion",
    "RentTier": ".none .tier1500 .tier1100 .tier800",
    "ContractKind": ".openEnded .projectBased .partTime",  # fixedTerm has a separate Nat slice
    "ClayBrickAct": ".produce .sell .use",
    "BioWeaponAct": ".develop .manufacture .acquire .store .possess .use",
}

# The first argument varies in the generated theorem, others give its context.
SIGNATURES = {
    "ordinaryReviewTarget": ("Bool", "Instrument"),
    "requestBody": ("Bool", "Applicant"),
    "intake": ("Intake", "Applicant", "Instrument", "Bool", "Bool", "Bool", "Bool"),
    "proactive": ("Bool", "ReviewOffice", "Instrument", "Bool", "Bool"),
    "writtenOpinion": ("Bool", "Instrument", "Bool", "OpinionRoute", "Bool", "Bool", "Bool"),
    "coordinationComplete": ("Bool", "Submission", "Bool", "Bool", "Bool"),
    "otherRecipientSetsProcedure": ("Bool", "Instrument", "Bool", "Bool", "Bool"),
    "rentDeductionMonthlyFen": ("Nat", "RentTier"),
    "elderlyMonthlyCapFen": ("Nat", "Bool"),
    "circularArt54OverdueRevocation": ("Bool", "ClayBrickAct"),
    "biosecurityArt61Para3AssistBanned": ("Bool", "BioWeaponAct"),
}


@dataclass(frozen=True)
class Slice:
    template: str  # expression with one $ placeholder
    axis: str = "Nat"
    result: str = "Nat"
    unfold: str = ""
    valid: str = ""

    def at(self, value: str) -> str:
        return self.template.replace("$", value)

    def output(self, number: int) -> str:
        if self.result == "Nat":
            return str(number)
        if self.result == "Prop":
            return ("False", "True")[number]
        return ENUMS[self.result].split()[number]

    def observe(self) -> str:
        call = self.at("x")
        if self.result == "Bool":
            return f"({call}).toNat"
        if self.result == "Prop":
            return f"(@decide ({call}) (by unfold {call.split()[0]}; infer_instance)).toNat"
        if self.result == "Nat":
            return call
        branches = " ".join(f"| {v} => {i}" for i, v in enumerate(ENUMS[self.result].split()))
        return f"(match {call} with {branches})"


def slices(name: str) -> list[Slice]:
    if name in SIGNATURES:
        result, axis, *rest = SIGNATURES[name]
        return [Slice(" ".join((name, "$", *args)), axis, result)
                for args in product(*(ENUMS[t].split() for t in rest))]
    if name == "maxProbationMonths":
        return [Slice(name + " (.fixedTerm $)"), Slice(name + " $", "ContractKind")]
    if name == "countedHalfMonths":
        return [Slice(name + " ⟨0, $⟩")]
    if name in ("doubleWagePenaltyMonths", "qinghaiTibetArt56PatchedMinFineFen"):
        return [Slice(name + " $")]
    if name == "grasslandArt69PatchedMaxFineFen":
        return [Slice(name + f" $ {n}") for n in range(4)]
    if name in ("energyArt71FineValid", "wildlifeArt52Para3FineValid", "renewableArt30FineValid"):
        return [Slice(name + f" {n} $", result="Prop") for n in (1, 2, 3, 0)]
    if name == "wildlifeArt52Para3PatchedValid":
        return [Slice(name + f" {a} {b} {c} $", result="Prop")
                for a, b, c in product((1, 2, 0), (2, 5), (1, 2, 0)) if a <= b]
    if name in ("comprehensiveIncomeAmountFen", "comprehensiveTaxableIncomeFen"):
        out = []
        for i in range(4):
            fields = ["0"] * 4
            fields[i] = "$"
            call = name + " ⟨" + ", ".join(fields) + "⟩"
            defs = ""
            if name == "comprehensiveTaxableIncomeFen":
                call += " 0 ⟨[], [], 0, false, 0, 0, .none, 0, false, 0, 0⟩ 0"
                defs = ("comprehensiveIncomeAmountFen, specialAdditionalTotalFen, "
                        "rentDeductionMonthlyFen, elderlyMonthlyCapFen")
            out.append(Slice(call, unfold=defs))
        return out
    if name in ("SpecialAdditionalDeductions.valid", "specialAdditionalTotalFen"):
        out = []
        # Single-field sweeps miss interactions behind guards. Also activate
        # rent vs. loan and dependent vs. monthly amount in both directions.
        defaults = ["[]", "[]", "0", "false", "0", "0", ".none", "0", "false", "0", "0"]
        contexts = [(i, {}) for i in range(len(defaults))] + [
            (7, {6: ".tier1500"}), (5, {6: ".tier1500", 7: "1"}),
            (7, {5: "1", 6: ".tier1500"}), (9, {8: "true", 10: "1"}),
            (10, {9: "1"}), (9, {10: "1"}),
        ]
        for i, context in contexts:
            fields = [context.get(j, v) for j, v in enumerate(defaults)]
            fields[i] = "[⟨$, false⟩]" if i < 2 else "$"
            axis = {3: "Bool", 6: "RentTier", 8: "Bool"}.get(i, "Nat")
            arg = "⟨" + ", ".join(fields) + "⟩"
            if name.endswith(".valid"):
                out.append(Slice(name + " " + arg, axis, "Bool", unfold="elderlyMonthlyCapFen"))
            else:
                defs = "elderlyMonthlyCapFen, rentDeductionMonthlyFen"
                if i < 2:
                    defs += ", ChildDeduction.annualFen"
                out.append(Slice(name + " " + arg, axis, valid="SpecialAdditionalDeductions.valid " + arg,
                                 unfold=defs))
        return out
    raise ValueError(f"No input grammar for {name}")


def points(axis: str, definition: str) -> list[str]:
    if axis != "Nat":
        return ENUMS[axis].split()
    # Include both neighbours even for amounts far outside the small dense prefix.
    literals = re.findall(r"\b[0-9][0-9_]*\b", definition)
    numbers = set(range(41))
    for literal in literals:
        n = int(literal)
        numbers.update((max(n - 1, 0), n, n + 1))
    return list(map(str, sorted(numbers)))


def query(groups: list[Slice], definition: str) -> str:
    """Use evaluation for search only. No evaluated text is treated as Lean code."""
    commands = []
    for group in groups:
        values = ", ".join(points(group.axis, definition))
        expr = group.observe()
        commands.append(f"#eval ([{values}] : List {group.axis}).map (fun x => ({expr} : Nat))")
    return "\n".join(commands)
