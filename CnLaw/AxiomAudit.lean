import CnLaw
import CnLaw.Semantics.Social.LaborInspection.Period

/-!
# CnLaw.AxiomAudit — 全量核心定理公理依赖审计

运行 `lake env lean CnLaw/AxiomAudit.lean` 以确认项目中全部公开定理仅依赖标准逻辑公理
（如 `propext`、`Classical.choice`、`Quot.sound` 等），绝对不包含 `sorryAx` 或自定义公理。
-/

-- Labor Contract Law Art. 35(1) and Labor Dispute Interpretation (I) Art. 43.
#print axioms CnLaw.Semantics.LaborContractChange.sources_exist
#print axioms CnLaw.Semantics.LaborContractChange.writing_iff
#print axioms CnLaw.Semantics.LaborContractChange.pending_iff
#print axioms CnLaw.Semantics.LaborContractChange.unsupported_iff
#print axioms CnLaw.Semantics.LaborContractChange.not_triggered_iff
#print axioms CnLaw.Semantics.LaborContractChange.at_most_one_month
#print axioms CnLaw.Semantics.LaborContractChange.job_change_boundary

-- Prior union notice and pre-suit cure (SPC Interpretation I, Article 47).
#print axioms CnLaw.Semantics.UnionNoticeCure.source_locations_exist
#print axioms CnLaw.Semantics.UnionNoticeCure.timing_pending_iff
#print axioms CnLaw.Semantics.UnionNoticeCure.timing_exception_iff
#print axioms CnLaw.Semantics.UnionNoticeCure.timing_support_iff
#print axioms CnLaw.Semantics.UnionNoticeCure.assessment_iff
#print axioms CnLaw.Semantics.UnionNoticeCure.june_examples

-- 劳动争议调解仲裁法第21条、劳动人事争议仲裁办案规则第8条。
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.eligible_known
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.unclear_only_employer
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.first_accepted_iff
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.first_pending_iff
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.earlier_wins
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.tie_pending
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.unclear_fallback
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.both_available
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.split_priority
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.multi_priority
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.pending_iff
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.jurisdiction_stable
#print axioms CnLaw.Semantics.LaborArbitrationJurisdiction.beijing_shanghai

-- 劳动争议解释（一）第3、4条。
#print axioms CnLaw.Semantics.LaborCourtVenue.provisions_pinned
#print axioms CnLaw.Semantics.LaborCourtVenue.ordinary_venues
#print axioms CnLaw.Semantics.LaborCourtVenue.uncovered
#print axioms CnLaw.Semantics.LaborCourtVenue.same_court
#print axioms CnLaw.Semantics.LaborCourtVenue.unclear_iff
#print axioms CnLaw.Semantics.LaborCourtVenue.one_withdraws
#print axioms CnLaw.Semantics.LaborCourtVenue.earlier_acceptance
#print axioms CnLaw.Semantics.LaborCourtVenue.time_pending_iff
#print axioms CnLaw.Semantics.LaborCourtVenue.swap
#print axioms CnLaw.Semantics.LaborCourtVenue.transfer_only_between_distinct_courts
#print axioms CnLaw.Semantics.LaborCourtVenue.different_stage_priorities

-- Work injury administrative cases, Article 3(1)(1).
#print axioms CnLaw.Semantics.WorkInjuryMultipleEmployers.source_exists
#print axioms CnLaw.Semantics.WorkInjuryMultipleEmployers.responsible_iff
#print axioms CnLaw.Semantics.WorkInjuryMultipleEmployers.pending_iff
#print axioms CnLaw.Semantics.WorkInjuryMultipleEmployers.only_assigned_employer

-- SPC Labor Disputes Interpretation II, Article 3(2).
#print axioms CnLaw.Semantics.LaborAffiliatePayment.source_locations_exist
#print axioms CnLaw.Semantics.LaborAffiliatePayment.scope_iff
#print axioms CnLaw.Semantics.LaborAffiliatePayment.outside_iff
#print axioms CnLaw.Semantics.LaborAffiliatePayment.support_iff
#print axioms CnLaw.Semantics.LaborAffiliatePayment.exception_iff
#print axioms CnLaw.Semantics.LaborAffiliatePayment.pending_iff
#print axioms CnLaw.Semantics.LaborAffiliatePayment.support_without_consent
#print axioms CnLaw.Semantics.LaborAffiliatePayment.wage_consent_boundary

-- SPC Labor Dispute Interpretation (I), Article 14.
#print axioms CnLaw.Semantics.LaborAddedClaim.source_exists
#print axioms CnLaw.Semantics.LaborAddedClaim.outside_scope_iff
#print axioms CnLaw.Semantics.LaborAddedClaim.pending_iff
#print axioms CnLaw.Semantics.LaborAddedClaim.hear_together_iff
#print axioms CnLaw.Semantics.LaborAddedClaim.arbitration_notice_iff

-- 深圳市员工工资支付条例第十三条
#print axioms CnLaw.Semantics.ShenzhenWagePayment.lumpSum_iff
#print axioms CnLaw.Semantics.ShenzhenWagePayment.agreedDate_iff
#print axioms CnLaw.Semantics.ShenzhenWagePayment.unresolved_iff
#print axioms CnLaw.Semantics.ShenzhenWagePayment.meetsLumpSum_iff
#print axioms CnLaw.Semantics.ShenzhenWagePayment.monthlyAndQuarterly

-- 劳务派遣暂行规定第十条第二款
#print axioms CnLaw.Semantics.DispatchDiagnosis.paragraph_in_force
#print axioms CnLaw.Semantics.DispatchDiagnosis.inactive_iff
#print axioms CnLaw.Semantics.DispatchDiagnosis.active_iff
#print axioms CnLaw.Semantics.DispatchDiagnosis.handling_iff
#print axioms CnLaw.Semantics.DispatchDiagnosis.host_missing_iff
#print axioms CnLaw.Semantics.DispatchDiagnosis.host_inaccurate_iff
#print axioms CnLaw.Semantics.DispatchDiagnosis.agency_missing_iff
#print axioms CnLaw.Semantics.DispatchDiagnosis.no_materials
#print axioms CnLaw.Semantics.DispatchDiagnosis.workplace_test_only

-- Labor disputes Interpretation II, Articles 17 and 21.
#print axioms CnLaw.Semantics.ExitHealthCheck.effective_date
#print axioms CnLaw.Semantics.ExitHealthCheck.outside_iff
#print axioms CnLaw.Semantics.ExitHealthCheck.exception_iff
#print axioms CnLaw.Semantics.ExitHealthCheck.support_iff
#print axioms CnLaw.Semantics.ExitHealthCheck.no_attempts
#print axioms CnLaw.Semantics.ExitHealthCheck.late_irrelevant
#print axioms CnLaw.Semantics.ExitHealthCheck.timely_clear
#print axioms CnLaw.Semantics.ExitHealthCheck.timely_refusal
#print axioms CnLaw.Semantics.ExitHealthCheck.other_outcomes
#print axioms CnLaw.Semantics.ExitHealthCheck.crossing_close
#print axioms CnLaw.Semantics.ExitHealthCheck.refusal_then_late_check

-- Five-department Order No. 56 (2026), Arts. 2, 15–17, 23–24.
#print axioms CnLaw.Semantics.OverageInsurance.unchanged_iff
#print axioms CnLaw.Semantics.OverageInsurance.noElection_iff
#print axioms CnLaw.Semantics.OverageInsurance.individual_iff
#print axioms CnLaw.Semantics.OverageInsurance.bothRoutes_iff
#print axioms CnLaw.Semantics.OverageInsurance.outside_iff
#print axioms CnLaw.Semantics.OverageInsurance.duties_iff
#print axioms CnLaw.Semantics.OverageInsurance.effectiveBoundary
#print axioms CnLaw.Semantics.OverageInsurance.mixedBenefits

-- Housing Provident Fund Regulation (2026), Arts. 13, 14 and 39.
#print axioms CnLaw.Semantics.HousingFundOpening.registration_window
#print axioms CnLaw.Semantics.HousingFundOpening.opening_window
#print axioms CnLaw.Semantics.HousingFundOpening.inactive
#print axioms CnLaw.Semantics.HousingFundOpening.invalid_order_iff
#print axioms CnLaw.Semantics.HousingFundOpening.under_order_iff
#print axioms CnLaw.Semantics.HousingFundOpening.fine_iff
#print axioms CnLaw.Semantics.HousingFundOpening.opening_fine_iff
#print axioms CnLaw.Semantics.HousingFundOpening.registration_fine_iff
#print axioms CnLaw.Semantics.HousingFundOpening.order_boundary
#print axioms CnLaw.Semantics.HousingFundOpening.day30_example

-- Social insurance fund reports, MOHRSS Order 49, arts. 7–10 and 20–22.
#print axioms CnLaw.Semantics.FundReportIntake.deficient_iff
#print axioms CnLaw.Semantics.FundReportIntake.peer_first
#print axioms CnLaw.Semantics.FundReportIntake.disputed_route
#print axioms CnLaw.Semantics.FundReportIntake.refusal_iff
#print axioms CnLaw.Semantics.FundReportIntake.transfer_iff
#print axioms CnLaw.Semantics.FundReportIntake.overlap_iff
#print axioms CnLaw.Semantics.FundReportIntake.accepted_iff
#print axioms CnLaw.Semantics.FundReportIntake.no_date_iff
#print axioms CnLaw.Semantics.FundReportIntake.closed_repeat
#print axioms CnLaw.Semantics.FundReportIntake.pending_repeat
#print axioms CnLaw.Semantics.FundReportIntake.destination_iff
#print axioms CnLaw.Semantics.FundReportIntake.decision_iff
#print axioms CnLaw.Semantics.FundReportIntake.not_assessed_iff
#print axioms CnLaw.Semantics.FundReportIntake.overdue_iff
#print axioms CnLaw.Semantics.FundReportIntake.five_day_limits
#print axioms CnLaw.Semantics.FundReportIntake.dispute_late_iff
#print axioms CnLaw.Semantics.FundReportIntake.remaining_iff
#print axioms CnLaw.Semantics.FundReportIntake.late_notice_iff
#print axioms CnLaw.Semantics.FundReportIntake.pension_boundaries

-- Civil Code, Arts. 551–552, with Arts. 518, 520 and 697.
#print axioms CnLaw.Semantics.DebtAssumption.sources_exist
#print axioms CnLaw.Semantics.DebtAssumption.invalid_iff
#print axioms CnLaw.Semantics.DebtAssumption.transfer_effect
#print axioms CnLaw.Semantics.DebtAssumption.agreement_without_notice
#print axioms CnLaw.Semantics.DebtAssumption.join_effect
#print axioms CnLaw.Semantics.DebtAssumption.silence_contrast
#print axioms CnLaw.Semantics.DebtAssumption.payment_accepted_iff
#print axioms CnLaw.Semantics.DebtAssumption.shared_discharge
#print axioms CnLaw.Semantics.DebtAssumption.surety_tracks_original
#print axioms CnLaw.Semantics.DebtAssumption.ten_wan_four_wan

-- Enterprise Bankruptcy Law, Articles 118 and 119.
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.collectible_iff
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.pending_iff
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.hold_iff
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.changed_status
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.closure_irrelevant
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.notice_irrelevant
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.transfer_iff
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.exhausted
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.release_then_stop
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.single_transfer
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.conservation
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.able_but_uncollected
#print axioms CnLaw.Semantics.Bankruptcy.Deposit.two_deposits

-- Company Law, Article 227: capital increases.
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.source_locations_exist
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.outside_iff
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.empty_roster
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.limited_iff
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.agreement_iff
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.new_share_sources
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.unpaid_invariant
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.quotas_conserved
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.individual_quota
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.equal_subscriptions
#print axioms CnLaw.Semantics.CompanyCapitalIncrease.fractional_fen

-- Company Law, Articles 61–63 (LLC extraordinary meetings).
#print axioms CnLaw.Semantics.CompanyMeeting.provisions_live
#print axioms CnLaw.Semantics.CompanyMeeting.rejected_iff
#print axioms CnLaw.Semantics.CompanyMeeting.triggered_iff
#print axioms CnLaw.Semantics.CompanyMeeting.untriggered_iff
#print axioms CnLaw.Semantics.CompanyMeeting.chair_iff
#print axioms CnLaw.Semantics.CompanyMeeting.vice_iff
#print axioms CnLaw.Semantics.CompanyMeeting.elected_iff
#print axioms CnLaw.Semantics.CompanyMeeting.pending_iff
#print axioms CnLaw.Semantics.CompanyMeeting.supervisors_iff
#print axioms CnLaw.Semantics.CompanyMeeting.self_iff
#print axioms CnLaw.Semantics.CompanyMeeting.below_iff
#print axioms CnLaw.Semantics.CompanyMeeting.proposal_independent
#print axioms CnLaw.Semantics.CompanyMeeting.directors_only
#print axioms CnLaw.Semantics.CompanyMeeting.candidate_minimum
#print axioms CnLaw.Semantics.CompanyMeeting.meeting_examples

-- Personal Information Protection Law, Article 47.
#print axioms CnLaw.Semantics.PersonalInfoDeletion.source_locations
#print axioms CnLaw.Semantics.PersonalInfoDeletion.alreadyDeleted_iff
#print axioms CnLaw.Semantics.PersonalInfoDeletion.noGround_iff
#print axioms CnLaw.Semantics.PersonalInfoDeletion.request_iff
#print axioms CnLaw.Semantics.PersonalInfoDeletion.restricted_iff
#print axioms CnLaw.Semantics.PersonalInfoDeletion.proactive_iff
#print axioms CnLaw.Semantics.PersonalInfoDeletion.stop_iff
#print axioms CnLaw.Semantics.PersonalInfoDeletion.release_iff
#print axioms CnLaw.Semantics.PersonalInfoDeletion.restriction_persists
#print axioms CnLaw.Semantics.PersonalInfoDeletion.withdrawal_boundary

-- 工程建设领域农民工工资保证金规定，第15、17条
#print axioms CnLaw.Semantics.WageBankGuarantee.none_iff
#print axioms CnLaw.Semantics.WageBankGuarantee.repair_iff
#print axioms CnLaw.Semantics.WageBankGuarantee.meets_iff
#print axioms CnLaw.Semantics.WageBankGuarantee.exact_minimum
#print axioms CnLaw.Semantics.WageBankGuarantee.one_fen_short
#print axioms CnLaw.Semantics.WageBankGuarantee.short_contract
#print axioms CnLaw.Semantics.WageBankGuarantee.long_contract
#print axioms CnLaw.Semantics.WageBankGuarantee.one_month_short
#print axioms CnLaw.Semantics.WageBankGuarantee.zero_offer

-- Shenzhen employee wage payment regulation, Article 28
#print axioms CnLaw.Semantics.ShenzhenStoppage.none_iff
#print axioms CnLaw.Semantics.ShenzhenStoppage.normal_iff
#print axioms CnLaw.Semantics.ShenzhenStoppage.after_limit
#print axioms CnLaw.Semantics.ShenzhenStoppage.allowance_iff
#print axioms CnLaw.Semantics.ShenzhenStoppage.floor_none_iff
#print axioms CnLaw.Semantics.ShenzhenStoppage.floor_exact
#print axioms CnLaw.Semantics.ShenzhenStoppage.payment_iff

-- Shanghai long-term care insurance pilot, arts. 14–19 and 26.
#print axioms CnLaw.Semantics.ShanghaiCarePayment.grade_ranges
#print axioms CnLaw.Semantics.ShanghaiCarePayment.version_iff
#print axioms CnLaw.Semantics.ShanghaiCarePayment.none_iff
#print axioms CnLaw.Semantics.ShanghaiCarePayment.exclusions_zero
#print axioms CnLaw.Semantics.ShanghaiCarePayment.covered_amount
#print axioms CnLaw.Semantics.ShanghaiCarePayment.zero_iff
#print axioms CnLaw.Semantics.ShanghaiCarePayment.positive_iff
#print axioms CnLaw.Semantics.ShanghaiCarePayment.one_fen
#print axioms CnLaw.Semantics.ShanghaiCarePayment.split_exact
#print axioms CnLaw.Semantics.ShanghaiCarePayment.four_to_five

-- Public institution discipline, Articles 2 and 5–7.
#print axioms CnLaw.Semantics.InstitutionDiscipline.term_lengths
#print axioms CnLaw.Semantics.InstitutionDiscipline.management_route
#print axioms CnLaw.Semantics.InstitutionDiscipline.dismissal_ends
#print axioms CnLaw.Semantics.InstitutionDiscipline.warning_effect
#print axioms CnLaw.Semantics.InstitutionDiscipline.comments_only_iff
#print axioms CnLaw.Semantics.InstitutionDiscipline.barred_iff
#print axioms CnLaw.Semantics.InstitutionDiscipline.pending_iff
#print axioms CnLaw.Semantics.InstitutionDiscipline.decision_day
#print axioms CnLaw.Semantics.InstitutionDiscipline.next_year_demerit
#print axioms CnLaw.Semantics.InstitutionDiscipline.december_example

-- Enterprise Bankruptcy Law, arts. 45, 48 and 56.
#print axioms CnLaw.Semantics.SupplementaryFiling.filing_iff
#print axioms CnLaw.Semantics.SupplementaryFiling.excluded_iff
#print axioms CnLaw.Semantics.SupplementaryFiling.invalid_confirmation_iff
#print axioms CnLaw.Semantics.SupplementaryFiling.settlement_blocked_iff
#print axioms CnLaw.Semantics.SupplementaryFiling.history_isolated
#print axioms CnLaw.Semantics.SupplementaryFiling.empty_basis
#print axioms CnLaw.Semantics.SupplementaryFiling.one_fen_iff
#print axioms CnLaw.Semantics.SupplementaryFiling.next_bounded
#print axioms CnLaw.Semantics.SupplementaryFiling.settlement_effect
#print axioms CnLaw.Semantics.SupplementaryFiling.confirmed_only
#print axioms CnLaw.Semantics.SupplementaryFiling.two_rounds

-- E-Commerce Law, Article 38
#print axioms CnLaw.Semantics.ECommercePlatform.excluded_iff
#print axioms CnLaw.Semantics.ECommercePlatform.joint_iff
#print axioms CnLaw.Semantics.ECommercePlatform.corresponding_iff
#print axioms CnLaw.Semantics.ECommercePlatform.measures_preserve_second
#print axioms CnLaw.Semantics.ECommercePlatform.second_only_iff
#print axioms CnLaw.Semantics.ECommercePlatform.independent

-- Social Insurance Administration Regulations, Article 46
#print axioms CnLaw.Semantics.PensionOverpaymentRecovery.source_article
#print axioms CnLaw.Semantics.PensionOverpaymentRecovery.post_rejected_iff
#print axioms CnLaw.Semantics.PensionOverpaymentRecovery.reconcile_accounting
#print axioms CnLaw.Semantics.PensionOverpaymentRecovery.missing_facts_pending
#print axioms CnLaw.Semantics.PensionOverpaymentRecovery.incomplete_entry_pending
#print axioms CnLaw.Semantics.PensionOverpaymentRecovery.post_balance_boundary
#print axioms CnLaw.Semantics.PensionOverpaymentRecovery.zero_balance_blocks_post
#print axioms CnLaw.Semantics.PensionOverpaymentRecovery.updated_balance_examples

-- Personal pension tax preferences, first numbered section.
#print axioms CnLaw.Semantics.PersonalPensionTax.source_location
#print axioms CnLaw.Semantics.PersonalPensionTax.contribution_pending_iff
#print axioms CnLaw.Semantics.PersonalPensionTax.contribution_at_or_below_limit
#print axioms CnLaw.Semantics.PersonalPensionTax.contribution_at_or_above_limit
#print axioms CnLaw.Semantics.PersonalPensionTax.contribution_boundaries
#print axioms CnLaw.Semantics.PersonalPensionTax.withdrawal_pending_iff
#print axioms CnLaw.Semantics.PersonalPensionTax.withdrawal_separate
#print axioms CnLaw.Semantics.PersonalPensionTax.withdrawal_zero_and_one_fen
#print axioms CnLaw.Semantics.PersonalPensionTax.acceptance_example

-- Labor Contract Law, Article 41(1): economic layoff headcount and procedure.
#print axioms CnLaw.Semantics.EconomicLayoff.source_locations_exist
#print axioms CnLaw.Semantics.EconomicLayoff.threshold_pending_iff
#print axioms CnLaw.Semantics.EconomicLayoff.threshold_met_iff
#print axioms CnLaw.Semantics.EconomicLayoff.threshold_below_iff
#print axioms CnLaw.Semantics.EconomicLayoff.count_boundaries
#print axioms CnLaw.Semantics.EconomicLayoff.exact_tenth_boundary
#print axioms CnLaw.Semantics.EconomicLayoff.procedure_pending_iff
#print axioms CnLaw.Semantics.EconomicLayoff.procedure_met_iff
#print axioms CnLaw.Semantics.EconomicLayoff.procedure_unmet_iff
#print axioms CnLaw.Semantics.EconomicLayoff.disclosure_day_boundary
#print axioms CnLaw.Semantics.EconomicLayoff.assessment_pending_iff
#print axioms CnLaw.Semantics.EconomicLayoff.assessment_below_iff
#print axioms CnLaw.Semantics.EconomicLayoff.assessment_no_ground_iff
#print axioms CnLaw.Semantics.EconomicLayoff.procedure_required_iff
#print axioms CnLaw.Semantics.EconomicLayoff.acceptance_examples

-- Small low-profit enterprise income tax.
#print axioms CnLaw.Semantics.SmallLowProfitCIT.unavailable_iff
#print axioms CnLaw.Semantics.SmallLowProfitCIT.discounted
#print axioms CnLaw.Semantics.SmallLowProfitCIT.standard
#print axioms CnLaw.Semantics.SmallLowProfitCIT.one_yuan_boundary
#print axioms CnLaw.Semantics.SmallLowProfitCIT.exact_average_boundaries
#print axioms CnLaw.Semantics.SmallLowProfitCIT.year_endpoints
#print axioms CnLaw.Semantics.SmallLowProfitCIT.post_threshold_residual_lower_iff

#print axioms CnLaw.Generated.heat_prevention_measures_numbering_ok
#print axioms CnLaw.Generated.heat_prevention_measures_increasing_ok
#print axioms CnLaw.Generated.legislation_law_numbering_ok
#print axioms CnLaw.Generated.legislation_law_increasing_ok

#print axioms CnLaw.Generated.road_traffic_safety_law_numbering_ok
#print axioms CnLaw.Generated.road_traffic_safety_law_increasing_ok
#print axioms CnLaw.Generated.road_traffic_safety_law_impl_numbering_ok
#print axioms CnLaw.Generated.road_traffic_safety_law_impl_increasing_ok

-- 2023 Legislation Law: authority, structure, applicability and statutory referrals.
#print axioms CnLaw.Semantics.Legislation.trial_outcomes
#print axioms CnLaw.Semantics.Legislation.npc_partial_amendment
#print axioms CnLaw.Semantics.Legislation.no_redelegation
#print axioms CnLaw.Semantics.Legislation.law_ends_authorization
#print axioms CnLaw.Semantics.Legislation.clearance_required
#print axioms CnLaw.Semantics.Legislation.excluded_matters
#print axioms CnLaw.Semantics.Legislation.five_year_default
#print axioms CnLaw.Semantics.Legislation.report_boundary
#print axioms CnLaw.Semantics.Legislation.temporary_authority_ends
#print axioms CnLaw.Semantics.Legislation.publication_and_structure
#print axioms CnLaw.Semantics.Legislation.tax_delegation_examples
#print axioms CnLaw.Semantics.Legislation.local_rank_needs_territory
#print axioms CnLaw.Semantics.Legislation.equal_rule_ranks
#print axioms CnLaw.Semantics.Legislation.outside_variation_territory
#print axioms CnLaw.Semantics.Legislation.aligned_preferences
#print axioms CnLaw.Semantics.Legislation.different_issuer_no_art103_choice
#print axioms CnLaw.Semantics.Legislation.conflicting_preferences
#print axioms CnLaw.Semantics.Legislation.favorable_retroactivity
#print axioms CnLaw.Semantics.Legislation.referral_requires_evidence
#print axioms CnLaw.Semantics.Legislation.department_local_routes

-- Annual tax base for domestic resident enterprises.
#print axioms CnLaw.Semantics.DomesticAnnualTaxBase.out_of_scope_iff
#print axioms CnLaw.Semantics.DomesticAnnualTaxBase.row_identities
#print axioms CnLaw.Semantics.DomesticAnnualTaxBase.row28_zero_iff
#print axioms CnLaw.Semantics.DomesticAnnualTaxBase.nonnegative_residual_exact
#print axioms CnLaw.Semantics.DomesticAnnualTaxBase.deductions_cannot_raise_taxable
#print axioms CnLaw.Semantics.DomesticAnnualTaxBase.profit_to_tax_base_example
#print axioms CnLaw.Semantics.DomesticAnnualTaxBase.loss_is_preserved_before_floor

-- Company capital, repurchases, class meetings and reorganization approval.
#print axioms CnLaw.Semantics.CompanyLaw.missing_class_ballot
#print axioms CnLaw.Semantics.CompanyLaw.capital_reduction_all_classes
#print axioms CnLaw.Semantics.CompanyLaw.one_class_agrees
#print axioms CnLaw.Semantics.CompanyLaw.two_class_one_vote_short
#print axioms CnLaw.Semantics.CompanyLaw.resolution_routes
#print axioms CnLaw.Semantics.CompanyLaw.Assistance.board_iff
#print axioms CnLaw.Semantics.CompanyLaw.Assistance.ready_iff
#print axioms CnLaw.Semantics.CompanyLaw.Assistance.check_iff
#print axioms CnLaw.Semantics.CompanyLaw.Assistance.installments_iff
#print axioms CnLaw.Semantics.CompanyLaw.Assistance.invalid_opening
#print axioms CnLaw.Semantics.CompanyLaw.Assistance.zero_grant
#print axioms CnLaw.Semantics.CompanyLaw.Assistance.last_fen
#print axioms CnLaw.Semantics.CompanyLaw.Assistance.seven_directors
#print axioms CnLaw.Semantics.CompanyLaw.board_two_thresholds
#print axioms CnLaw.Semantics.CompanyLaw.board_attendance_and_vote_boundaries
#print axioms CnLaw.Semantics.CompanyLaw.value_protection_ground
#print axioms CnLaw.Semantics.CompanyLaw.aggregate_tenth_boundary
#print axioms CnLaw.Semantics.CompanyLaw.disposal_deadline_boundary
#print axioms CnLaw.Semantics.CompanyLaw.listed_market_requirements
#print axioms CnLaw.Semantics.CompanyLaw.shareholder_resolution_for_reduction
#print axioms CnLaw.Semantics.CompanyLaw.listed_repurchase_examples
#print axioms CnLaw.Semantics.CompanyLaw.llc_adjustment_iff
#print axioms CnLaw.Semantics.CompanyLaw.special_consent_requires_all
#print axioms CnLaw.Semantics.CompanyLaw.transition_cutoffs
#print axioms CnLaw.Semantics.CompanyLaw.performance_cutoffs
#print axioms CnLaw.Semantics.CompanyLaw.subscription_cutoff
#print axioms CnLaw.Semantics.CompanyLaw.review_thresholds_and_finding
#print axioms CnLaw.Semantics.BankruptcyInterest.no_valuation_iff
#print axioms CnLaw.Semantics.BankruptcyInterest.excluded
#print axioms CnLaw.Semantics.BankruptcyInterest.day_increment
#print axioms CnLaw.Semantics.BankruptcyInterest.principal_only
#print axioms CnLaw.Semantics.BankruptcyInterest.valuation
#print axioms CnLaw.Semantics.BankruptcyInterest.maturity
#print axioms CnLaw.Semantics.BankruptcyInterest.delay_invariant
#print axioms CnLaw.Semantics.BankruptcyInterest.acceptance_shift
#print axioms CnLaw.Semantics.BankruptcyInterest.twenty_days
#print axioms CnLaw.Semantics.InsolvencySetoff.after_acceptance_bars
#print axioms CnLaw.Semantics.InsolvencySetoff.statutory_cause_exception
#print axioms CnLaw.Semantics.InsolvencySetoff.older_cause_exception
#print axioms CnLaw.Semantics.InsolvencySetoff.timing_changes_eligibility
#print axioms CnLaw.Semantics.InsolvencySetoff.known_recent_cause_example
#print axioms CnLaw.Semantics.InsolvencySetoff.initiator_benefit
#print axioms CnLaw.Semantics.InsolvencySetoff.no_ordinary_ground
#print axioms CnLaw.Semantics.InsolvencySetoff.dismissal_dates_back
#print axioms CnLaw.Semantics.InsolvencySetoff.barred_claim_cannot_take_effect
#print axioms CnLaw.Semantics.InsolvencySetoff.administrator_has_separate_procedure
#print axioms CnLaw.Semantics.InsolvencySetoff.filing_boundary
#print axioms CnLaw.Semantics.InsolvencySetoff.month_end_example

#print axioms CnLaw.Semantics.BankruptcyContracts.both_paragraphs
#print axioms CnLaw.Semantics.BankruptcyContracts.outside_iff
#print axioms CnLaw.Semantics.BankruptcyContracts.invalid_cutoff
#print axioms CnLaw.Semantics.BankruptcyContracts.missed_iff
#print axioms CnLaw.Semantics.BankruptcyContracts.lapse_iff
#print axioms CnLaw.Semantics.BankruptcyContracts.lapse_persists
#print axioms CnLaw.Semantics.BankruptcyContracts.no_demand
#print axioms CnLaw.Semantics.BankruptcyContracts.first_expiry
#print axioms CnLaw.Semantics.BankruptcyContracts.day_29_to_30
#print axioms CnLaw.Semantics.BankruptcyContracts.express_termination_iff
#print axioms CnLaw.Semantics.BankruptcyContracts.security_iff
#print axioms CnLaw.Semantics.BankruptcyContracts.late_act
#print axioms CnLaw.Semantics.BankruptcyContracts.timely_performance

#print axioms CnLaw.Semantics.Bankruptcy.investor_alternatives
#print axioms CnLaw.Semantics.Bankruptcy.substantive_conditions_iff
#print axioms CnLaw.Semantics.Bankruptcy.failed_condition_decisive
#print axioms CnLaw.Semantics.Bankruptcy.six_conditions_necessary_and_sufficient
#print axioms CnLaw.Semantics.Bankruptcy.infeasible_blocks_cramdown
#print axioms CnLaw.Semantics.Bankruptcy.may_apply_requires_all_six
#print axioms CnLaw.Semantics.Bankruptcy.outsiders_cannot_apply
#print axioms CnLaw.Semantics.Bankruptcy.court_positive_review
#print axioms CnLaw.Semantics.Bankruptcy.reviewed_approval_requires_six
#print axioms CnLaw.Semantics.Bankruptcy.individual_floor_cannot_be_offset
#print axioms CnLaw.Semantics.Bankruptcy.reorganization_route_examples

-- Kernel invariants
#print axioms CnLaw.NormLevel.outranks_irrefl
#print axioms CnLaw.NormLevel.outranks_trans
#print axioms CnLaw.Sec.live_has
#print axioms CnLaw.nth_mem
#print axioms CnLaw.Loc.valid_has
#print axioms CnLaw.Loc.inForce_live
#print axioms CnLaw.Ref.ok_sound
#print axioms CnLaw.ArticleId.followedBy_before
#print axioms CnLaw.allRefsOk_sound
#print axioms CnLaw.allRefsOk_append
#print axioms CnLaw.articlesContiguousFrom_go_append
#print axioms CnLaw.articlesContiguousFrom_append
#print axioms CnLaw.articlesStrictlyIncreasing_of_numbering_ok

-- Generated skeleton & citation proofs
#print axioms CnLaw.Generated.labor_law_numbering_ok
#print axioms CnLaw.Generated.labor_law_increasing_ok
#print axioms CnLaw.Generated.work_time_wage_conversion_2025_numbering_ok
#print axioms CnLaw.Generated.work_time_wage_conversion_2025_increasing_ok
#print axioms CnLaw.Generated.labor_contract_law_numbering_ok
#print axioms CnLaw.Generated.labor_contract_law_increasing_ok
#print axioms CnLaw.Generated.labor_contract_law_impl_numbering_ok
#print axioms CnLaw.Generated.labor_contract_law_impl_increasing_ok
#print axioms CnLaw.Generated.collective_contract_rules_numbering_ok
#print axioms CnLaw.Generated.collective_contract_rules_increasing_ok
#print axioms CnLaw.Generated.labor_dispatch_interim_rules_numbering_ok
#print axioms CnLaw.Generated.labor_dispatch_interim_rules_increasing_ok
#print axioms CnLaw.Generated.annual_leave_regulation_numbering_ok
#print axioms CnLaw.Generated.annual_leave_regulation_increasing_ok
#print axioms CnLaw.Generated.annual_leave_measures_numbering_ok
#print axioms CnLaw.Generated.annual_leave_measures_increasing_ok
#print axioms CnLaw.Generated.pension_transfer_measures_numbering_ok
#print axioms CnLaw.Generated.pension_transfer_measures_increasing_ok
#print axioms CnLaw.Generated.pension_transfer_opinions_numbering_ok
#print axioms CnLaw.Generated.pension_transfer_opinions_increasing_ok

#print axioms CnLaw.Semantics.PensionBenefitLocation.placement_at_household
#print axioms CnLaw.Semantics.PensionBenefitLocation.placement_for_approved_transfer
#print axioms CnLaw.Semantics.PensionBenefitLocation.placement_retains_iff
#print axioms CnLaw.Semantics.PensionBenefitLocation.placement_age_boundary
#print axioms CnLaw.Semantics.PensionBenefitLocation.temporary_keeps_original
#print axioms CnLaw.Semantics.PensionBenefitLocation.transfer_moves_relationship
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolve_none_iff
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolve_household
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolve_current
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolve_former_iff
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolve_fallback_iff
#print axioms CnLaw.Semantics.PensionBenefitLocation.current_119_120
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolve_empty_history
#print axioms CnLaw.Semantics.PensionBenefitLocation.abc_chooses_b_then_c
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolveBenefit_ordinary
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolveBenefit_temporaryOnly
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolveBenefit_unverified_relationship
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolveBenefit_missing_eligibility_household
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolveBenefit_unconfirmed_eligibility
#print axioms CnLaw.Semantics.PensionBenefitLocation.resolveBenefit_ignores_filing_household
#print axioms CnLaw.Semantics.PensionBenefitLocation.temporaryOnlyExample_chooses_h
#print axioms CnLaw.Semantics.PensionBenefitLocation.movedHouseholdExample_chooses_b
#print axioms CnLaw.Generated.income_tax_law_numbering_ok
#print axioms CnLaw.Generated.income_tax_law_increasing_ok
#print axioms CnLaw.Generated.income_tax_impl_numbering_ok
#print axioms CnLaw.Generated.income_tax_impl_increasing_ok
#print axioms CnLaw.Generated.civil_code_contracts_numbering_ok
#print axioms CnLaw.Generated.civil_code_contracts_increasing_ok
#print axioms CnLaw.Generated.civil_code_property_numbering_ok
#print axioms CnLaw.Generated.civil_code_property_increasing_ok
#print axioms CnLaw.Generated.civil_code_succession_numbering_ok
#print axioms CnLaw.Generated.civil_code_succession_increasing_ok
#print axioms CnLaw.Generated.civil_code_succession_interp1_numbering_ok
#print axioms CnLaw.Generated.civil_code_succession_interp1_increasing_ok
#print axioms CnLaw.Generated.enterprise_bankruptcy_law_numbering_ok
#print axioms CnLaw.Generated.enterprise_bankruptcy_law_increasing_ok
#print axioms CnLaw.Generated.company_law_numbering_ok
#print axioms CnLaw.Generated.company_law_increasing_ok
#print axioms CnLaw.Generated.criminal_law_general_numbering_ok
#print axioms CnLaw.Generated.criminal_law_general_increasing_ok
#print axioms CnLaw.Generated.labor_dispute_interp1_numbering_ok
#print axioms CnLaw.Generated.labor_dispute_interp1_increasing_ok
#print axioms CnLaw.Generated.labor_dispute_interp2_numbering_ok
#print axioms CnLaw.Generated.labor_dispute_interp2_increasing_ok
#print axioms CnLaw.Generated.labor_arbitration_law_numbering_ok
#print axioms CnLaw.Generated.labor_arbitration_law_increasing_ok
#print axioms CnLaw.Generated.labor_arbitration_case_rules_numbering_ok
#print axioms CnLaw.Generated.labor_arbitration_case_rules_increasing_ok
#print axioms CnLaw.Generated.public_institution_absence_numbering_ok
#print axioms CnLaw.Generated.public_institution_absence_increasing_ok
#print axioms CnLaw.Semantics.PublicInstitutionAbsence.consecutive_iff
#print axioms CnLaw.Semantics.PublicInstitutionAbsence.cumulative_iff
#print axioms CnLaw.Semantics.PublicInstitutionAbsence.met_iff
#print axioms CnLaw.Semantics.PublicInstitutionAbsence.unmet_iff
#print axioms CnLaw.Semantics.PublicInstitutionAbsence.fromRuns_consecutive_iff
#print axioms CnLaw.Semantics.PublicInstitutionAbsence.fromRuns_cumulative_iff
#print axioms CnLaw.Semantics.PublicInstitutionAbsence.two_short_runs
#print axioms CnLaw.Semantics.PublicInstitutionAbsence.separate_extra_day
#print axioms CnLaw.Generated.public_institution_service_reply_numbering_ok
#print axioms CnLaw.Generated.public_institution_service_reply_increasing_ok
#print axioms CnLaw.Generated.trade_union_law_interp_numbering_ok
#print axioms CnLaw.Generated.trade_union_law_interp_increasing_ok
#print axioms CnLaw.Generated.work_injury_admin_interp_numbering_ok
#print axioms CnLaw.Generated.work_injury_admin_interp_increasing_ok
#print axioms CnLaw.Generated.work_injury_regulation_articles_26_28_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_articles_26_28_increasing_ok
#print axioms CnLaw.Generated.labor_inspection_regulation_article_20_numbering_ok
#print axioms CnLaw.Generated.labor_inspection_regulation_article_20_increasing_ok
#print axioms CnLaw.Generated.social_insurance_handling_article_26_numbering_ok
#print axioms CnLaw.Generated.social_insurance_handling_article_26_increasing_ok
#print axioms CnLaw.Generated.social_insurance_handling_article_20_numbering_ok
#print axioms CnLaw.Generated.social_insurance_handling_article_20_increasing_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_17_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_17_increasing_ok
#print axioms CnLaw.Generated.public_institution_personnel_interp_numbering_ok
#print axioms CnLaw.Generated.public_institution_personnel_interp_increasing_ok
#print axioms CnLaw.Generated.civil_code_time_effect_numbering_ok
#print axioms CnLaw.Generated.civil_code_time_effect_increasing_ok
#print axioms CnLaw.Generated.civil_code_general_interp_numbering_ok
#print axioms CnLaw.Generated.civil_code_general_interp_increasing_ok
#print axioms CnLaw.Generated.civil_code_property_interp1_numbering_ok
#print axioms CnLaw.Generated.civil_code_property_interp1_increasing_ok
#print axioms CnLaw.Generated.civil_code_security_interp_numbering_ok
#print axioms CnLaw.Generated.civil_code_security_interp_increasing_ok
#print axioms CnLaw.Generated.civil_code_contract_general_interp_numbering_ok
#print axioms CnLaw.Generated.civil_code_contract_general_interp_increasing_ok
#print axioms CnLaw.Generated.civil_code_family_interp2_numbering_ok
#print axioms CnLaw.Generated.civil_code_family_interp2_increasing_ok
#print axioms CnLaw.Generated.civil_code_family_interp1_numbering_ok
#print axioms CnLaw.Generated.civil_code_family_interp1_increasing_ok
#print axioms CnLaw.Generated.civil_code_tort_interp1_numbering_ok
#print axioms CnLaw.Generated.civil_code_tort_interp1_increasing_ok
#print axioms CnLaw.Generated.civil_criminal_overlap_numbering_ok
#print axioms CnLaw.Generated.civil_criminal_overlap_increasing_ok
#print axioms CnLaw.Generated.ecological_tort_interp_numbering_ok
#print axioms CnLaw.Generated.ecological_tort_interp_increasing_ok
#print axioms CnLaw.Generated.ecological_punitive_interp_numbering_ok
#print axioms CnLaw.Generated.ecological_punitive_interp_increasing_ok
#print axioms CnLaw.Generated.construction_contract_interp2_numbering_ok
#print axioms CnLaw.Generated.construction_contract_interp2_increasing_ok
#print axioms CnLaw.Generated.traffic_accident_interp2_numbering_ok
#print axioms CnLaw.Generated.traffic_accident_interp2_increasing_ok
#print axioms CnLaw.Generated.ip_punitive_interp_numbering_ok
#print axioms CnLaw.Generated.ip_punitive_interp_increasing_ok
#print axioms CnLaw.Generated.mineral_resources_interp_numbering_ok
#print axioms CnLaw.Generated.mineral_resources_interp_increasing_ok
#print axioms CnLaw.Generated.bride_price_rules_numbering_ok
#print axioms CnLaw.Generated.bride_price_rules_increasing_ok
#print axioms CnLaw.Generated.personal_injury_interp_numbering_ok
#print axioms CnLaw.Generated.personal_injury_interp_increasing_ok
#print axioms CnLaw.Generated.online_consumer_interp1_numbering_ok
#print axioms CnLaw.Generated.online_consumer_interp1_increasing_ok
#print axioms CnLaw.Generated.facial_recognition_rules_numbering_ok
#print axioms CnLaw.Generated.facial_recognition_rules_increasing_ok
#print axioms CnLaw.Generated.construction_contract_interp1_numbering_ok
#print axioms CnLaw.Generated.construction_contract_interp1_increasing_ok
#print axioms CnLaw.Generated.civil_limitation_interp_numbering_ok
#print axioms CnLaw.Generated.civil_limitation_interp_increasing_ok
#print axioms CnLaw.Generated.sale_contract_interp_numbering_ok
#print axioms CnLaw.Generated.sale_contract_interp_increasing_ok
#print axioms CnLaw.Generated.private_lending_interp_numbering_ok
#print axioms CnLaw.Generated.private_lending_interp_increasing_ok
#print axioms CnLaw.Generated.condominium_ownership_interp_numbering_ok
#print axioms CnLaw.Generated.condominium_ownership_interp_increasing_ok
#print axioms CnLaw.Generated.property_service_interp_numbering_ok
#print axioms CnLaw.Generated.property_service_interp_increasing_ok
#print axioms CnLaw.Generated.traffic_accident_interp1_numbering_ok
#print axioms CnLaw.Generated.traffic_accident_interp1_increasing_ok
#print axioms CnLaw.Generated.beneficial_ownership_measures_numbering_ok
#print axioms CnLaw.Generated.beneficial_ownership_measures_increasing_ok
#print axioms CnLaw.Generated.bankruptcy_interp2_numbering_ok
#print axioms CnLaw.Generated.bankruptcy_interp2_increasing_ok
#print axioms CnLaw.Generated.bankruptcy_pending_cases_numbering_ok
#print axioms CnLaw.Generated.bankruptcy_pending_cases_increasing_ok
#print axioms CnLaw.Generated.all_historical_refs_locate
#print axioms CnLaw.Generated.all_historical_refs_sound
#print axioms CnLaw.Generated.all_resolved_refs_ok
#print axioms CnLaw.Generated.all_resolved_refs_sound
#print axioms CnLaw.Generated.labor_hierarchy_ok
#print axioms CnLaw.Generated.labor_interp1_hierarchy_ok
#print axioms CnLaw.Generated.labor_interp2_hierarchy_ok
#print axioms CnLaw.Generated.tax_hierarchy_ok
#print axioms CnLaw.Generated.succession_hierarchy_ok

-- Flexible delayed retirement: official corpus and separate termination and pension events.
#print axioms CnLaw.Semantics.DelayedRetirementTermination.resolve_none_iff
#print axioms CnLaw.Semantics.DelayedRetirementTermination.delay_length_boundary
#print axioms CnLaw.Semantics.DelayedRetirementTermination.outside_date_window_rejected
#print axioms CnLaw.Semantics.DelayedRetirementTermination.unilateral_proposals_do_not_change
#print axioms CnLaw.Semantics.DelayedRetirementTermination.mutual_end_iff
#print axioms CnLaw.Semantics.DelayedRetirementTermination.resolved_months_bounded
#print axioms CnLaw.Semantics.DelayedRetirementTermination.pension_start_iff
#print axioms CnLaw.Semantics.DelayedRetirementTermination.pension_unscheduled_iff
#print axioms CnLaw.Semantics.DelayedRetirementTermination.pension_ground_iff
#print axioms CnLaw.Semantics.DelayedRetirementTermination.terminated_iff_end_reached
#print axioms CnLaw.Semantics.DelayedRetirementTermination.agreed_period_and_endpoint
#print axioms CnLaw.Semantics.DelayedRetirementTermination.mutual_endpoint_and_next_month
#print axioms CnLaw.Semantics.DelayedRetirementTermination.incomplete_conflict_iff
#print axioms CnLaw.Semantics.DelayedRetirementTermination.complete_continues_iff
#print axioms CnLaw.Semantics.DelayedRetirementTermination.complete_terminates_iff
#print axioms CnLaw.Semantics.DelayedRetirementTermination.complete_no_conflict
#print axioms CnLaw.Semantics.DelayedRetirementTermination.october_2026_examples

-- Labor Contract Law semantics & patch theorems
#print axioms CnLaw.Semantics.LaborContract.probation_cliff_at_36_months
#print axioms CnLaw.Semantics.ProbationOverrun.art83_invalid_input_iff
#print axioms CnLaw.Semantics.ProbationOverrun.art83_compensation_exact
#print axioms CnLaw.Semantics.ProbationOverrun.art83_zero_iff
#print axioms CnLaw.Semantics.ProbationOverrun.art83_one_month_overrun
#print axioms CnLaw.Semantics.ProbationOverrun.art83_unperformed_agreement_irrelevant
#print axioms CnLaw.Semantics.ProbationOverrun.art83_eleven_months_two_performed
#print axioms CnLaw.Semantics.ProbationOverrun.art83_twelve_months_two_performed
#print axioms CnLaw.Semantics.ProbationOverrun.art83_eleven_months_one_performed
#print axioms CnLaw.Semantics.LaborContract.probation_wage_no_same_post
#print axioms CnLaw.Semantics.LaborContract.probation_wage_legacy_agrees_when_div5
#print axioms CnLaw.Semantics.LaborContract.probation_wage_impl_le_statute
#print axioms CnLaw.Semantics.LaborContract.probation_wage_hierarchy_downgrade
#print axioms CnLaw.Semantics.LaborContract.probation_wage_hierarchy_downgrade_max
#print axioms CnLaw.Semantics.LaborContract.probation_wage_min_le_max
#print axioms CnLaw.Semantics.LaborContract.probation_wage_or_ambiguity_impl
#print axioms CnLaw.Semantics.LaborContract.probation_wage_or_ambiguity_statute
#print axioms CnLaw.Semantics.LaborContract.probation_wage_or_ambiguity_concrete
#print axioms CnLaw.Semantics.LaborContract.probation_wage_patched_exact_bounds_and_minimal
#print axioms CnLaw.Semantics.LaborContract.probation_wage_patched_monotone
#print axioms CnLaw.Semantics.LaborContract.severance_monotone_when_tenure_le_12y
#print axioms CnLaw.Semantics.LaborContract.severance_non_monotone_cliff
#print axioms CnLaw.Semantics.LaborContract.unlawful_damages_eq_two_times_severance
#print axioms CnLaw.Semantics.LaborContract.severance_cliff_concrete_20y
#print axioms CnLaw.Semantics.LaborContract.severance_patched_monotone_wage
#print axioms CnLaw.Semantics.LaborContract.severance_patched_monotone_tenure
#print axioms CnLaw.Semantics.LaborContract.severance_total_cap_monotone_wage
#print axioms CnLaw.Semantics.LaborContract.severance_total_cap_monotone_tenure
#print axioms CnLaw.Semantics.LaborContract.notice_pay_base_divergence
#print axioms CnLaw.Semantics.LaborContract.notice_pay_patched_eq_severance_base
#print axioms CnLaw.Semantics.LaborContract.art14_interpretation_divergence
#print axioms CnLaw.Semantics.LaborContract.art10_negotiated_extension_iff
#print axioms CnLaw.Semantics.LaborContract.art10_automatic_extension
#print axioms CnLaw.Semantics.LaborContract.art10_changed_signatory_iff
#print axioms CnLaw.Semantics.LaborContract.art10_other_recontracting_iff
#print axioms CnLaw.Semantics.LaborContract.art10_two_terms_iff
#print axioms CnLaw.Semantics.LaborContract.art10_two_terms_false_iff
#print axioms CnLaw.Semantics.LaborContract.art10_joint_renewal_iff
#print axioms CnLaw.Semantics.LaborContract.art10_fixed_term_request_excluded
#print axioms CnLaw.Semantics.LaborContract.art10_consent_readings
#print axioms CnLaw.Semantics.LaborContract.art10_ordinary_count_compatible
#print axioms CnLaw.Semantics.LaborContract.art10_extension_boundary_examples
#print axioms CnLaw.Semantics.LaborContract.art10_renewal_example
#print axioms CnLaw.Semantics.LaborContract.current_renewal_agrees_with_interpretation
#print axioms CnLaw.Semantics.LaborContract.current_renewal_employer_consent_irrelevant
#print axioms CnLaw.Semantics.LaborContract.current_renewal_cutover_and_open_questions
#print axioms CnLaw.Semantics.LaborContract.double_wage_max_11_months

-- Non-full-time work: Labor Contract Law Arts. 68 and 72.
#print axioms CnLaw.Semantics.NonFullTimeWork.provisions_in_force
#print axioms CnLaw.Semantics.NonFullTimeWork.daily_pending_iff
#print axioms CnLaw.Semantics.NonFullTimeWork.daily_threshold
#print axioms CnLaw.Semantics.NonFullTimeWork.daily_boundary
#print axioms CnLaw.Semantics.NonFullTimeWork.weekly_pending_iff
#print axioms CnLaw.Semantics.NonFullTimeWork.weekly_threshold
#print axioms CnLaw.Semantics.NonFullTimeWork.hourly_wage_pending_iff
#print axioms CnLaw.Semantics.NonFullTimeWork.hourly_wage_threshold
#print axioms CnLaw.Semantics.NonFullTimeWork.hourly_wage_boundary
#print axioms CnLaw.Semantics.NonFullTimeWork.payment_cycle_pending_iff
#print axioms CnLaw.Semantics.NonFullTimeWork.payment_cycle_threshold
#print axioms CnLaw.Semantics.NonFullTimeWork.employer_pending
#print axioms CnLaw.Semantics.NonFullTimeWork.pay_scope_pending
#print axioms CnLaw.Semantics.NonFullTimeWork.weekly_boundary
#print axioms CnLaw.Semantics.NonFullTimeWork.payment_cycle_boundary
#print axioms CnLaw.Semantics.NonFullTimeWork.independent_checks_example

-- Interim Provisions on Labor Dispatch, Art. 12(2)
#print axioms CnLaw.Semantics.DispatchMonthlyPay.gap_none_iff
#print axioms CnLaw.Semantics.DispatchMonthlyPay.gap_exact
#print axioms CnLaw.Semantics.DispatchMonthlyPay.meets_floor_iff
#print axioms CnLaw.Semantics.DispatchMonthlyPay.unpaid
#print axioms CnLaw.Semantics.DispatchMonthlyPay.one_fen_boundary
#print axioms CnLaw.Semantics.DispatchMonthlyPay.empty_iff
#print axioms CnLaw.Semantics.DispatchMonthlyPay.month_in_context
#print axioms CnLaw.Semantics.DispatchMonthlyPay.equal_totals_still_short
#print axioms CnLaw.Semantics.DispatchMonthlyPay.acceptance

-- Labor dispatch contracts (Interim Provisions Art. 5)
#print axioms CnLaw.Semantics.LaborDispatchContract.assignment_independent
#print axioms CnLaw.Semantics.LaborDispatchContract.scope_checks
#print axioms CnLaw.Semantics.LaborDispatchContract.form_checks
#print axioms CnLaw.Semantics.LaborDispatchContract.zero_requires_review
#print axioms CnLaw.Semantics.LaborDispatchContract.meets_iff
#print axioms CnLaw.Semantics.LaborDispatchContract.tooShort_iff
#print axioms CnLaw.Semantics.LaborDispatchContract.month_boundary

-- Labor dispatch ratio (Interim Provisions Arts. 4, 25 and 27)
#print axioms CnLaw.Semantics.LaborDispatchRatio.ordinary_needs_counts
#print axioms CnLaw.Semantics.LaborDispatchRatio.unconfirmed_scope_requires_review
#print axioms CnLaw.Semantics.LaborDispatchRatio.outside_scope_not_assessed
#print axioms CnLaw.Semantics.LaborDispatchRatio.art25_exemption
#print axioms CnLaw.Semantics.LaborDispatchRatio.ordinary_no_workforce_iff
#print axioms CnLaw.Semantics.LaborDispatchRatio.ordinary_within_cap_iff
#print axioms CnLaw.Semantics.LaborDispatchRatio.ordinary_above_cap_iff
#print axioms CnLaw.Semantics.LaborDispatchRatio.genuine_outsourcing_irrelevant
#print axioms CnLaw.Semantics.LaborDispatchRatio.art27_counts_both
#print axioms CnLaw.Semantics.LaborDispatchRatio.no_dispatch_with_positive_direct
#print axioms CnLaw.Semantics.LaborDispatchRatio.dispatch_only_above_cap
#print axioms CnLaw.Semantics.LaborDispatchRatio.at_cap_then_one_more
#print axioms CnLaw.Semantics.LaborDispatchRatio.acceptance

-- Interim Provisions on Labor Dispatch, Arts. 18–19.
#print axioms CnLaw.Semantics.LaborDispatchInsurance.outside_iff
#print axioms CnLaw.Semantics.LaborDispatchInsurance.scope_pending_iff
#print axioms CnLaw.Semantics.LaborDispatchInsurance.region_iff
#print axioms CnLaw.Semantics.LaborDispatchInsurance.local_branch_iff
#print axioms CnLaw.Semantics.LaborDispatchInsurance.host_as_agent_iff
#print axioms CnLaw.Semantics.LaborDispatchInsurance.handler_pending_iff

#print axioms CnLaw.Semantics.LaborRedispatch.outside_iff
#print axioms CnLaw.Semantics.LaborRedispatch.may_iff
#print axioms CnLaw.Semantics.LaborRedispatch.prohibition_iff
#print axioms CnLaw.Semantics.LaborRedispatch.exception_iff
#print axioms CnLaw.Semantics.LaborRedispatch.pay_boundary
#print axioms CnLaw.Semantics.LaborRedispatch.acceptance

-- Standard-hours overtime (Labor Law Art. 44 and MOHRSS Notice [2025] No. 2)
#print axioms CnLaw.Semantics.LaborOvertime.notice_divisors
#print axioms CnLaw.Semantics.LaborOvertime.unavailable_iff
#print axioms CnLaw.Semantics.LaborOvertime.minimum_extended
#print axioms CnLaw.Semantics.LaborOvertime.minimum_rest_without_comp
#print axioms CnLaw.Semantics.LaborOvertime.minimum_holiday
#print axioms CnLaw.Semantics.LaborOvertime.minimum_zero_iff
#print axioms CnLaw.Semantics.LaborOvertime.comp_irrelevant_outside_rest_day
#print axioms CnLaw.Semantics.LaborOvertime.payable_positive
#print axioms CnLaw.Semantics.LaborOvertime.acceptance

-- First-hire double-wage period (including Interpretation (II) Arts. 6, 7, 9)
#print axioms CnLaw.Semantics.FirstHireDoubleWage.assess_none_iff
#print axioms CnLaw.Semantics.FirstHireDoubleWage.assessed_window
#print axioms CnLaw.Semantics.FirstHireDoubleWage.signed_inclusive_bounds
#print axioms CnLaw.Semantics.FirstHireDoubleWage.unsigned_inclusive_bounds
#print axioms CnLaw.Semantics.FirstHireDoubleWage.no_wages_on_or_after_anniversary
#print axioms CnLaw.Semantics.FirstHireDoubleWage.no_period_at_or_before_first_chargeable
#print axioms CnLaw.Semantics.FirstHireDoubleWage.art7_proved
#print axioms CnLaw.Semantics.FirstHireDoubleWage.art7_pending
#print axioms CnLaw.Semantics.FirstHireDoubleWage.completed_month_iff
#print axioms CnLaw.Semantics.FirstHireDoubleWage.full_month_cap
#print axioms CnLaw.Semantics.FirstHireDoubleWage.partial_workday_iff
#print axioms CnLaw.Semantics.FirstHireDoubleWage.has_partial_month_iff
#print axioms CnLaw.Semantics.FirstHireDoubleWage.whole_months_only
#print axioms CnLaw.Semantics.FirstHireDoubleWage.partial_workdays_pending
#print axioms CnLaw.Semantics.FirstHireDoubleWage.certified_partial_workdays
#print axioms CnLaw.Semantics.FirstHireDoubleWage.unsigned_at_year
#print axioms CnLaw.Semantics.FirstHireDoubleWage.signed_on_year
#print axioms CnLaw.Semantics.FirstHireDoubleWage.signed_after_year
#print axioms CnLaw.Semantics.FirstHireDoubleWage.legacy_aligned_cutoff
#print axioms CnLaw.Semantics.FirstHireDoubleWage.legacy_aligned_grace
#print axioms CnLaw.Semantics.FirstHireDoubleWage.august_fifth_example
#print axioms CnLaw.Semantics.FirstHireDoubleWage.anniversary_example
#print axioms CnLaw.Semantics.FirstHireDoubleWage.leading_and_trailing_example

-- Unemployment insurance corpus and benefit duration after reemployment.
#print axioms CnLaw.Generated.social_insurance_law_numbering_ok
#print axioms CnLaw.Generated.social_insurance_law_increasing_ok
#print axioms CnLaw.Generated.enterprise_pension_survivor_measures_numbering_ok
#print axioms CnLaw.Generated.enterprise_pension_survivor_measures_increasing_ok
#print axioms CnLaw.Generated.social_insurance_administration_article_46_numbering_ok
#print axioms CnLaw.Generated.social_insurance_administration_article_46_increasing_ok
#print axioms CnLaw.Generated.unemployment_insurance_regulation_numbering_ok
#print axioms CnLaw.Generated.unemployment_insurance_regulation_increasing_ok
#print axioms CnLaw.Generated.unemployment_benefit_measures_numbering_ok
#print axioms CnLaw.Generated.unemployment_benefit_measures_increasing_ok
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.nationalCeiling_tiers
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.nationalCeiling_monotone
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.balanceOnReemployment_some_iff
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.balanceOnReemployment_invalid_iff
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.combinedMonths_bounds
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.combinedMonths_boundary
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.new_award_exact
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.new_award_missing
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.old_balance_invalid
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.short_reemployment_exact
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.short_conflicting_award
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.short_route_needs_review
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.eligibility_missing
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.eligibility_failed
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.month_evidence_missing
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.payable_months_bounded
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.target_provisions_pinned
#print axioms CnLaw.Semantics.UnemploymentBenefitDuration.acceptance_examples

-- 失业保险非自愿中断就业与缴费留存。
#print axioms CnLaw.Semantics.UnemploymentContributions.provisions_pinned
#print axioms CnLaw.Semantics.UnemploymentContributions.mutual_proposal
#print axioms CnLaw.Semantics.UnemploymentContributions.unresolved_reason_iff
#print axioms CnLaw.Semantics.UnemploymentContributions.worker_termination
#print axioms CnLaw.Semantics.UnemploymentContributions.excluded_iff
#print axioms CnLaw.Semantics.UnemploymentContributions.prior_paths
#print axioms CnLaw.Semantics.UnemploymentContributions.eligible_iff
#print axioms CnLaw.Semantics.UnemploymentContributions.ineligible_iff
#print axioms CnLaw.Semantics.UnemploymentContributions.unresolved_credit
#print axioms CnLaw.Semantics.UnemploymentContributions.retained_threshold
#print axioms CnLaw.Semantics.UnemploymentContributions.threshold_crossing
#print axioms CnLaw.Semantics.UnemploymentContributions.no_double_count

#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.pension_tiers
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.pension_monotone
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.pension_max_iff
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.pension_extra_month
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.assess_none_iff
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.assessment_nominal
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.assess_under_five
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.assess_at_least_five
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.cap_boundary
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.zero_and_one_fen
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.zero_cap
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.five_year_boundary
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.target_provisions_pinned
#print axioms CnLaw.Semantics.NonWorkDeathSurvivorBenefits.acceptance_examples

-- Social Insurance Law, Article 49(2)
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.pending_iff
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.outside_scope
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.accept_iff
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.reject_iff
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.free_choice
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.selected_none_iff
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.display_boundary
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.article_pinned
#print axioms CnLaw.Semantics.FuneralAllowanceChoice.acceptance_examples

-- Annual leave: eligibility and exact whole-year transfer comparison.
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.statutory_days_eligible
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.uncertain_or_inconsistent
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.ineligible_or_excluded
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.service_and_exclusion_edges
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.invalid_or_changed_band
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.split_none_iff
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.separate_floors
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.exact_cut_all_bands
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.carry_conserves
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.no_clawback
#print axioms CnLaw.Semantics.AnnualLeaveTransfer.two_employer_examples

-- Gradual statutory retirement schedules and flexible pension thresholds.
#print axioms CnLaw.Generated.gradual_retirement_decision_numbering_ok
#print axioms CnLaw.Generated.gradual_retirement_decision_increasing_ok
#print axioms CnLaw.Generated.flexible_retirement_interim_measures_numbering_ok
#print axioms CnLaw.Generated.flexible_retirement_interim_measures_increasing_ok
#print axioms CnLaw.Semantics.FlexibleRetirement.calendarMonth_none_iff
#print axioms CnLaw.Semantics.FlexibleRetirement.calendarMonth_round_trip
#print axioms CnLaw.Semantics.FlexibleRetirement.statutory_before_reform
#print axioms CnLaw.Semantics.FlexibleRetirement.statutory_first_step
#print axioms CnLaw.Semantics.FlexibleRetirement.statutory_capped
#print axioms CnLaw.Semantics.FlexibleRetirement.minimum_baseline
#print axioms CnLaw.Semantics.FlexibleRetirement.minimum_ramp
#print axioms CnLaw.Semantics.FlexibleRetirement.minimum_cap
#print axioms CnLaw.Semantics.FlexibleRetirement.minimum_strict_from_2029
#print axioms CnLaw.Semantics.FlexibleRetirement.assess_none_iff
#print axioms CnLaw.Semantics.FlexibleRetirement.date_allowed_early_iff
#print axioms CnLaw.Semantics.FlexibleRetirement.date_allowed_at_or_after_iff
#print axioms CnLaw.Semantics.FlexibleRetirement.early_limit_iff
#print axioms CnLaw.Semantics.FlexibleRetirement.delayed_limit_iff
#print axioms CnLaw.Semantics.FlexibleRetirement.assess_early
#print axioms CnLaw.Semantics.FlexibleRetirement.assess_at_or_after
#print axioms CnLaw.Semantics.FlexibleRetirement.assess_credited_boundary
#print axioms CnLaw.Semantics.FlexibleRetirement.delayed_across_rising_year
#print axioms CnLaw.Semantics.FlexibleRetirement.december_payment_rollover
#print axioms CnLaw.Semantics.FlexibleRetirement.early_december_threshold
#print axioms CnLaw.Semantics.FlexibleRetirement.acceptance

-- Individual Income Tax Law semantics & patch theorems
#print axioms CnLaw.Semantics.VatRateEdges.split_exact
#print axioms CnLaw.Semantics.VatRateEdges.nonseparate_max
#print axioms CnLaw.Semantics.VatRateEdges.main_exact
#print axioms CnLaw.Semantics.VatRateEdges.unknown_iff
#print axioms CnLaw.Semantics.VatRateEdges.same_outside
#print axioms CnLaw.Semantics.VatRateEdges.lower_main_not_high

#print axioms CnLaw.Semantics.VatDomesticOutput.sameRate_add
#print axioms CnLaw.Semantics.VatDomesticOutput.amount_mono
#print axioms CnLaw.Semantics.VatDomesticOutput.exactFen_iff
#print axioms CnLaw.Semantics.VatDomesticOutput.rejects_iff
#print axioms CnLaw.Semantics.VatDomesticOutput.zero
#print axioms CnLaw.Semantics.VatDomesticOutput.checkedTotal_append
#print axioms CnLaw.Semantics.VatGrossNet.split_spec
#print axioms CnLaw.Semantics.VatGrossNet.unique
#print axioms CnLaw.Semantics.VatGrossNet.rejects_iff
#print axioms CnLaw.Semantics.VatGrossNet.rejects_unknown
#print axioms CnLaw.Semantics.VatGrossNet.known_zero

#print axioms CnLaw.Semantics.IncomeTax.child_deduction_exact
#print axioms CnLaw.Semantics.IncomeTax.child_deduction_annual_bound
#print axioms CnLaw.Semantics.IncomeTax.shared_elderly_valid_cap
#print axioms CnLaw.Semantics.IncomeTax.only_child_elderly_valid_fixed
#print axioms CnLaw.Semantics.IncomeTax.child_deduction_partial_year_example
#print axioms CnLaw.Semantics.IncomeTax.shared_elderly_boundary_example
#print axioms CnLaw.Semantics.IncomeTax.comprehensive_quick_eq_bracket_sum
#print axioms CnLaw.Semantics.IncomeTax.comprehensiveTaxQuickFen_le
#print axioms CnLaw.Semantics.IncomeTax.comprehensive_net_monotone
#print axioms CnLaw.Semantics.IncomeTax.comprehensive_net_strictly_monotone_yuan
#print axioms CnLaw.Semantics.IncomeTax.bonus_cliff_36k
#print axioms CnLaw.Semantics.IncomeTax.bonus_cliff_144k
#print axioms CnLaw.Semantics.IncomeTax.bonus_cliff_300k
#print axioms CnLaw.Semantics.IncomeTax.bonus_cliff_420k
#print axioms CnLaw.Semantics.IncomeTax.bonus_cliff_660k
#print axioms CnLaw.Semantics.IncomeTax.bonus_cliff_960k
#print axioms CnLaw.Semantics.IncomeTax.bonus_all_six_cliffs
#print axioms CnLaw.Semantics.IncomeTax.bonus_patched_monotone
#print axioms CnLaw.Semantics.IncomeTax.bonus_patched_strictly_monotone_yuan
#print axioms CnLaw.Semantics.IncomeTax.optimalBonusChoice_spec
#print axioms CnLaw.Semantics.IncomeTax.combined_zero_when_total_le_deduction
#print axioms CnLaw.Semantics.IncomeTax.separate_tax_negative_base_trap

-- Civil Code Succession semantics & patch theorems
#print axioms CnLaw.Semantics.LegacyAcceptance.late_notice_comparisons_outside_current
#print axioms CnLaw.Semantics.LegacyAcceptance.disputed_readings_disagree
#print axioms CnLaw.Semantics.LegacyAcceptance.role_and_silence
#print axioms CnLaw.Semantics.LegacyAcceptance.post_opening_known
#print axioms CnLaw.Semantics.LegacyAcceptance.missing_post_opening
#print axioms CnLaw.Semantics.LegacyAcceptance.earlier_evidence_invalid
#print axioms CnLaw.Semantics.LegacyAcceptance.two_anchors
#print axioms CnLaw.Semantics.LegacyAcceptance.missing_date_depends_on_basis
#print axioms CnLaw.Semantics.LegacyAcceptance.deadline_iff
#print axioms CnLaw.Semantics.LegacyAcceptance.last_day_and_next
#print axioms CnLaw.Semantics.LegacyAcceptance.known_first_sixty
#print axioms CnLaw.Semantics.LegacyAcceptance.disputed_is_unresolved
#print axioms CnLaw.Semantics.LegacyAcceptance.late_silence_only_with_evidence
#print axioms CnLaw.Semantics.LegacyAcceptance.waiver_and_joinder
#print axioms CnLaw.Semantics.LegacyAcceptance.same_day_notice_boundary
#print axioms CnLaw.Semantics.LegacyAcceptance.march_declaration
#print axioms CnLaw.Semantics.LegacyAcceptance.last_day_inquiry_and_declaration
#print axioms CnLaw.Semantics.LegacyAcceptance.holiday_boundary

#print axioms CnLaw.Semantics.Succession.Frac.eqv_refl
#print axioms CnLaw.Semantics.Succession.Frac.eqv_symm
#print axioms CnLaw.Semantics.Succession.Frac.eqv_trans
#print axioms CnLaw.Semantics.Succession.Frac.zero_add_eqv
#print axioms CnLaw.Semantics.Succession.Frac.add_zero_right
#print axioms CnLaw.Semantics.Succession.Frac.add_assoc_eqv
#print axioms CnLaw.Semantics.Succession.Frac.add_eqv_add
#print axioms CnLaw.Semantics.Succession.Frac.mul_eqv_mul
#print axioms CnLaw.Semantics.Succession.Frac.mul_one_right
#print axioms CnLaw.Semantics.Succession.Frac.mul_comm
#print axioms CnLaw.Semantics.Succession.Frac.mul_add_left
#print axioms CnLaw.Semantics.Succession.Frac.mul_add_right
#print axioms CnLaw.Semantics.Succession.Frac.mul_sum
#print axioms CnLaw.Semantics.Succession.Frac.divNat_eq_mul
#print axioms CnLaw.Semantics.Succession.Frac.sum_replicate_one
#print axioms CnLaw.Semantics.Succession.Frac.ofNat_mul_divNat
#print axioms CnLaw.Semantics.Succession.Frac.sum_append
#print axioms CnLaw.Semantics.Succession.Frac.sum_replicate_divNat
#print axioms CnLaw.Semantics.Succession.mode_priority_agreement
#print axioms CnLaw.Semantics.Succession.absolute_cannot_be_forgiven
#print axioms CnLaw.Semantics.Succession.relative_forgiven_restores
#print axioms CnLaw.Semantics.Succession.distributeLinealWeights_conserved
#print axioms CnLaw.Semantics.Succession.distributeLinealListWeights_conserved
#print axioms CnLaw.Semantics.Succession.distributeLinealList_conserved
#print axioms CnLaw.Semantics.Succession.distributeSibling_conserved
#print axioms CnLaw.Semantics.Succession.statutory_shares_conserved
#print axioms CnLaw.Semantics.Succession.second_order_zero_when_first_order_present
#print axioms CnLaw.Semantics.Succession.subrogation_branch_sum_eq_share
#print axioms CnLaw.Semantics.Succession.subrogation_per_stirpes_conserved
#print axioms CnLaw.Semantics.Succession.art1121_both_no_other_heirs_contradiction
#print axioms CnLaw.Semantics.Succession.art1121_kinship_not_transitive
#print axioms CnLaw.Semantics.Succession.art1121_patched_asymmetric
#print axioms CnLaw.Semantics.Succession.diesBeforeLiteral_ignores_counterparty
#print axioms CnLaw.Semantics.Succession.art1121_literal_none_iff
#print axioms CnLaw.Semantics.Succession.art1121_literal_covered_is_some
#print axioms CnLaw.Semantics.Succession.art1121_literal_never_mutual_predecease
#print axioms CnLaw.Semantics.Succession.art1121_literal_eq_patched_when_text_covers
#print axioms CnLaw.Semantics.Succession.art1121_three_person_heir_scope_divergence
#print axioms CnLaw.Semantics.Succession.art1142_same_day_wills_no_unique_latest
#print axioms CnLaw.Semantics.Succession.art1142_patched_strict_later_wins
#print axioms CnLaw.Semantics.Succession.art1142_patched_same_day_conflict_symmetric
#print axioms CnLaw.Semantics.Succession.art1124_silence_asymmetry
#print axioms CnLaw.Semantics.Succession.art1128_subrogation_depth_asymmetry

-- Enterprise Bankruptcy Law semantics & patch theorems
#print axioms CnLaw.Semantics.Bankruptcy.div_add_div_le_add_div
#print axioms CnLaw.Semantics.Bankruptcy.secured_claim_split_conserved
#print axioms CnLaw.Semantics.Bankruptcy.collateral_value_split_conserved
#print axioms CnLaw.Semantics.Bankruptcy.waterfall_conserved
#print axioms CnLaw.Semantics.Bankruptcy.waterfall_strict_priority
#print axioms CnLaw.Semantics.Bankruptcy.liquidate_conserved
#print axioms CnLaw.Semantics.Bankruptcy.liquidate_no_overpayment
#print axioms CnLaw.Semantics.Bankruptcy.liquidate_ordinary_paid_implies_senior_full
#print axioms CnLaw.Semantics.Bankruptcy.liquidate_tax_paid_implies_employee_full
#print axioms CnLaw.Semantics.Bankruptcy.liquidate_monotone_assets
#print axioms CnLaw.Semantics.Bankruptcy.proRata_le_claim
#print axioms CnLaw.Semantics.Bankruptcy.proRata_monotone_claim
#print axioms CnLaw.Semantics.Bankruptcy.proRata_sum_le_div
#print axioms CnLaw.Semantics.Bankruptcy.proRata_total_le_pool
#print axioms CnLaw.Semantics.Bankruptcy.art43_pay_as_you_go_path_dependence
#print axioms CnLaw.Semantics.Bankruptcy.art43_patched_order_independent
#print axioms CnLaw.Semantics.Bankruptcy.art43_patched_fees_first
#print axioms CnLaw.Semantics.Bankruptcy.amountWhere_mono
#print axioms CnLaw.Semantics.Bankruptcy.amountWhere_congr
#print axioms CnLaw.Semantics.Bankruptcy.art64_secured_voter_amount_divergence
#print axioms CnLaw.Semantics.Bankruptcy.art64_unsecured_only_ratio_le_one
#print axioms CnLaw.Semantics.Bankruptcy.art64_patched_ratio_le_one
#print axioms CnLaw.Semantics.Bankruptcy.art64_patched_agrees_when_no_secured
#print axioms CnLaw.Semantics.Bankruptcy.art84_fails_when_attendance_below_two_thirds
#print axioms CnLaw.Semantics.Bankruptcy.art84_unanimous_attendees_still_fail
#print axioms CnLaw.Semantics.Bankruptcy.art87_employee_tax_none_iff
#print axioms CnLaw.Semantics.Bankruptcy.art87_employee_tax_pass_iff
#print axioms CnLaw.Semantics.Bankruptcy.art87_employee_tax_fail_iff
#print axioms CnLaw.Semantics.Bankruptcy.art87_employee_tax_no_claims
#print axioms CnLaw.Semantics.Bankruptcy.art87_employee_tax_one_fen
#print axioms CnLaw.Semantics.Bankruptcy.art87_employee_tax_no_offset
#print axioms CnLaw.Semantics.Bankruptcy.art87_employee_tax_one_vote_per_creditor
#print axioms CnLaw.Semantics.Bankruptcy.art87_none_iff
#print axioms CnLaw.Semantics.Bankruptcy.art87_dissenting_group_iff
#print axioms CnLaw.Semantics.Bankruptcy.art87_one_fen_boundary
#print axioms CnLaw.Semantics.Bankruptcy.art87_zero_liquidation_floor
#print axioms CnLaw.Semantics.Bankruptcy.art87_assenting_group
#print axioms CnLaw.Semantics.Bankruptcy.art87_secured_none_iff
#print axioms CnLaw.Semantics.Bankruptcy.art87_secured_dissent_value
#print axioms CnLaw.Semantics.Bankruptcy.art87_secured_assenting_group
#print axioms CnLaw.Semantics.Bankruptcy.art87_secured_one_fen_boundary
#print axioms CnLaw.Semantics.Bankruptcy.art87_priority_rejects_unfair
#print axioms CnLaw.Semantics.Bankruptcy.liquidate_respects_113_priority
#print axioms CnLaw.Semantics.Bankruptcy.art87_priority_accepts_liquidation
#print axioms CnLaw.Semantics.Bankruptcy.art87_priority_one_fen_boundary
#print axioms CnLaw.Semantics.Bankruptcy.art113_exec_wage_literal_exceeds_actual_debt
#print axioms CnLaw.Semantics.Bankruptcy.ordinary_arrears_remain_under_review
#print axioms CnLaw.Semantics.Bankruptcy.reviewed_returned_wages_iff
#print axioms CnLaw.Semantics.Bankruptcy.executive_wage_same_values_distinct_claims
#print axioms CnLaw.Semantics.Bankruptcy.art113_exec_wage_concrete_supervisor
#print axioms CnLaw.Semantics.Bankruptcy.exec_wage_patched_le_actual
#print axioms CnLaw.Semantics.Bankruptcy.exec_wage_patched_split_conserved
#print axioms CnLaw.Semantics.Bankruptcy.exec_wage_patched_eq_literal_when_high
#print axioms CnLaw.Semantics.Bankruptcy.exec_wage_patched_monotone
#print axioms CnLaw.Semantics.Bankruptcy.avoidance_window_antitone_in_acceptance
#print axioms CnLaw.Semantics.Bankruptcy.avoidance_lost_by_acceptance_delay
#print axioms CnLaw.Semantics.Bankruptcy.art31_window_concrete_acceptance_delay
#print axioms CnLaw.Semantics.Bankruptcy.avoidance_patched_independent_of_acceptance
#print axioms CnLaw.Semantics.Bankruptcy.avoidance_patched_covers_review_period
#print axioms CnLaw.Semantics.Bankruptcy.art10_anchors
#print axioms CnLaw.Semantics.Bankruptcy.art10_window_iff
#print axioms CnLaw.Semantics.Bankruptcy.art10_window_none_iff
#print axioms CnLaw.Semantics.Bankruptcy.art24_returned_wages_iff
#print axioms CnLaw.Semantics.Bankruptcy.art24_returned_wages_conserve
#print axioms CnLaw.Semantics.Bankruptcy.art24_other_bases
#print axioms CnLaw.Semantics.Bankruptcy.art24_none_iff
#print axioms CnLaw.Semantics.Bankruptcy.art15_scope_iff

-- Labor Dispute Mediation and Arbitration Law, Articles 31, 45 and 46.
#print axioms CnLaw.Semantics.LaborArbitrationPanel.majority_iff
#print axioms CnLaw.Semantics.LaborArbitrationPanel.fallback_iff
#print axioms CnLaw.Semantics.LaborArbitrationPanel.minority_iff
#print axioms CnLaw.Semantics.LaborArbitrationPanel.agrees_iff
#print axioms CnLaw.Semantics.LaborArbitrationPanel.signature_iff
#print axioms CnLaw.Semantics.LaborArbitrationPanel.dissent_choices
#print axioms CnLaw.Semantics.LaborArbitrationPanel.outvoted_chair
#print axioms CnLaw.Semantics.LaborArbitrationPanel.split_three
#print axioms CnLaw.Semantics.LaborArbitrationPanel.unanimous
#print axioms CnLaw.Semantics.LaborArbitrationPanel.zero_and_one_fen

-- Enterprise Bankruptcy Law, Articles 19–20.
#print axioms CnLaw.Semantics.BankruptcyProcedure.taken_iff
#print axioms CnLaw.Semantics.BankruptcyProcedure.property_after_accept
#print axioms CnLaw.Semantics.BankruptcyProcedure.outside_iff
#print axioms CnLaw.Semantics.BankruptcyProcedure.takeover_change_iff
#print axioms CnLaw.Semantics.BankruptcyProcedure.dispute_after_accept

-- Labor dispute judicial interpretations: bounded rule cases
#print axioms CnLaw.Semantics.NoncompeteCompensation.national_fallback
#print axioms CnLaw.Semantics.NoncompeteCompensation.national_valid_amount
#print axioms CnLaw.Semantics.NoncompeteCompensation.unresolved_amount
#print axioms CnLaw.Semantics.NoncompeteCompensation.fallback_after_finding
#print axioms CnLaw.Semantics.NoncompeteCompensation.shenzhen_floor
#print axioms CnLaw.Semantics.NoncompeteCompensation.claim_due_iff
#print axioms CnLaw.Semantics.NoncompeteCompensation.equal_months
#print axioms CnLaw.Semantics.NoncompeteCompensation.unresolved_or_outside_iff
#print axioms CnLaw.Semantics.NoncompeteCompensation.release_request_iff
#print axioms CnLaw.Semantics.NoncompeteCompensation.shanghai_eleven_months
#print axioms CnLaw.Semantics.NoncompeteCompensation.exact_boundaries

-- Labor Dispute Mediation and Arbitration Law Art. 7 and Case Rules Arts. 62–63.
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.sources
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.election_iff
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.election_pending
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.section_iff
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.section_pending
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.simplified_exception
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.restrictions_pending
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.slate_iff
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.slate_pending
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.outside_range
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.ordinary_effect
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.disposition_requires_consent
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.authority_pending
#print axioms CnLaw.Semantics.LaborDisputeRepresentatives.no_abandonment

#print axioms CnLaw.Semantics.LaborDispute.WageIOU.article15_source
#print axioms CnLaw.Semantics.LaborDispute.WageIOU.accept_iff
#print axioms CnLaw.Semantics.LaborDispute.WageIOU.outside_iff
#print axioms CnLaw.Semantics.LaborDispute.WageIOU.confirmation_excludes
#print axioms CnLaw.Semantics.LaborDispute.WageIOU.amount_independent
#print axioms CnLaw.Semantics.LaborDispute.WageIOU.wage_iou_examples
#print axioms CnLaw.Semantics.LaborExpiryClaims.outside_scope
#print axioms CnLaw.Semantics.LaborExpiryClaims.unresolved
#print axioms CnLaw.Semantics.LaborExpiryClaims.renewal_iff
#print axioms CnLaw.Semantics.LaborExpiryClaims.one_month_boundary
#print axioms CnLaw.Semantics.LaborExpiryClaims.open_ended_result
#print axioms CnLaw.Semantics.LaborExpiryClaims.article14_handoff
#print axioms CnLaw.Semantics.LaborExpiryClaims.termination_result

#print axioms CnLaw.Semantics.LaborDispute.repeal_boundary
#print axioms CnLaw.Semantics.LaborDispute.repeal_preserves_paragraph_two
#print axioms CnLaw.Semantics.LaborDispute.repeal_paragraph_one_from_20250901
#print axioms CnLaw.Semantics.LaborDispute.release_snapshot_marks_only_repealed_paragraph
#print axioms CnLaw.Semantics.LaborDispute.continuation_does_not_apportion_mutual_fault
#print axioms CnLaw.Semantics.LaborDispute.continuation_requires_all_statutory_premises
#print axioms CnLaw.Semantics.LaborDispute.continuation_wages_example
#print axioms CnLaw.Semantics.LaborDispute.social_waiver_invalid_even_without_return
#print axioms CnLaw.Semantics.LaborDispute.social_return_requires_prior_paragraph_and_arrears
#print axioms CnLaw.Semantics.LaborDispute.social_waiver_alone_does_not_grant_return
#print axioms CnLaw.Semantics.LaborDispute.social_compensation_and_return_are_separate
#print axioms CnLaw.Semantics.LaborDispute.limitation_new_evidence_always_supported_in_trial
#print axioms CnLaw.Semantics.LaborDispute.limitation_new_evidence_changes_trial_rule
#print axioms CnLaw.Semantics.LaborDispute.limitation_retrial_has_no_automatic_new_evidence_exception
#print axioms CnLaw.Semantics.LaborArbitrationHearing.deadline_spacing
#print axioms CnLaw.Semantics.LaborArbitrationHearing.notified_iff
#print axioms CnLaw.Semantics.LaborArbitrationHearing.both_iff
#print axioms CnLaw.Semantics.LaborArbitrationHearing.either_missing
#print axioms CnLaw.Semantics.LaborArbitrationHearing.either_late
#print axioms CnLaw.Semantics.LaborArbitrationHearing.request_iff
#print axioms CnLaw.Semantics.LaborArbitrationHearing.decision_preserved
#print axioms CnLaw.Semantics.LaborArbitrationHearing.boundary_cases
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.ordinary_without_events
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.no_initial_year
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.wage_exception_iff
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.wage_termination_starts_clock
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.wage_arrears_after_termination
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.last_day_and_next
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.bad_cutoff_inputs
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.timely_interruption_restarts
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.late_interruption_cannot_restart
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.known_expiry_never_becomes_timely
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.missing_or_invalid_new_year
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.suspension_preserves_remaining
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.suspension_on_nominal_end_resumes_with_zero_days
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.invalid_suspension
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.suspension_cannot_follow_event_on_same_day
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.wage_example
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.adjustment_example
#print axioms CnLaw.Semantics.LaborArbitrationLimitation.leap_year_example

#print axioms CnLaw.Semantics.LaborAwardRemedies.suit_windows
#print axioms CnLaw.Semantics.LaborAwardRemedies.employer_windows
#print axioms CnLaw.Semantics.LaborAwardRemedies.without_evidence
#print axioms CnLaw.Semantics.LaborAwardRemedies.concurrent_suit
#print axioms CnLaw.Semantics.LaborAwardRemedies.asymmetric_interval_iff
#print axioms CnLaw.Semantics.LaborAwardRemedies.day_twenty
#print axioms CnLaw.Semantics.LaborAwardRemedies.new_suit_window
-- 劳动仲裁终局裁决的撤销审查，调解仲裁法第 49 条、解释（一）第 22、23 条。
#print axioms CnLaw.Semantics.LaborSetAsideReview.sources_exist
#print axioms CnLaw.Semantics.LaborSetAsideReview.no_hearing_iff
#print axioms CnLaw.Semantics.LaborSetAsideReview.panel_always_required
#print axioms CnLaw.Semantics.LaborSetAsideReview.new_material_requires_hearing
#print axioms CnLaw.Semantics.LaborSetAsideReview.verified_ground_iff
#print axioms CnLaw.Semantics.LaborSetAsideReview.hearing_and_merits
#print axioms CnLaw.Semantics.LaborSetAsideReview.final_rulings_iff
#print axioms CnLaw.Semantics.LaborSetAsideReview.new_suit_iff
#print axioms CnLaw.Semantics.LaborSetAsideReview.expired_iff
#print axioms CnLaw.Semantics.LaborSetAsideReview.ruling_boundary

#print axioms CnLaw.Semantics.LaborArbitrationAttendance.withdrawal_iff
#print axioms CnLaw.Semantics.LaborArbitrationAttendance.default_iff
#print axioms CnLaw.Semantics.LaborArbitrationAttendance.notice_bar
#print axioms CnLaw.Semantics.LaborArbitrationAttendance.attendance_bar
#print axioms CnLaw.Semantics.LaborArbitrationAttendance.one_party_only

#print axioms CnLaw.Semantics.LaborArbitrationPeriod.restart_counted
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.continuing_counted
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.counted_none_iff
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.extended_none_iff
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.extended_limit
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.limit_bounds
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.maximum_extension
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.assess_none_iff
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.unknown_term
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.fresh_ordinary
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.deadline_boundary
#print axioms CnLaw.Semantics.LaborArbitrationPeriod.third_party_after_thirty

-- Labor contract implementation regulation art. 10 and labor dispute interpretation I art. 46.
#print axioms CnLaw.Semantics.LaborTransferService.service_none_iff
#print axioms CnLaw.Semantics.LaborTransferService.unpaid_combines
#print axioms CnLaw.Semantics.LaborTransferService.paid_excludes_former
#print axioms CnLaw.Semantics.LaborTransferService.former_counted_once
#print axioms CnLaw.Semantics.LaborTransferService.supported_none_iff
#print axioms CnLaw.Semantics.LaborTransferService.requested_unpaid_supported
#print axioms CnLaw.Semantics.LaborTransferService.eight_plus_four

#print axioms CnLaw.Semantics.LaborPaymentOrder.arbitration_iff
#print axioms CnLaw.Semantics.LaborPaymentOrder.acceptance_iff
#print axioms CnLaw.Semantics.LaborPaymentOrder.pending_iff
#print axioms CnLaw.Semantics.LaborPaymentOrder.zero_pending
#print axioms CnLaw.Semantics.LaborPaymentOrder.positive_amount_irrelevant
#print axioms CnLaw.Semantics.LaborPaymentOrder.same_wage_arrears_20000

#print axioms CnLaw.Semantics.LaborAdvanceExecution.security_iff
#print axioms CnLaw.Semantics.LaborAdvanceExecution.mayOrder_iff
#print axioms CnLaw.Semantics.LaborAdvanceExecution.blocked_iff
#print axioms CnLaw.Semantics.LaborAdvanceExecution.discretion_iff
#print axioms CnLaw.Semantics.LaborAdvanceExecution.amount_irrelevant
#print axioms CnLaw.Semantics.LaborAdvanceExecution.wages_8000

#print axioms CnLaw.Semantics.LaborArbitrationFinality.item_none_iff
#print axioms CnLaw.Semantics.LaborArbitrationFinality.item_within_iff
#print axioms CnLaw.Semantics.LaborArbitrationFinality.item_above_iff
#print axioms CnLaw.Semantics.LaborArbitrationFinality.zero_award_within
#print axioms CnLaw.Semantics.LaborArbitrationFinality.at_cap_and_one_fen_above
#print axioms CnLaw.Semantics.LaborArbitrationFinality.group_none_iff
#print axioms CnLaw.Semantics.LaborArbitrationFinality.group_within_iff
#print axioms CnLaw.Semantics.LaborArbitrationFinality.group_above_iff
#print axioms CnLaw.Semantics.LaborArbitrationFinality.sum_above_but_items_within
#print axioms CnLaw.Semantics.LaborArbitrationFinality.wages_and_compensation_example
#print axioms CnLaw.Semantics.LaborAwardEffect.scope_iff
#print axioms CnLaw.Semantics.LaborAwardEffect.ineffective_iff
#print axioms CnLaw.Semantics.LaborAwardEffect.effective_iff
#print axioms CnLaw.Semantics.LaborAwardEffect.pending_iff
#print axioms CnLaw.Semantics.LaborAwardEffect.mustAccept_iff
#print axioms CnLaw.Semantics.LaborAwardEffect.acceptance_pending_iff
#print axioms CnLaw.Semantics.LaborAwardEffect.three_workers_example

#print axioms CnLaw.Semantics.LaborAwardEnforcement.no_orders_iff
#print axioms CnLaw.Semantics.LaborAwardEnforcement.suspension_iff
#print axioms CnLaw.Semantics.LaborAwardEnforcement.pending_iff
#print axioms CnLaw.Semantics.LaborAwardEnforcement.resumption_iff
#print axioms CnLaw.Semantics.LaborAwardEnforcement.termination_iff
#print axioms CnLaw.Semantics.LaborAwardEnforcement.defenseBarred_iff
#print axioms CnLaw.Semantics.LaborAwardEnforcement.withdrawal_vs_rejection

#print axioms CnLaw.Semantics.LaborRefusal.initial_instructions
#print axioms CnLaw.Semantics.LaborRefusal.acceptance_iff
#print axioms CnLaw.Semantics.LaborRefusal.later_review_iff
#print axioms CnLaw.Semantics.LaborRefusal.unknown_competence
#print axioms CnLaw.Semantics.LaborRefusal.classification_iff
#print axioms CnLaw.Semantics.LaborRefusal.party_iff
#print axioms CnLaw.Semantics.LaborRefusal.award_iff
#print axioms CnLaw.Semantics.LaborRefusal.award_review_iff
#print axioms CnLaw.Semantics.LaborRefusal.refused_vs_arbitrated

#print axioms CnLaw.Semantics.LaborDispute.education_service_outside_scope_all
#print axioms CnLaw.Semantics.LaborDispute.education_service_keeps_scope_and_discretion
#print axioms CnLaw.Semantics.LaborDispute.work_injury_recovery_membership
#print axioms CnLaw.Semantics.LaborDispute.work_injury_liability_does_not_imply_automatic_recovery

#print axioms CnLaw.Semantics.LaborDisputeParties.merger_before
#print axioms CnLaw.Semantics.LaborDisputeParties.actual_only
#print axioms CnLaw.Semantics.LaborDisputeParties.unclear_all
#print axioms CnLaw.Semantics.LaborDisputeParties.none_iff
#print axioms CnLaw.Semantics.LaborDisputeParties.division_membership
#print axioms CnLaw.Semantics.LaborDisputeParties.result_shape

-- 劳动争议解释（二）第十三条
#print axioms CnLaw.Semantics.LaborNoncompete.nonEffect_iff
#print axioms CnLaw.Semantics.LaborNoncompete.invalidityOfExcess_iff
#print axioms CnLaw.Semantics.LaborNoncompete.noConclusion_iff
#print axioms CnLaw.Semantics.LaborNoncompete.no_requests
#print axioms CnLaw.Semantics.LaborNoncompete.ip_alone_excludes_nonEffect
#print axioms CnLaw.Semantics.LaborNoncompete.only_excess
#print axioms CnLaw.Semantics.LaborNoncompete.unexposed_any_term
#print axioms CnLaw.Semantics.LaborNoncompete.twelve_months_unexposed
#print axioms CnLaw.Semantics.LaborNoncompete.twelve_months_excessive_scope

-- Third-party work injuries: distinct administrative decisions and payments under Article 8.
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.recognition_returns_only_challenged
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.recognition_evidence_examples
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.payment_suit_evidence
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.direct_hospital_payment_example
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.recognition_suit_ground
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.recognition_compensation_ground
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.recognition_other_ground
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.benefit_claim_iff
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.payment_refusal_outside_iff
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.nonmedical_refusal
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.medical_exception_exact
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.medical_evidence_unresolved
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.medical_zero_and_one_fen
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.proceedings_examples
#print axioms CnLaw.Semantics.ThirdPartyWorkInjury.medical_bill_examples

#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.employer_none_iff
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.employer_ordinary_iff
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.employer_approved_iff
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.employer_boundary
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.excluded_offsets_exact
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.excluded_offsets_unique
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.excluded_bounded
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.counted_plus_excluded
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.excluded_congr
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.excluded_duplicate
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.excluded_reorder
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.excluded_empty
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.excluded_next_day
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.counted_next_day
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.direct_none_iff
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.direct_unavailable_iff
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.direct_assessed
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.direct_same_day
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.direct_boundary
#print axioms CnLaw.Semantics.WorkInjuryFilingPeriod.overlap_acceptance
-- Selected civil judicial interpretation rules
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.ordinaryTimeBasis_invalid_order
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.ordinaryTimeBasis_retrial_before_fact_end
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.ordinaryTimeBasis_pre_code_retrial_uses_prior_law
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.constructionIIArt23_iff
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.priceByRatio_invalid_iff
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.priceByRatio_exact
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.priceByRatio_bounds
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.priceByRatio_boundary
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.priceByRatio_part_mono
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.priceByRatio_fixedTotal_mono
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.priceByRatio_whole_antitone
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_before_effective
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_missing_first_instance
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_substantive_barriers
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_substantive_facts_needed
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_settlement_facts_needed
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_pricing_path
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_invalid_ratio_iff
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_agreement_controls
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_court_choice_required
#print axioms CnLaw.Semantics.ConstructionTerminationPrice.art10_pricing_evidence
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.trafficIIArt12_some_iff
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.personalInjury2022Art24_iff
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.earlyAcceptPendingTrafficDiffers
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.cutoffFirstInstanceAndFinality
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.temporalFactsAndRetrialBoundaries
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.injuryRevisionUsesTortDate
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.alternateConstructionStarts
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.constructionMortgageDoesNotExceedPool
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.exhaustedPoolLeavesMortgageUnpaid
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.pricePriorityRegistrationGate_spec
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.pricePriorityRegistrationGate_none
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.purchaseMoneyRegistrationBoundaries
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.pricePriorityOrder_strict
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.earlierPriceRegistrationFirst
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.art57_listed_forms
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.art57_floating_priority_iff
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.art57_registration_boundary
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.art57_qualified_key_iff
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.art57_claim_order_iff
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.art57_no_strict_order_iff
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.remainingCappedPayment_le_and_saturated
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.trafficReceiptsRespectCap
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.trafficRecourseOnlyForExcess
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.personalInjuryYearsBounded
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.personalInjuryYears_antitone_and_piecewise
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.deathCompensationBaseline_bounds
#print axioms CnLaw.Semantics.CivilProcedureAndCompensation.personalInjuryAgeCutoffs
-- Company Law (2023 Revision) semantics & legislative patch proofs
#print axioms CnLaw.Semantics.CompanyLaw.art214_conversion_equity_conserved
#print axioms CnLaw.Semantics.CompanyLaw.art214_max_conversion_bound
#print axioms CnLaw.Semantics.CompanyLaw.art214_splitting_cannot_exceed_single_round
#print axioms CnLaw.Semantics.CompanyLaw.art214_arbitrary_rounds_cannot_exceed_single_round
#print axioms CnLaw.Semantics.CompanyLaw.art214_arbitrary_rounds_equity_conserved
#print axioms CnLaw.Semantics.CompanyLaw.art142_no_par_conserved
#print axioms CnLaw.Semantics.CompanyLaw.art236_liquidation_conserved
#print axioms CnLaw.Semantics.CompanyLaw.art236_shareholders_paid_implies_all_creditors_full
#print axioms CnLaw.Semantics.CompanyLaw.art236_solvent_liquidation_full_payment
#print axioms CnLaw.Semantics.CompanyLaw.art237_insolvent_leaves_zero_for_shareholders
#print axioms CnLaw.Semantics.CompanyLaw.art265_exact_half_excluded
#print axioms CnLaw.Semantics.CompanyLaw.art265_non_monotone_at_half
#print axioms CnLaw.Semantics.CompanyLaw.art265_2018_had_no_half_gap
#print axioms CnLaw.Semantics.CompanyLaw.art265_patched_monotone
#print axioms CnLaw.Semantics.CompanyLaw.art265_patched_exact_half_semantics
#print axioms CnLaw.Semantics.CompanyLaw.art265_patched_agrees_away_from_half
#print axioms CnLaw.Semantics.CompanyLaw.art252_discrete_bounds_iff
#print axioms CnLaw.Semantics.CompanyLaw.art252_disjoint_penalty_inversion
#print axioms CnLaw.Semantics.CompanyLaw.art252_ceiling_inversion
#print axioms CnLaw.Semantics.CompanyLaw.art252_concrete_inversion
#print axioms CnLaw.Semantics.CompanyLaw.art252_patched_no_inversion
#print axioms CnLaw.Semantics.CompanyLaw.art252_patched_nonempty
#print axioms CnLaw.Semantics.CompanyLaw.art252_patched_iff_original_above_4m
#print axioms CnLaw.Semantics.CompanyLaw.art159_egm_15day_overlaps_freeze_window
#print axioms CnLaw.Semantics.CompanyLaw.art159_egm_20day_notice_avoids_overlap
#print axioms CnLaw.Semantics.CompanyLaw.art159_concrete_scheduling_contrast
#print axioms CnLaw.Semantics.CompanyLaw.art159_patched_no_overlap_before_notice
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_reduction_deadlock_if_unadjusted
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_concrete_deadlock
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_patched_unanimous_passes
#print axioms CnLaw.Semantics.CompanyLaw.art52_backfill_empty_others_impossible
#print axioms CnLaw.Semantics.CompanyLaw.art52_raw_ratio_shortfall
#print axioms CnLaw.Semantics.CompanyLaw.art52_renormalized_rational_conserved
#print axioms CnLaw.Semantics.CompanyLaw.art52_floor_sum_le_forfeited
#print axioms CnLaw.Semantics.CompanyLaw.art52_exact_fen_conserved
#print axioms CnLaw.Semantics.CompanyLaw.art52_exact_fen_pointwise_bracket
#print axioms CnLaw.Semantics.CompanyLaw.art52_exact_fen_zero_weight_pays_zero
#print axioms CnLaw.Semantics.CompanyLaw.art52_backfill_concrete
#print axioms CnLaw.Semantics.CompanyLaw.art15_empty_eligible_impossible
#print axioms CnLaw.Semantics.CompanyLaw.art15_security_interp_gap_for_one_person_jsc
#print axioms CnLaw.Semantics.CompanyLaw.art15_patched_unblocks_empty_set
#print axioms CnLaw.Semantics.CompanyLaw.art15_patched_agrees_when_eligible_pos
#print axioms CnLaw.Semantics.CompanyLaw.art152_dynamic_two_tranches_dilutes_below_half
#print axioms CnLaw.Semantics.CompanyLaw.art152_dynamic_tranches_some_eq
#print axioms CnLaw.Semantics.CompanyLaw.art152_dynamic_tranches_append
#print axioms CnLaw.Semantics.CompanyLaw.art152_dynamic_tranches_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.art152_static_preserves_two_thirds_share_ratio
#print axioms CnLaw.Semantics.CompanyLaw.art116_zero_quorum_single_share_passes
#print axioms CnLaw.Semantics.CompanyLaw.art103_founding_meeting_exceeds_quarter
#print axioms CnLaw.Semantics.CompanyLaw.art146_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.art146_pass_iff
#print axioms CnLaw.Semantics.CompanyLaw.art146_fail_iff
#print axioms CnLaw.Semantics.CompanyLaw.art146_minimum_yes
#print axioms CnLaw.Semantics.CompanyLaw.art146_one_vote_boundary
#print axioms CnLaw.Semantics.CompanyLaw.art146_pooling_counterexample

-- Criminal Procedure Law, Arts. 288–290 and SPC Interpretation, Arts. 587 and 590
#print axioms CnLaw.Semantics.CriminalReconciliation.eligibility_iff
#print axioms CnLaw.Semantics.CriminalReconciliation.intentional_limit
#print axioms CnLaw.Semantics.CriminalReconciliation.negligent_limit
#print axioms CnLaw.Semantics.CriminalReconciliation.dereliction_excluded
#print axioms CnLaw.Semantics.CriminalReconciliation.recent_blocks
#print axioms CnLaw.Semantics.CriminalReconciliation.prepend_iff
#print axioms CnLaw.Semantics.CriminalReconciliation.court_duties
#print axioms CnLaw.Semantics.CriminalReconciliation.review_required
#print axioms CnLaw.Semantics.CriminalReconciliation.draft_iff
#print axioms CnLaw.Semantics.CriminalReconciliation.review_before_drafting
#print axioms CnLaw.Semantics.CriminalReconciliation.refusal_blocks
#print axioms CnLaw.Semantics.CriminalReconciliation.review_trigger
#print axioms CnLaw.Semantics.CriminalReconciliation.review_results
#print axioms CnLaw.Semantics.CriminalReconciliation.no_objection
#print axioms CnLaw.Semantics.CriminalReconciliation.discretion_iff
#print axioms CnLaw.Semantics.CriminalReconciliation.agreement_insufficient
#print axioms CnLaw.Semantics.CriminalReconciliation.private_dispute_boundary
#print axioms CnLaw.Semantics.CriminalReconciliation.seven_year_case

-- Criminal Law (General Provisions) Arts. 22–24
#print axioms CnLaw.Semantics.CriminalInchoate.preparation_iff
#print axioms CnLaw.Semantics.CriminalInchoate.attempt_iff
#print axioms CnLaw.Semantics.CriminalInchoate.discontinuation_iff
#print axioms CnLaw.Semantics.CriminalInchoate.unresolved_iff
#print axioms CnLaw.Semantics.CriminalInchoate.optional_relief_iff
#print axioms CnLaw.Semantics.CriminalInchoate.mandatory_relief_iff
#print axioms CnLaw.Semantics.CriminalInchoate.pending_iff
#print axioms CnLaw.Semantics.CriminalInchoate.harm_changes_rule_iff
#print axioms CnLaw.Semantics.CriminalInchoate.discontinuation_rules

-- Criminal Law (General Provisions) Art. 69 combined-punishment range
#print axioms CnLaw.Semantics.CriminalLaw.art69_supported_iff
#print axioms CnLaw.Semantics.CriminalLaw.art69_range_spec
#print axioms CnLaw.Semantics.CriminalLaw.art69_range_nonempty
#print axioms CnLaw.Semantics.CriminalLaw.art69_range_perm
#print axioms CnLaw.Semantics.CriminalLaw.art69_35_year_boundary
#print axioms CnLaw.Semantics.CriminalLaw.art69_pairwise_cap_loses_total
#print axioms CnLaw.Semantics.CriminalLaw.art87_limit_none_iff
#print axioms CnLaw.Semantics.CriminalLaw.art87_limit_boundaries
#print axioms CnLaw.Semantics.CriminalLaw.art87_allows_none_iff
#print axioms CnLaw.Semantics.CriminalLaw.art87_within_limit_allows
#print axioms CnLaw.Semantics.CriminalLaw.art87_expired_fixed_term_rejected
#print axioms CnLaw.Semantics.CriminalLaw.art87_expired_life_death_depends_spp
#print axioms CnLaw.Semantics.CriminalLaw.art89_start_none_iff
#print axioms CnLaw.Semantics.CriminalLaw.art89_start_spec
#print axioms CnLaw.Semantics.CriminalLaw.art89_anchor_ge_start
#print axioms CnLaw.Semantics.CriminalLaw.art89_anchor_perm
#print axioms CnLaw.Semantics.CriminalLaw.art89_reset_at_deadline_inclusive
#print axioms CnLaw.Semantics.CriminalLaw.art89_no_reset_one_day_later
#print axioms CnLaw.Semantics.CriminalLaw.art89_anchor_chain
#print axioms CnLaw.Semantics.CriminalLaw.art89_deadline_chain
#print axioms CnLaw.Semantics.CriminalLaw.art89_deadline_unbounded

-- Dated reference windows & partial-repeal liveness (Issue #14 first slice)
#print axioms CnLaw.DatedReference.unique_sound
#print axioms CnLaw.DatedReference.exactEndExcluded
#print axioms CnLaw.TextPosition.other_snapshot_not_resolved
#print axioms CnLaw.CorpusPosition.criminal_inserted_article_and_paragraph
#print axioms CnLaw.CorpusPosition.labor_partial_repeal
#print axioms CnLaw.Semantics.DatedLaborReference.partial_repeal_authority_recorded
#print axioms CnLaw.Semantics.DatedLaborReference.authority_and_target_never_live_together
#print axioms CnLaw.Semantics.DatedLaborReference.paragraph_liveness_agrees

#print axioms CnLaw.Edition.unique_sound
#print axioms CnLaw.Edition.unique_of_singleton
#print axioms CnLaw.Edition.successor_iff
#print axioms CnLaw.Edition.successor_iff_origin
#print axioms CnLaw.CorpusPosition.legislation_edition_cutover
#print axioms CnLaw.CorpusPosition.legislation_recorded_origins
#print axioms CnLaw.Edition.successors?_agrees
#print axioms CnLaw.Edition.recorded_removal
#print axioms CnLaw.CorpusPosition.legislation_split_and_unknown_source
#print axioms CnLaw.Edition.origins?_agrees
#print axioms CnLaw.CorpusPosition.legislation_paragraph_origins
#print axioms CnLaw.Edition.end_date_excluded
#print axioms CnLaw.CorpusPosition.income_tax_subitem_path
#print axioms CnLaw.CorpusPosition.labor_amendment_cutover
#print axioms CnLaw.CorpusPosition.pinAt_some_iff
#print axioms CnLaw.CorpusPosition.pinAt_none_iff
#print axioms CnLaw.CorpusPosition.current_editions_registered
#print axioms CnLaw.CorpusPosition.current_edition_commencement_boundaries

#print axioms CnLaw.CorpusPosition.security_section_headings_not_item_paths
#print axioms CnLaw.CorpusPosition.security_section_heading_boundaries

-- Civil Code Arts. 570–574: statutory deposit, collection and recovery
#print axioms CnLaw.Semantics.StatutoryDeposit.difficulty_required
#print axioms CnLaw.Semantics.StatutoryDeposit.listed_grounds
#print axioms CnLaw.Semantics.StatutoryDeposit.original_iff
#print axioms CnLaw.Semantics.StatutoryDeposit.sale_iff
#print axioms CnLaw.Semantics.StatutoryDeposit.original_effects
#print axioms CnLaw.Semantics.StatutoryDeposit.offer_is_insufficient
#print axioms CnLaw.Semantics.StatutoryDeposit.nonconforming_rejected
#print axioms CnLaw.Semantics.StatutoryDeposit.death_does_not_cancel_notice
#print axioms CnLaw.Semantics.StatutoryDeposit.collection_iff
#print axioms CnLaw.Semantics.StatutoryDeposit.state_destination_iff
#print axioms CnLaw.Semantics.StatutoryDeposit.expiry_recovery_iff
#print axioms CnLaw.Semantics.EnforcementLimitation.anchor_unspecified
#print axioms CnLaw.Semantics.EnforcementLimitation.anchor_single
#print axioms CnLaw.Semantics.EnforcementLimitation.anchor_le_iff
#print axioms CnLaw.Semantics.EnforcementLimitation.earlier_dates
#print axioms CnLaw.Semantics.EnforcementLimitation.earlier_head
#print axioms CnLaw.Semantics.EnforcementLimitation.deadline_iff
#print axioms CnLaw.Semantics.EnforcementLimitation.deadline_missing_iff
#print axioms CnLaw.Semantics.EnforcementLimitation.unresolved_deadline
#print axioms CnLaw.Semantics.EnforcementLimitation.filing_comparison
#print axioms CnLaw.Semantics.EnforcementLimitation.on_last_day
#print axioms CnLaw.Semantics.EnforcementLimitation.must_accept
#print axioms CnLaw.Semantics.EnforcementLimitation.refusal_iff
#print axioms CnLaw.Semantics.EnforcementLimitation.unresolved_review_iff
#print axioms CnLaw.Semantics.EnforcementLimitation.after_deadline
#print axioms CnLaw.Semantics.EnforcementLimitation.reversal_scope
#print axioms CnLaw.Semantics.EnforcementLimitation.reversal_open
#print axioms CnLaw.Semantics.CivilTimeLimits.after_cutoff_later
#print axioms CnLaw.Semantics.CivilTimeLimits.cutoff_day_needs_clock
#print axioms CnLaw.Semantics.StatutoryDeposit.waiver_recovery_iff
#print axioms CnLaw.Semantics.StatutoryDeposit.late_waiver_has_no_effect
#print axioms CnLaw.Semantics.StatutoryDeposit.waiver_on_cutoff_day
#print axioms CnLaw.Semantics.StatutoryDeposit.expiry_boundary
#print axioms CnLaw.Semantics.StatutoryDeposit.timely_exercise_prevents_disposition
#print axioms CnLaw.Semantics.StatutoryDeposit.missing_calendar
#print axioms CnLaw.Semantics.StatutoryDeposit.invalid_date_order
#print axioms CnLaw.Semantics.StatutoryDeposit.hundred_units

-- 债权转让后的抵销依据（《民法典》第549条）
#print axioms CnLaw.Semantics.AssignedClaimSetoff.notice_basis_supported_iff
#print axioms CnLaw.Semantics.AssignedClaimSetoff.notice_basis_excluded_iff
#print axioms CnLaw.Semantics.AssignedClaimSetoff.art549_supported_iff
#print axioms CnLaw.Semantics.AssignedClaimSetoff.art549_excluded_iff
#print axioms CnLaw.Semantics.AssignedClaimSetoff.art549_pending_iff
#print axioms CnLaw.Semantics.AssignedClaimSetoff.maturity_boundary_example

-- Civil Code Book III: earnest-money cap, principal split, and remedies
#print axioms CnLaw.Semantics.ContractDeposit.deposit_split_conserved
#print axioms CnLaw.Semantics.ContractDeposit.effective_deposit_bounds
#print axioms CnLaw.Semantics.ContractDeposit.effective_deposit_below_cap
#print axioms CnLaw.Semantics.ContractDeposit.effective_deposit_saturated
#print axioms CnLaw.Semantics.ContractDeposit.effective_deposit_monotone
#print axioms CnLaw.Semantics.ContractDeposit.effective_deposit_zero_delivery
#print axioms CnLaw.Semantics.ContractDeposit.receiver_return_principal_split
#print axioms CnLaw.Semantics.ContractDeposit.deposit_net_relief_eq_max
#print axioms CnLaw.Semantics.ContractDeposit.deposit_net_relief_when_loss_covered
#print axioms CnLaw.Semantics.ContractDeposit.deposit_net_relief_when_loss_exceeds
#print axioms CnLaw.Semantics.ContractDeposit.remedy_choice_no_stacking
#print axioms CnLaw.Semantics.ContractDeposit.liquidated_damages_choice
#print axioms CnLaw.Semantics.ContractDeposit.actual_delivery_changes_agreed_amount
#print axioms CnLaw.Semantics.ContractDeposit.deposit_cap_one_cent_boundaries
#print axioms CnLaw.Semantics.ContractDeposit.deposit_fractional_cent_preserved
#print axioms CnLaw.Semantics.ContractDeposit.excess_not_doubled
#print axioms CnLaw.Semantics.ContractDeposit.relief_comparison_excludes_principal

-- Civil Code ordinary payment allocation: separate Articles 560 and 561 models
#print axioms CnLaw.Semantics.ContractDebtAllocation.allocationFor_supported_iff
#print axioms CnLaw.Semantics.ContractDebtAllocation.agreement_requires_review
#print axioms CnLaw.Semantics.ContractDebtAllocation.unconfirmed_case_requires_review
#print axioms CnLaw.Semantics.ContractDebtAllocation.unconfirmed_statutory_order_requires_review
#print axioms CnLaw.Semantics.ContractDebtAllocation.designation_overrides_statutory_order
#print axioms CnLaw.Semantics.ContractDebtAllocation.designation_excess_requires_review
#print axioms CnLaw.Semantics.ContractDebtAllocation.less_security_first
#print axioms CnLaw.Semantics.ContractDebtAllocation.heavier_burden_first
#print axioms CnLaw.Semantics.ContractDebtAllocation.earlier_due_first
#print axioms CnLaw.Semantics.ContractDebtAllocation.equal_priority_is_proportional
#print axioms CnLaw.Semantics.ContractDebtAllocation.confirmed_statutory_route
#print axioms CnLaw.Semantics.ContractDebtAllocation.allocation_denominator_positive
#print axioms CnLaw.Semantics.ContractDebtAllocation.zero_balances_leave_payment_unapplied
#print axioms CnLaw.Semantics.ContractDebtAllocation.allocation_conserved
#print axioms CnLaw.Semantics.ContractDebtAllocation.payment_accounted_for
#print axioms CnLaw.Semantics.ContractDebtAllocation.allocation_no_overpayment
#print axioms CnLaw.Semantics.ContractDebtAllocation.first_priority_not_bypassed
#print axioms CnLaw.Semantics.ContractDebtAllocation.second_priority_not_bypassed
#print axioms CnLaw.Semantics.ContractDebtAllocation.allocation_monotone_payment
#print axioms CnLaw.Semantics.ContractDebtAllocation.proportional_swap
#print axioms CnLaw.Semantics.ContractDebtAllocation.proportional_ratio
#print axioms CnLaw.Semantics.ContractDebtAllocation.proportional_ordinary_example
#print axioms CnLaw.Semantics.ContractDebtAllocation.fractional_fen_preserved
#print axioms CnLaw.Semantics.ContractDebtAllocation.priority_dimension_examples
#print axioms CnLaw.Semantics.ContractDebtAllocation.designation_and_review_examples
#print axioms CnLaw.Semantics.CreditorSubrogation.known_inaction_is_permissive
#print axioms CnLaw.Semantics.CreditorSubrogation.wage_protected_iff
#print axioms CnLaw.Semantics.CreditorSubrogation.wage_one_fen
#print axioms CnLaw.Semantics.CreditorSubrogation.personal_right_excluded
#print axioms CnLaw.Semantics.CreditorSubrogation.ordinary_limit
#print axioms CnLaw.Semantics.CreditorSubrogation.unknown_wage_reserve
#print axioms CnLaw.Semantics.CreditorSubrogation.preservation_destinations
#print axioms CnLaw.Semantics.CreditorSubrogation.eligible_le_balance
#print axioms CnLaw.Semantics.CreditorSubrogation.receipts_conserve_both
#print axioms CnLaw.Semantics.CreditorSubrogation.cumulative_receipt_limit
#print axioms CnLaw.Semantics.CreditorSubrogation.collection_requires_ordinary
#print axioms CnLaw.Semantics.CreditorSubrogation.protected_wage_receipt
#print axioms CnLaw.Semantics.CreditorSubrogation.shares_conserve
#print axioms CnLaw.Semantics.CreditorSubrogation.two_debts_example

#print axioms CnLaw.Semantics.ContractPayment.statutoryAllocation_iff
#print axioms CnLaw.Semantics.ContractPayment.statutoryAllocation_none_iff
#print axioms CnLaw.Semantics.ContractPayment.allocation_total
#print axioms CnLaw.Semantics.ContractPayment.allocation_bounds
#print axioms CnLaw.Semantics.ContractPayment.component_conservation
#print axioms CnLaw.Semantics.ContractPayment.payment_conservation
#print axioms CnLaw.Semantics.ContractPayment.remaining_total
#print axioms CnLaw.Semantics.ContractPayment.fees_before_interest_and_principal
#print axioms CnLaw.Semantics.ContractPayment.interest_before_principal
#print axioms CnLaw.Semantics.ContractPayment.principal_payment_iff
#print axioms CnLaw.Semantics.ContractPayment.allocation_monotone
#print axioms CnLaw.Semantics.ContractPayment.remaining_antitone
#print axioms CnLaw.Semantics.ContractPayment.remaining_after_split_payment
#print axioms CnLaw.Semantics.ContractPayment.allocation_after_split_payment
#print axioms CnLaw.Semantics.ContractPayment.unapplied_after_split_payment
#print axioms CnLaw.Semantics.ContractPayment.zero_payment
#print axioms CnLaw.Semantics.ContractPayment.full_payment
#print axioms CnLaw.Semantics.ContractPayment.payment_example
#print axioms CnLaw.Semantics.ContractPayment.priority_one_cent_boundaries
#print axioms CnLaw.Semantics.ContractPayment.payoff_one_cent_boundary

-- 不当得利返还与损失赔偿依据（《民法典》第985–987条）
#print axioms CnLaw.Semantics.UnjustEnrichment.art986_exemption_iff
#print axioms CnLaw.Semantics.UnjustEnrichment.restitution_available_iff
#print axioms CnLaw.Semantics.UnjustEnrichment.restitution_pending_iff
#print axioms CnLaw.Semantics.UnjustEnrichment.art987_loss_grounds
#print axioms CnLaw.Semantics.UnjustEnrichment.exhausted_benefit_boundary
#print axioms CnLaw.Semantics.UnjustEnrichment.existing_benefit_pending_knowledge

-- 《民法典》第 278 条业主表决的数量门槛
#print axioms CnLaw.Semantics.OwnersVoting.enhanced_matters_iff
#print axioms CnLaw.Semantics.OwnersVoting.numerical_result_true_iff
#print axioms CnLaw.Semantics.OwnersVoting.invalid_input_returns_none
#print axioms CnLaw.Semantics.OwnersVoting.quorum_requires_positive_participation
#print axioms CnLaw.Semantics.OwnersVoting.acceptance_requires_both_quorums
#print axioms CnLaw.Semantics.OwnersVoting.enhanced_consent_implies_ordinary
#print axioms CnLaw.Semantics.OwnersVoting.enhanced_thresholds_imply_ordinary
#print axioms CnLaw.Semantics.OwnersVoting.approvals_monotone
#print axioms CnLaw.Semantics.OwnersVoting.quorum_includes_two_thirds
#print axioms CnLaw.Semantics.OwnersVoting.ordinary_excludes_one_half
#print axioms CnLaw.Semantics.OwnersVoting.enhanced_includes_three_quarters
#print axioms CnLaw.Semantics.OwnersVoting.use_and_raise_funds_differ
#print axioms CnLaw.Semantics.OwnersVoting.consent_boundary_examples
#print axioms CnLaw.Semantics.OwnersVoting.participation_boundary_examples
#print axioms CnLaw.Semantics.OwnersVoting.total_denominator_rejects_eligible_votes
#print axioms CnLaw.Semantics.OwnersVoting.owners_only_check_is_insufficient
#print axioms CnLaw.Semantics.OwnersVoting.area_only_check_is_insufficient
#print axioms CnLaw.Semantics.OwnersVoting.increased_participation_can_change_result
#print axioms CnLaw.Semantics.OwnersVoting.invalid_input_examples
#print axioms CnLaw.Semantics.OwnersVoting.numerical_result_none_iff
#print axioms CnLaw.Semantics.OwnersVoting.numerical_result_false_iff
-- Private Lending Judicial Interpretation (2020 2nd Amendment) Arts. 24–29
#print axioms CnLaw.Semantics.PrivateLending.termInterest_agreed
#print axioms CnLaw.Semantics.PrivateLending.termInterest_agreed_600
#print axioms CnLaw.Semantics.PrivateLending.overdueInterestAt_after_default
#print axioms CnLaw.Semantics.PrivateLending.overdueInterest_statutory_iff
#print axioms CnLaw.Semantics.PrivateLending.overdueInterest_agreement_regressions
#print axioms CnLaw.Semantics.PrivateLending.termInterest_evidence_iff
#print axioms CnLaw.Semantics.PrivateLending.overdueInterest_no_claim
#print axioms CnLaw.Semantics.PrivateLending.overdueInterest_before_default
#print axioms CnLaw.Semantics.PrivateLending.overdueInterest_first_day

-- Owner roll and delivered paper ballots: local silence rules.
#print axioms CnLaw.Semantics.OwnersBallots.area_source_priority
#print axioms CnLaw.Semantics.OwnersBallots.missing_area_iff
#print axioms CnLaw.Semantics.OwnersBallots.same_voter_preserves_area
#print axioms CnLaw.Semantics.OwnersBallots.missing_evidence_blocks_count
#print axioms CnLaw.Semantics.OwnersBallots.before_deadline
#print axioms CnLaw.Semantics.OwnersBallots.abstention_and_silence
#print axioms CnLaw.Semantics.OwnersBallots.missing_silence_rule
#print axioms CnLaw.Semantics.OwnersBallots.title_grouping_example
#print axioms CnLaw.Semantics.OwnersBallots.incomplete_register_examples
#print axioms CnLaw.Semantics.OwnersBallots.renewal_register_counts
#print axioms CnLaw.Semantics.OwnersBallots.three_renewal_tallies
#print axioms CnLaw.Semantics.OwnersBallots.unequal_areas_and_unresolved_majorities
#print axioms CnLaw.Semantics.OwnersBallots.paper_majority_conflict
#print axioms CnLaw.Semantics.OwnersBallots.renewal_decisions

-- Civil Code Arts. 282–283 and condominium ownership interpretation Art. 14(2)
#print axioms CnLaw.Semantics.CommonIncome.net_income_iff
#print axioms CnLaw.Semantics.CommonIncome.net_review_iff
#print axioms CnLaw.Semantics.CommonIncome.cost_boundaries
#print axioms CnLaw.Semantics.CommonIncome.allocation_iff
#print axioms CnLaw.Semantics.CommonIncome.agreed_allocation
#print axioms CnLaw.Semantics.CommonIncome.area_fallback
#print axioms CnLaw.Semantics.CommonIncome.pending_blocks
#print axioms CnLaw.Semantics.CommonIncome.invalid_inputs_block
#print axioms CnLaw.Semantics.CommonIncome.full_allocation_boundary
#print axioms CnLaw.Semantics.CommonIncome.conservation
#print axioms CnLaw.Semantics.CommonIncome.use_claim_iff
#print axioms CnLaw.Semantics.CommonIncome.unassessed_cost_claim
#print axioms CnLaw.Semantics.CommonIncome.elevator_example
#print axioms CnLaw.Semantics.CommonIncome.one_fen_example

-- Private Lending Judicial Interpretation (2020 2nd Amendment) Arts. 25-27, 29
#print axioms CnLaw.Semantics.PrivateLending.art25_protected_le_bounds
#print axioms CnLaw.Semantics.PrivateLending.art25_protected_eq_agreed_iff
#print axioms CnLaw.Semantics.PrivateLending.art26_actual_principal_some_iff
#print axioms CnLaw.Semantics.PrivateLending.art26_actual_principal_none_of_ge
#print axioms CnLaw.Semantics.PrivateLending.art26_pre_deduction_exceeds_four_lpr_cap
#print axioms CnLaw.Semantics.PrivateLending.art27_single_period_no_gap
#print axioms CnLaw.Semantics.PrivateLending.art27_compound_strictly_exceeds_simple_cap
#print axioms CnLaw.Semantics.PrivateLending.art27_supported_le_simple_cap
#print axioms CnLaw.Semantics.PrivateLending.art27_two_period_concrete_100k
#print axioms CnLaw.Semantics.PrivateLending.art29_none_components
#print axioms CnLaw.Semantics.PrivateLending.art29_total_capped_at_four_lpr
#print axioms CnLaw.Semantics.PrivateLending.art29_monotone
#print axioms CnLaw.Semantics.PrivateLending.art26_art29_concrete_anchor
#print axioms CnLaw.Semantics.PrivateLending.termRateFinding_preserves_raw
#print axioms CnLaw.Semantics.PrivateLending.termInterestWithFinding_unresolved
#print axioms CnLaw.Semantics.PrivateLending.overdueInterestAtWithFinding_unresolved
#print axioms CnLaw.Semantics.PrivateLending.overdueInterestAtWithFinding_priority
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art70_none_when_served_ge_prior
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art71_none_when_served_ge_prior
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art70_art71_agree_when_unserved
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art70_outcome_well_formed
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art71_outcome_well_formed
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art71_total_lower_ge_art70
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art71_total_upper_ge_art70_when_no_threshold_drop
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art71_total_upper_strictly_below_art70_inversion
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art70_vs_art71_concrete_exceeds_cap
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art70_vs_art71_concrete_35y_inversion
#print axioms CnLaw.Semantics.CriminalSentenceMerge.art70_vs_art71_concrete_boundary_and_none

-- 《民法典》第 414 条第 1 款两笔抵押权清偿顺位与精确分配
-- Insurance Law (2015 edition), Article 56(2), (4).
#print axioms CnLaw.Generated.insurance_law_2015_article_56_numbering_ok
#print axioms CnLaw.Generated.insurance_law_2015_article_56_increasing_ok
#print axioms CnLaw.Semantics.DoubleInsurance.regime_routes
#print axioms CnLaw.Semantics.DoubleInsurance.roster_routes
#print axioms CnLaw.Semantics.DoubleInsurance.zero_value_with_cover
#print axioms CnLaw.Semantics.DoubleInsurance.three_equal_awards
#print axioms CnLaw.Semantics.DoubleInsurance.three_unequal_awards
#print axioms CnLaw.Semantics.DoubleInsurance.incomplete_pairs_pending
#print axioms CnLaw.Semantics.DoubleInsurance.invalid_ledger
#print axioms CnLaw.Semantics.DoubleInsurance.outside_definition
#print axioms CnLaw.Semantics.DoubleInsurance.equality_excluded
#print axioms CnLaw.Semantics.DoubleInsurance.missing_facts
#print axioms CnLaw.Semantics.DoubleInsurance.missing_indemnity
#print axioms CnLaw.Semantics.DoubleInsurance.cap_all_terms
#print axioms CnLaw.Semantics.DoubleInsurance.within_ceiling_routes
#print axioms CnLaw.Semantics.DoubleInsurance.insurer_share
#print axioms CnLaw.Semantics.DoubleInsurance.statutory_conserves
#print axioms CnLaw.Semantics.DoubleInsurance.two_insurer_awards
#print axioms CnLaw.Semantics.DoubleInsurance.definition_boundaries
#print axioms CnLaw.Semantics.DoubleInsurance.fractional_fen
#print axioms CnLaw.Semantics.DoubleInsurance.zero_and_ceiling
#print axioms CnLaw.Semantics.DoubleInsurance.conflicting_interests
#print axioms CnLaw.Semantics.DoubleInsurance.missing_interest
#print axioms CnLaw.Semantics.DoubleInsurance.policyholder_invariant
#print axioms CnLaw.Semantics.DoubleInsurance.interest_settlement_routes
#print axioms CnLaw.Semantics.DoubleInsurance.single_contract_excluded
#print axioms CnLaw.Semantics.DoubleInsurance.missing_policy_count
#print axioms CnLaw.Semantics.DoubleInsurance.coinsurance_contract_routes
#print axioms CnLaw.Semantics.DoubleInsurance.contract_count_ledger_boundaries

#print axioms CnLaw.Semantics.MortgagePriority.earlier_registration_first
#print axioms CnLaw.Semantics.MortgagePriority.later_registration_second
#print axioms CnLaw.Semantics.MortgagePriority.registered_before_unregistered
#print axioms CnLaw.Semantics.MortgagePriority.unregistered_pair_proportional
#print axioms CnLaw.Semantics.MortgagePriority.same_registration_time_requires_review
#print axioms CnLaw.Semantics.MortgagePriority.registrationOrder_isSome_iff
#print axioms CnLaw.Semantics.MortgagePriority.distribute_eq_some_of_supported
#print axioms CnLaw.Semantics.MortgagePriority.distribute_none_iff
#print axioms CnLaw.Semantics.MortgagePriority.allocation_denominator_positive
#print axioms CnLaw.Semantics.MortgagePriority.zero_proceeds_allocate
#print axioms CnLaw.Semantics.MortgagePriority.full_claims_when_proceeds_cover_total
#print axioms CnLaw.Semantics.MortgagePriority.allocation_conserved
#print axioms CnLaw.Semantics.MortgagePriority.proceeds_accounted_for
#print axioms CnLaw.Semantics.MortgagePriority.allocation_no_overpayment
#print axioms CnLaw.Semantics.MortgagePriority.first_priority_not_bypassed
#print axioms CnLaw.Semantics.MortgagePriority.second_priority_not_bypassed
#print axioms CnLaw.Semantics.MortgagePriority.allocation_monotone_proceeds
#print axioms CnLaw.Semantics.MortgagePriority.proportional_swap
#print axioms CnLaw.Semantics.MortgagePriority.proportional_ratio
#print axioms CnLaw.Semantics.MortgagePriority.earlier_registered_distribution_example
#print axioms CnLaw.Semantics.MortgagePriority.unregistered_distribution_example
#print axioms CnLaw.Semantics.MortgagePriority.fractional_fen_preserved

-- 刑事诉讼法第 302–306 条：强制医疗
#print axioms CnLaw.Semantics.CompulsoryMedical.eligible_iff
#print axioms CnLaw.Semantics.CompulsoryMedical.no_future_danger_excludes
#print axioms CnLaw.Semantics.CompulsoryMedical.personal_danger_boundary
#print axioms CnLaw.Semantics.CompulsoryMedical.legal_aid_notice_iff
#print axioms CnLaw.Semantics.CompulsoryMedical.deadline_iff
#print axioms CnLaw.Semantics.CompulsoryMedical.duty_absent_iff
#print axioms CnLaw.Semantics.CompulsoryMedical.appraisal_alone_insufficient
#print axioms CnLaw.Semantics.CompulsoryMedical.report_iff
#print axioms CnLaw.Semantics.CompulsoryMedical.application_iff
#print axioms CnLaw.Semantics.CompulsoryMedical.application_independent
#print axioms CnLaw.Semantics.CompulsoryMedical.release_iff
#print axioms CnLaw.Semantics.CompulsoryMedical.assessment_only_triggers_report

-- 民法典第390条与担保制度解释第42条第1、2款
#print axioms CnLaw.Semantics.MortgageProceeds.sources
#print axioms CnLaw.Semantics.MortgageProceeds.excluded_iff
#print axioms CnLaw.Semantics.MortgageProceeds.rank_preserved
#print axioms CnLaw.Semantics.MortgageProceeds.deposit_iff
#print axioms CnLaw.Semantics.MortgageProceeds.exception_iff
#print axioms CnLaw.Semantics.MortgageProceeds.prior_payment_bar_iff
#print axioms CnLaw.Semantics.MortgageProceeds.no_payment_iff
#print axioms CnLaw.Semantics.MortgageProceeds.paid_too_early
#print axioms CnLaw.Semantics.MortgageProceeds.timing_unresolved
#print axioms CnLaw.Semantics.MortgageProceeds.missing_evidence
#print axioms CnLaw.Semantics.MortgageProceeds.receipt_boundary
#print axioms CnLaw.Semantics.MortgageProceeds.insurance_example

-- 民法典第406条与担保制度解释第43条
#print axioms CnLaw.Semantics.MortgageTransfer.source_paragraphs_live
#print axioms CnLaw.Semantics.MortgageTransfer.outside_iff
#print axioms CnLaw.Semantics.MortgageTransfer.contract_iff
#print axioms CnLaw.Semantics.MortgageTransfer.unregistered_iff
#print axioms CnLaw.Semantics.MortgageTransfer.knowledge_exception_iff
#print axioms CnLaw.Semantics.MortgageTransfer.support_iff
#print axioms CnLaw.Semantics.MortgageTransfer.payment_exception_iff
#print axioms CnLaw.Semantics.MortgageTransfer.registration_switch_iff
#print axioms CnLaw.Semantics.MortgageTransfer.scope_witness

-- Beneficial Ownership Measures, Article 3
#print axioms CnLaw.Semantics.BeneficialOwnership.exemption_iff
#print axioms CnLaw.Semantics.BeneficialOwnership.exemption_none_iff
#print axioms CnLaw.Semantics.BeneficialOwnership.capital_threshold
#print axioms CnLaw.Semantics.BeneficialOwnership.one_fen_boundary
-- 《民法典》第 414、415、416、456 条及《担保制度解释》第 57 条担保物权跨类竞合与超级优先权
#print axioms CnLaw.Semantics.SecurityPriority.lien_beats_all_non_lien_including_pmsi
#print axioms CnLaw.Semantics.SecurityPriority.pmsi_within_10_days_reverses_prior_floating_mortgage
#print axioms CnLaw.Semantics.SecurityPriority.pmsi_within_10_days_beats_pledge
#print axioms CnLaw.Semantics.SecurityPriority.pairwise_priority_antisymmetric
#print axioms CnLaw.Semantics.SecurityPriority.distribute_conserved_and_senior_first
#print axioms CnLaw.Semantics.SecurityPriority.pmsi_day10_vs_day11_cliff_concrete
#print axioms CnLaw.Semantics.SecurityPriority.cross_type_priority_matrix_concrete
#print axioms CnLaw.Semantics.SecurityPriority.pmsi_unregistered_loses_super_priority
#print axioms CnLaw.Semantics.SecurityPriority.unregistered_mortgages_pro_rata
#print axioms CnLaw.Semantics.SecurityPriority.pmsi_after_10_days_loses_to_prior_mortgage
#print axioms CnLaw.Semantics.SecurityPriority.multiple_pmsi_ordered_by_registration
#print axioms CnLaw.Semantics.SecurityPriority.lien_price_floating_three_claims
#print axioms CnLaw.Semantics.SecurityPriority.prior_floating_preference_iff
#print axioms CnLaw.Semantics.SecurityPriority.unresolved_registration_priority
#print axioms CnLaw.Semantics.SecurityPriority.pledge_pair_requires_separate_basis
-- 《刑法》第 78、79、81 条减刑与假释最低实际执行刑期及禁止假释边界
#print axioms CnLaw.Semantics.CriminalCommutationParole.ceilHalfMonths_exact_iff
#print axioms CnLaw.Semantics.CriminalCommutationParole.multi_round_commutation_never_breaches_half_floor
#print axioms CnLaw.Semantics.CriminalCommutationParole.art81_hard_bar_overrides_spc_approval
#print axioms CnLaw.Semantics.CriminalCommutationParole.art78_heavy_sentence_floor_ladder
#print axioms CnLaw.Semantics.CriminalCommutationParole.art78_odd_month_and_multi_round_concrete
#print axioms CnLaw.Semantics.CriminalCommutationParole.art81_violent_10y_cliff_concrete
#print axioms CnLaw.Semantics.CriminalCommutationParole.parole_none_when_served_missing
#print axioms CnLaw.Semantics.CriminalCommutationParole.parole_none_for_surveillance_and_detention
#print axioms CnLaw.Semantics.CriminalCommutationParole.art81_spc_waives_time_when_not_barred
#print axioms CnLaw.Semantics.CriminalCommutationParole.art81_recidivist_always_barred
#print axioms CnLaw.Semantics.CriminalCommutationParole.parole_outside_active_term
#print axioms CnLaw.Semantics.CriminalCommutationParole.parole_input_boundary_examples
-- 《民法典》第 585–588 条及《合同编通则解释》第 64、65 条违约金酌减与定金损失补足联动
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art64_exclusion_alone_does_not_change_award
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art65_high_reference_iff
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art65_reference_floor
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art585_decrease_award_iff
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art585_increase_award_iff
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art585_no_request_preserves_agreed
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art588_deposit_topup_eq_max
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art587_no_applicable_penalty
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art588_art65_optimal_remedy_flip_concrete
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art586_art588_deposit_cap_and_topup_concrete

-- Criminal Law, Articles 41, 44 and 47.
#print axioms CnLaw.Semantics.CriminalCustodyCredit.eligible_iff
#print axioms CnLaw.Semantics.CriminalCustodyCredit.eligible_nodup
#print axioms CnLaw.Semantics.CriminalCustodyCredit.conservation
#print axioms CnLaw.Semantics.CriminalCustodyCredit.remaining_antitone
#print axioms CnLaw.Semantics.CriminalCustodyCredit.additional_dates
#print axioms CnLaw.Semantics.CriminalCustodyCredit.same_dates
#print axioms CnLaw.Semantics.CriminalCustodyCredit.thresholds
#print axioms CnLaw.Semantics.CriminalCustodyCredit.zero_custody
#print axioms CnLaw.Semantics.CriminalCustodyCredit.zero_term
#print axioms CnLaw.Semantics.CriminalCustodyCredit.worked_examples

#print axioms CnLaw.Semantics.CivilTimeLimits.deadline_limited_by_both
#print axioms CnLaw.Semantics.CivilTimeLimits.five_year_cap_even_if_ground_learned_late
#print axioms CnLaw.Semantics.CivilTimeLimits.missing_relative_calendar
#print axioms CnLaw.Semantics.CivilTimeLimits.request_window
#print axioms CnLaw.Semantics.CivilTimeLimits.demand_does_not_exercise
#print axioms CnLaw.Semantics.CivilTimeLimits.timely_demand_restarts
#print axioms CnLaw.Semantics.CivilTimeLimits.late_demand_preserves_deadline
#print axioms CnLaw.Semantics.CivilTimeLimits.waiver_defeats_timely_request
#print axioms CnLaw.Semantics.CivilTimeLimits.expiry_consequences
#print axioms CnLaw.Semantics.CivilTimeLimits.march_claim_and_revocation

-- Mixed joint guarantees and guarantee periods
#print axioms CnLaw.Semantics.MixedJointGuarantee.art392_conserved_and_debtor_collateral_first
#print axioms CnLaw.Semantics.MixedJointGuarantee.art392_none_debtor_collateral_conserved
#print axioms CnLaw.Semantics.MixedJointGuarantee.art13_share_within_base
#print axioms CnLaw.Semantics.MixedJointGuarantee.art13_distinct_bases
#print axioms CnLaw.Semantics.MixedJointGuarantee.art13_loss_evidence
#print axioms CnLaw.Semantics.MixedJointGuarantee.art14_claim_assignment_cannot_bypass_art13
#print axioms CnLaw.Semantics.MixedJointGuarantee.art692_early_or_equal_resets_to_six_months
#print axioms CnLaw.Semantics.MixedJointGuarantee.art692_later_agreement_preserved
#print axioms CnLaw.Semantics.MixedJointGuarantee.art693_general_only_uses_debtor_proceedings
#print axioms CnLaw.Semantics.MixedJointGuarantee.art693_joint_only_uses_demand
#print axioms CnLaw.Semantics.MixedJointGuarantee.art693_first_action_boundary
#print axioms CnLaw.Semantics.MixedJointGuarantee.art693_absence_and_unknown
#print axioms CnLaw.Semantics.MixedJointGuarantee.art13_two_shares_conserved
#print axioms CnLaw.Semantics.MixedJointGuarantee.art694_general_trigger
#print axioms CnLaw.Semantics.MixedJointGuarantee.art694_joint_first_timely_request
#print axioms CnLaw.Semantics.MixedJointGuarantee.art694_requires_timely_action
#print axioms CnLaw.Semantics.MixedJointGuarantee.art18_balance_and_security
#print axioms CnLaw.Semantics.MixedJointGuarantee.art18_payment_forms_and_guard
#print axioms CnLaw.Semantics.MixedJointGuarantee.art694_art18_concrete
#print axioms CnLaw.Semantics.MixedJointGuarantee.art392_art13_art14_concrete
#print axioms CnLaw.Semantics.MixedJointGuarantee.art692_art693_period_concrete

-- Draft of 2026-08-28, separate from enacted law
#print axioms CnLaw.Research.BankruptcyDraft20260828.art81_amount_within_electorate
#print axioms CnLaw.Research.BankruptcyDraft20260828.art81_ineligible_excluded
#print axioms CnLaw.Research.BankruptcyDraft20260828.art81_absent_eligible_amount_boundary

#print axioms CnLaw.Semantics.Legislation.signatures_differ
#print axioms CnLaw.Semantics.Legislation.passage_iff
#print axioms CnLaw.Semantics.Legislation.attending_majority_can_fall_short

#print axioms CnLaw.Semantics.Legislation.invalid_vote_iff

#print axioms CnLaw.Semantics.Legislation.art2_rule_route_iff
#print axioms CnLaw.Semantics.Legislation.art2_repeal_same_scope
#print axioms CnLaw.Semantics.Legislation.reserved_route_iff
#print axioms CnLaw.Semantics.Legislation.art13_report_iff
#print axioms CnLaw.Semantics.Legislation.art13_continuation_iff
#print axioms CnLaw.Semantics.Legislation.enacted_subject_ends_for_every_actor

#print axioms CnLaw.Semantics.Legislation.joint_submission_routes
#print axioms CnLaw.Semantics.Legislation.recess_referral_actors
#print axioms CnLaw.Semantics.Legislation.npc_dispatch_boundary
#print axioms CnLaw.Semantics.Legislation.requested_briefing
#print axioms CnLaw.Semantics.Legislation.voting_text_after_both_inputs
#print axioms CnLaw.Semantics.Legislation.withdrawal_requires_consent_and_report
#print axioms CnLaw.Semantics.Legislation.mandate_boundary
#print axioms CnLaw.Semantics.Legislation.publication_requires_passage

#print axioms CnLaw.Semantics.Legislation.exception_preserves_invitation
#print axioms CnLaw.Semantics.Legislation.committee_notice_boundary
#print axioms CnLaw.Semantics.Legislation.ordinary_three_readings
#print axioms CnLaw.Semantics.Legislation.emergency_short_bill
#print axioms CnLaw.Semantics.Legislation.rejected_opinion_needs_feedback
#print axioms CnLaw.Semantics.Legislation.overlapping_consultation_duties
#print axioms CnLaw.Semantics.Legislation.ordinary_window_iff
#print axioms CnLaw.Semantics.Legislation.clause_vote_needs_further_decision
#print axioms CnLaw.Semantics.Legislation.deferred_bill_relisted
#print axioms CnLaw.Semantics.Legislation.two_years_opens_choice
#print axioms CnLaw.Semantics.Legislation.package_methods_equivalent

#print axioms CnLaw.Semantics.Legislation.request_and_competence_differ
#print axioms CnLaw.Semantics.Legislation.issued_requires_lawful_vote
#print axioms CnLaw.Semantics.Legislation.interpretation_complete_example
#print axioms CnLaw.Semantics.Legislation.new_facts_alone

-- 2023 Legislation Law, Arts. 55–97.
#print axioms CnLaw.Semantics.Legislation.Work.amendment_needs_comparison
#print axioms CnLaw.Semantics.Legislation.Work.rejection_by_congress
#print axioms CnLaw.Semantics.Legislation.Work.caption_faithful
#print axioms CnLaw.Semantics.Legislation.Work.overdue_unissued
#print axioms CnLaw.Semantics.Legislation.Work.issued_in_time
#print axioms CnLaw.Semantics.Legislation.Work.overdue_late_issue
#print axioms CnLaw.Semantics.Legislation.Work.unnumbered_iff_paragraph
#print axioms CnLaw.Semantics.Legislation.AdministrativeRegulations.reservation_controls
#print axioms CnLaw.Semantics.Legislation.AdministrativeRegulations.enacted_reserved_subject_closed
#print axioms CnLaw.Semantics.Legislation.AdministrativeRegulations.publication_exception_preserves_consultation
#print axioms CnLaw.Semantics.Legislation.AdministrativeRegulations.defense_orders
#print axioms CnLaw.Semantics.Legislation.AdministrativeRegulations.chapter_three_reference_iff
#print axioms CnLaw.Semantics.Legislation.AdministrativeRegulations.gazette_alternative
#print axioms CnLaw.Semantics.Legislation.AdministrativeRegulations.expired_decision
#print axioms CnLaw.Semantics.Legislation.LocalLegislation.city_override_excludes
#print axioms CnLaw.Semantics.Legislation.LocalLegislation.reserved_matter_excluded
#print axioms CnLaw.Semantics.Legislation.LocalLegislation.approval_deadline_boundary
#print axioms CnLaw.Semantics.Legislation.LocalLegislation.invalid_approval_iff
#print axioms CnLaw.Semantics.Legislation.LocalLegislation.displacement_boundary
#print axioms CnLaw.Semantics.Legislation.LocalLegislation.zone_outside
#print axioms CnLaw.Semantics.Legislation.LocalLegislation.protected_targets
#print axioms CnLaw.Semantics.Legislation.LocalLegislation.announcement_requires_approval
#print axioms CnLaw.Semantics.Legislation.Rules.departmental_implies_personal_safeguard
#print axioms CnLaw.Semantics.Legislation.Rules.unilateral_boundary
#print axioms CnLaw.Semantics.Legislation.Rules.mature_matter_requires_local_regulation
#print axioms CnLaw.Semantics.Legislation.Rules.local_request_iff
#print axioms CnLaw.Semantics.Legislation.Rules.two_year_boundary
#print axioms CnLaw.Semantics.Legislation.Rules.mayor_signs_iff

#print axioms CnLaw.Semantics.Legislation.Supervision.constitutional_supremacy
#print axioms CnLaw.Semantics.Legislation.Supervision.peer_scopes_independent
#print axioms CnLaw.Semantics.Legislation.Supervision.residual_thresholds
#print axioms CnLaw.Semantics.Legislation.Supervision.departmental_routes
#print axioms CnLaw.Semantics.Legislation.Supervision.rule_conflict_alone_insufficient
#print axioms CnLaw.Semantics.Legislation.Supervision.grant_revocation_requires_necessity
#print axioms CnLaw.Semantics.Legislation.Supervision.local_supervisors_differ
#print axioms CnLaw.Semantics.Legislation.Supervision.filing_days_iff
#print axioms CnLaw.Semantics.Legislation.Supervision.filing_boundary
#print axioms CnLaw.Semantics.Legislation.Supervision.missing_grant_recipient
#print axioms CnLaw.Semantics.Legislation.Supervision.city_rule_needs_all

#print axioms CnLaw.Semantics.Legislation.RecordReview.only_designated_bodies_make_requests
#print axioms CnLaw.Semantics.Legislation.RecordReview.suggestion_referral
#print axioms CnLaw.Semantics.Legislation.RecordReview.targeted_requires_filing_and_need
#print axioms CnLaw.Semantics.Legislation.RecordReview.reply_window
#print axioms CnLaw.Semantics.Legislation.RecordReview.closure_requires_compliance
#print axioms CnLaw.Semantics.Legislation.RecordReview.escalation_requires_refusal
#print axioms CnLaw.Semantics.Legislation.RecordReview.decision_requires_referral
#print axioms CnLaw.Semantics.Legislation.RecordReview.publication_cannot_replace_feedback
#print axioms CnLaw.Semantics.Legislation.RecordReview.both_tracks_transfer
#print axioms CnLaw.Semantics.Legislation.RecordReview.military_scope
#print axioms CnLaw.Semantics.Legislation.RecordReview.lower_court_excluded
#print axioms CnLaw.Semantics.Legislation.RecordReview.art48_requires_referral
#print axioms CnLaw.Semantics.Legislation.RecordReview.edition_starts_differ

#print axioms CnLaw.Semantics.Legislation.Supervision.missing_iff
#print axioms CnLaw.Semantics.Legislation.Supervision.no_route_without_conflict
#print axioms CnLaw.Semantics.Legislation.RecordReview.feedback_scope

#print axioms CnLaw.Semantics.CriminalLaw.longest_le_iff
#print axioms CnLaw.Semantics.CriminalLaw.longest_le_sum
#print axioms CnLaw.Semantics.CriminalApplicability.age_bands
#print axioms CnLaw.Semantics.CriminalApplicability.lower_band_requires_approval
#print axioms CnLaw.Semantics.CriminalApplicability.lower_band_injury
#print axioms CnLaw.Semantics.CriminalApplicability.listed_injury_needs_harm
#print axioms CnLaw.Semantics.CriminalApplicability.guardian_only_under_sixteen
#print axioms CnLaw.Semantics.CriminalApplicability.birthday_boundaries
#print axioms CnLaw.Semantics.CriminalApplicability.senior_boundary
#print axioms CnLaw.Semantics.CriminalApplicability.same_day_requires_order
#print axioms CnLaw.Semantics.CriminalApplicability.complaint_last_day
#print axioms CnLaw.Semantics.CriminalApplicability.bodies_differ
#print axioms CnLaw.Semantics.CriminalApplicability.exception_overrides_expiry
#print axioms CnLaw.Semantics.CriminalApplicability.limitation_invalid
#print axioms CnLaw.Semantics.CriminalApplicability.evidence_at_deadline
#print axioms CnLaw.Semantics.CriminalApplicability.investigation_and_complaint_are_independent
#print axioms CnLaw.Semantics.CriminalApplicability.final_judgment_preserved
#print axioms CnLaw.Semantics.CriminalApplicability.no_retroactive_incrimination
#print axioms CnLaw.Semantics.CriminalApplicability.favorable_iff
#print axioms CnLaw.Semantics.CriminalApplicability.equal_band_uses_former
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.empty_range_iff
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.finite_range_spec
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.finite_range_nonempty
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.fixed_range_agrees
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.caps_for_detention_control
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.plan_invalid_iff
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.groups_partition
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.groups_disjoint
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.life_absorbs_term
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.capital_absorbs_life
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.fixed_absorbs_detention_preserves_control
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.detention_then_control
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.mixed_example
#print axioms CnLaw.Semantics.CriminalApplicability.complaint_only_changes_across_editions
#print axioms CnLaw.Search.vote_denominator_witness
#print axioms CnLaw.Search.adjacent_bonus_inversions
#print axioms CnLaw.Semantics.CriminalApplicability.different_days_govern
#print axioms CnLaw.Semantics.CriminalApplicability.measure_without_evasion
#print axioms CnLaw.Semantics.CriminalApplicability.old_measure_and_evasion

#print axioms CnLaw.Generated.civil_code_general_numbering_ok
#print axioms CnLaw.Generated.civil_code_general_increasing_ok
#print axioms CnLaw.Semantics.DeclarationOfDeath.ordinary_application_iff
#print axioms CnLaw.Semantics.DeclarationOfDeath.accident_application_iff
#print axioms CnLaw.Semantics.DeclarationOfDeath.competing_applications_iff
#print axioms CnLaw.Semantics.DeclarationOfDeath.succession_dates
#print axioms CnLaw.Semantics.DeclarationOfDeath.accident_date_independent_of_judgment
#print axioms CnLaw.Semantics.DeclarationOfDeath.application_boundaries

#print axioms CnLaw.Generated.civil_code_personality_numbering_ok
#print axioms CnLaw.Generated.civil_code_personality_increasing_ok
#print axioms CnLaw.Semantics.OnlineReturns.shipment_sequence
#print axioms CnLaw.Semantics.OnlineReturns.dispatch_after_notice_deadline
#print axioms CnLaw.Semantics.OnlineReturns.express_promise
#print axioms CnLaw.Semantics.OnlineReturns.four_statutory_exclusions
#print axioms CnLaw.Semantics.OnlineReturns.generic_terms_do_not_exclude
#print axioms CnLaw.Semantics.OnlineReturns.per_order_confirmation
#print axioms CnLaw.Semantics.OnlineReturns.default_does_not_confirm
#print axioms CnLaw.Semantics.OnlineReturns.inspection_preserves_eligibility
#print axioms CnLaw.Semantics.OnlineReturns.seventh_and_eighth
#print axioms CnLaw.Semantics.OnlineReturns.missing_calendar
#print axioms CnLaw.Semantics.OnlineReturns.adjusted_last_day
#print axioms CnLaw.Semantics.OnlineReturns.no_seller_receipt
#print axioms CnLaw.Semantics.OnlineReturns.refund_price_clock_and_freight
#print axioms CnLaw.Semantics.OnlineReturns.two_clocks_example
#print axioms CnLaw.Semantics.OnlineReturns.holiday_and_independent_clocks

#print axioms CnLaw.Semantics.PortraitLicence.fixed_term_iff
#print axioms CnLaw.Semantics.PortraitLicence.indefinite_either_party
#print axioms CnLaw.Semantics.PortraitLicence.exercise_requires_both
#print axioms CnLaw.Semantics.PortraitLicence.compensation_iff
#print axioms CnLaw.Semantics.PortraitLicence.distinct_analogies
#print axioms CnLaw.Semantics.PortraitLicence.notice_and_loss_examples

#print axioms CnLaw.RulePair.conflict_iff
#print axioms CnLaw.RulePair.blocked_has_no_effect
#print axioms CnLaw.Semantics.ExceptionCases.expiry_routes
#print axioms CnLaw.Semantics.ExceptionCases.extension_has_own_premises
#print axioms CnLaw.Semantics.ExceptionCases.priority_restores_expiry
#print axioms CnLaw.Semantics.ExceptionCases.historical_conflict_iff
#print axioms CnLaw.Semantics.ExceptionCases.corrected_pair_consistent
#print axioms CnLaw.Search.expiry_exception_witness
#print axioms CnLaw.Search.archived_and_corrected_witness

#print axioms CnLaw.Generated.civil_code_family_numbering_ok
#print axioms CnLaw.Generated.civil_code_family_increasing_ok
#print axioms CnLaw.Semantics.DivorceRegistration.distinct_windows
#print axioms CnLaw.Semantics.DivorceRegistration.uncertified_if_withdrawn
#print axioms CnLaw.Semantics.DivorceRegistration.timely_filing_prevents_lapse
#print axioms CnLaw.Semantics.DivorceRegistration.late_without_joint_filing
#print axioms CnLaw.Semantics.DivorceRegistration.actual_withdrawal_precludes_deemed
#print axioms CnLaw.Semantics.DivorceRegistration.certificate_iff
#print axioms CnLaw.Semantics.DivorceRegistration.calendar_boundaries
#print axioms CnLaw.Semantics.SpousalJointDebt.art1064_common_intent
#print axioms CnLaw.Semantics.SpousalJointDebt.art1064_daily_needs
#print axioms CnLaw.Semantics.SpousalJointDebt.art1064_beyond_daily_supported_iff
#print axioms CnLaw.Semantics.SpousalJointDebt.art1064_beyond_daily_not_established_iff
#print axioms CnLaw.Semantics.SpousalJointDebt.art1064_beyond_daily_evidence_pending_iff
#print axioms CnLaw.Semantics.SpousalJointDebt.art1064_needs_scope_unresolved
#print axioms CnLaw.Semantics.SpousalJointDebt.art34_ground_controls
#print axioms CnLaw.Semantics.SpousalJointDebt.art34_review_unresolved
#print axioms CnLaw.Semantics.SpousalJointDebt.joint_business_evidence_boundary
#print axioms CnLaw.Semantics.SpousalJointDebt.joint_business_evidence_pending_boundary

#print axioms CnLaw.Generated.civil_code_tort_numbering_ok
#print axioms CnLaw.Generated.civil_code_tort_increasing_ok
#print axioms CnLaw.Semantics.MultipleTortfeasors.requires_multiple
#print axioms CnLaw.Semantics.MultipleTortfeasors.dangerous_acts_identification
#print axioms CnLaw.Semantics.MultipleTortfeasors.independent_sufficiency_controls
#print axioms CnLaw.Semantics.MultipleTortfeasors.separate_acts_fallback
#print axioms CnLaw.Semantics.MultipleTortfeasors.equal_fraction_only_on_fallback
#print axioms CnLaw.Semantics.MultipleTortfeasors.group_boundaries

-- 企业职工年休假折算（实施办法第5、12条）
#print axioms CnLaw.Semantics.AnnualLeave.termination_pay_exact
#print axioms CnLaw.Semantics.AnnualLeave.termination_pay_zero_iff
#print axioms CnLaw.Semantics.AnnualLeave.termination_accounted_days
#print axioms CnLaw.Semantics.AnnualLeave.full_common_year
#print axioms CnLaw.Semantics.AnnualLeave.five_day_band_split
#print axioms CnLaw.Semantics.AnnualLeave.five_day_band_exact_cuts
#print axioms CnLaw.Semantics.AnnualLeave.five_day_band_split_when_full_prorated_leave
#print axioms CnLaw.Semantics.AnnualLeave.split_151_214

#print axioms CnLaw.Generated.civil_code_supplementary_numbering_ok
#print axioms CnLaw.Generated.civil_code_supplementary_increasing_ok
#print axioms CnLaw.Semantics.CivilCodeSupplement.exact_endpoint
#print axioms CnLaw.Semantics.CivilCodeSupplement.endpoint_wording
#print axioms CnLaw.Semantics.CivilCodeSupplement.within_iff
#print axioms CnLaw.Semantics.CivilCodeSupplement.exceeds_iff
#print axioms CnLaw.Semantics.CivilCodeSupplement.repeal_iff
#print axioms CnLaw.Semantics.CivilCodeSupplement.nine_distinct_repeals
#print axioms CnLaw.Semantics.CivilCodeSupplement.commencement_boundaries
#print axioms CnLaw.CivilCode.complete_numbering

#print axioms CnLaw.Interpretation.not_disagree_of_equivalent
#print axioms CnLaw.Interpretation.disagree_symmetric
#print axioms CnLaw.Interpretation.disjoint_domains_no_disagreement
#print axioms CnLaw.Interpretation.unverified_not_in_current
#print axioms CnLaw.Interpretation.superseded_not_in_current
#print axioms CnLaw.Interpretation.counterfactual_not_in_current
#print axioms CnLaw.Interpretation.robustOn_not_vacuous_nil
#print axioms CnLaw.Interpretation.single_branch_failure_refutes_robustOn
#print axioms CnLaw.Interpretation.non_current_branch_isolated
#print axioms CnLaw.Interpretation.out_of_scope_branch_isolated
#print axioms CnLaw.Interpretation.authority_activeOn_before_start_false
#print axioms CnLaw.Interpretation.authority_activeOn_after_end_false
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_samr2026_active_boundaries
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_samr2026_not_applicable_before_effective_date
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_effective_equiv_ceil
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_effective_no_false_conflict
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_effective_unanimous_passes
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_effective_zero_remaining_false
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_effective_exceeds_remaining_false
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_effective_below_two_thirds_false
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_effective_threshold_boundary
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_charter_override_controls
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_voting_rights_independent_of_capital
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_branches_disagree_above_one_third
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_deadlock_not_robust

#print axioms CnLaw.Interpretation.conclusionAt_requires_eligible
#print axioms CnLaw.Interpretation.eligible_branch_refutes_conclusionAt
#print axioms CnLaw.Interpretation.inactive_source_not_eligible
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_older_registration_conclusion_open
#print axioms CnLaw.Semantics.CompanyLaw.art52_art66_registration_conclusion

-- Unified structural paths and provision-level validity (Issue #136)
#print axioms CnLaw.Sec.hasPath_nil
#print axioms CnLaw.Sec.hasPath_paragraph
#print axioms CnLaw.Sec.hasPath_positive
#print axioms CnLaw.Sec.hasPath_take
#print axioms CnLaw.Sec.hasPath_deep_mem
#print axioms CnLaw.Loc.structuralPath_hasPath
#print axioms CnLaw.DatedReference.pathPrefix_refl
#print axioms CnLaw.DatedReference.pathPrefix_length_le
#print axioms CnLaw.DatedReference.pathPrefix_same_length_eq
#print axioms CnLaw.DatedReference.ValidityScope.isExact_covers
#print axioms CnLaw.DatedReference.ValidityScope.covers_specificity_le
#print axioms CnLaw.DatedReference.ValidityScope.isExact_specificity
#print axioms CnLaw.DatedReference.ValidityScope.covers_same_specificity_eq
#print axioms CnLaw.DatedReference.ProvisionWindow.statusAt_before_begins
#print axioms CnLaw.DatedReference.ProvisionWindow.statusAt_inForce_iff
#print axioms CnLaw.DatedReference.ProvisionWindow.statusAt_ended
#print axioms CnLaw.DatedReference.ProvisionWindow.not_inForce_cases
#print axioms CnLaw.DatedReference.intervalsCoverRange_sound
#print axioms CnLaw.DatedReference.resolveProvisionWith_determined_sound
#print axioms CnLaw.DatedReference.resolveProvision_determined_sound
#print axioms CnLaw.DatedReference.resolveProvisionWith_inForce_ancestors_authorized
#print axioms CnLaw.DatedReference.resolveProvision_inForce_all_ancestors_inForce
#print axioms CnLaw.DatedReference.resolveProvisionWith_inForce_unique_ancestor_authorized
#print axioms CnLaw.DatedReference.resolveProvision_unknown_iff_no_match
#print axioms CnLaw.DatedReference.resolveProvision_sibling_isolation
#print axioms CnLaw.DatedReference.resolveProvision_direct_overrides_corpus
#print axioms CnLaw.DatedReference.resolveProvision_conflict_of_late_child_end
#print axioms CnLaw.DatedReference.resolveProvision_conflict_of_early_child_start
#print axioms CnLaw.DatedReference.resolveProvision_inherits_corpus_end
#print axioms CnLaw.DatedReference.resolveProvisionWith_authorized_child_inForce
#print axioms CnLaw.TextPosition.ofLoc_hasPath
#print axioms CnLaw.TextPosition.ofPath_hasPath
#print axioms CnLaw.TextPosition.resolveValidity_unverified_digest
#print axioms CnLaw.TextPosition.resolveValidity_nonexistent_position
#print axioms CnLaw.TextPosition.resolveValidityWith_determined_sound
#print axioms CnLaw.TextPosition.resolveValidity_determined_sound
#print axioms CnLaw.TextPosition.resolveValidityWith_inForce_ancestors_authorized
#print axioms CnLaw.TextPosition.resolveValidity_inForce_all_ancestors_inForce
#print axioms CnLaw.PinnedRef.validIn_sound
#print axioms CnLaw.CorpusPosition.resolveAt_determined_sound
#print axioms CnLaw.CorpusPosition.resolveAtWith_inForce_ancestors_authorized
#print axioms CnLaw.CorpusPosition.resolveAt_inForce_all_ancestors_inForce
#print axioms CnLaw.CorpusPosition.income_tax_subitem_validity
#print axioms CnLaw.CorpusPosition.labor_2007_superseded_validity
#print axioms CnLaw.CorpusPosition.pinned_deep_citation_example
#print axioms CnLaw.CorpusPosition.provision_validity_cases
#print axioms CnLaw.CorpusPosition.ancestor_boundary_invariants
#print axioms CnLaw.CorpusPosition.disjoint_and_chained_boundary_exceptions

#print axioms CnLaw.Semantics.DependentChild.relation_scope
#print axioms CnLaw.Semantics.DependentChild.application_excluded
#print axioms CnLaw.Semantics.DependentChild.minor_application
#print axioms CnLaw.Semantics.DependentChild.adult_application
#print axioms CnLaw.Semantics.DependentChild.nonrecipient
#print axioms CnLaw.Semantics.DependentChild.independent_stop
#print axioms CnLaw.Semantics.DependentChild.minor_review
#print axioms CnLaw.Semantics.DependentChild.adult_review
#print axioms CnLaw.Semantics.DependentChild.complementary_tests
#print axioms CnLaw.Semantics.DependentChild.eighteenth_birthday

#print axioms CnLaw.Semantics.SurvivorPension.exact_shares_conserve_cap
#print axioms CnLaw.Semantics.SurvivorPension.unknown_province_open
#print axioms CnLaw.Semantics.SurvivorPension.initial_assessment_13000_yuan
#print axioms CnLaw.Semantics.SurvivorPension.exact_cap_13000_yuan
#print axioms CnLaw.Semantics.SurvivorPension.different_provinces_no_conflict

#print axioms CnLaw.Semantics.FiveYearLossCarryforward.oldest_is_used_first
#print axioms CnLaw.Semantics.FiveYearLossCarryforward.younger_cannot_skip_oldest
#print axioms CnLaw.Semantics.FiveYearLossCarryforward.income_conservation
#print axioms CnLaw.Semantics.FiveYearLossCarryforward.loss_conservation
#print axioms CnLaw.Semantics.FiveYearLossCarryforward.full_available_offset
#print axioms CnLaw.Semantics.FiveYearLossCarryforward.no_setoff_when_income_nonpositive
#print axioms CnLaw.Semantics.FiveYearLossCarryforward.oldest_balance_expires
#print axioms CnLaw.Semantics.FiveYearLossCarryforward.cross_year_example

-- Legislation Law (Issue #137).
#print axioms CnLaw.Edition.predecessor_iff_successor
#print axioms CnLaw.CorpusPosition.legislation_edition_switch
#print axioms CnLaw.CorpusPosition.legislation_renumbering_and_split

#print axioms CnLaw.Semantics.TaxRecovery.invalid_iff
#print axioms CnLaw.Semantics.TaxRecovery.ordinary_iff
#print axioms CnLaw.Semantics.TaxRecovery.extension_iff
#print axioms CnLaw.Semantics.TaxRecovery.outside_iff
#print axioms CnLaw.Semantics.TaxRecovery.one_fen_boundary
#print axioms CnLaw.Semantics.TaxRecovery.end_day_examples

-- Personal knowledge and time to act in organisational notice records.
#print axioms CnLaw.Semantics.PersonalNotice.opportunity_iff
#print axioms CnLaw.Semantics.PersonalNotice.company_receipt_is_independent
#print axioms CnLaw.Semantics.PersonalNotice.unproved_transmission
#print axioms CnLaw.Semantics.PersonalNotice.no_opportunity_despite_knowledge

-- Pronounced custody months at the cross-kind combination boundary.
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.detention_to_imprisonment_month_boundary
#print axioms CnLaw.Semantics.CriminalPenaltyCombination.principal_months_six_against_ten

#print axioms CnLaw.Semantics.LeaseTerms.term_end_spec
#print axioms CnLaw.Semantics.LeaseTerms.renewal_excess_only
#print axioms CnLaw.Semantics.LeaseTerms.writing_threshold
#print axioms CnLaw.Semantics.LeaseTerms.invalid_term_dates
#print axioms CnLaw.Semantics.LeaseTerms.unwritten_indefinite_iff
#print axioms CnLaw.Semantics.LeaseTerms.sublet_effects
#print axioms CnLaw.Semantics.LeaseTerms.sublet_term_domain
#print axioms CnLaw.Semantics.LeaseTerms.sublet_term_partition
#print axioms CnLaw.Semantics.LeaseTerms.deemed_consent_silent
#print axioms CnLaw.Semantics.LeaseTerms.deemed_consent_objection
#print axioms CnLaw.Semantics.LeaseTerms.deemed_consent_domain
#print axioms CnLaw.Semantics.LeaseTerms.unknown_objection_record
#print axioms CnLaw.Semantics.LeaseTerms.consent_resolution
#print axioms CnLaw.Semantics.LeaseTerms.silent_sublet
#print axioms CnLaw.Semantics.LeaseTerms.eight_months_remaining

#print axioms CnLaw.Semantics.EstateDebts.ownership_domain
#print axioms CnLaw.Semantics.EstateDebts.ownership_conserved
#print axioms CnLaw.Semantics.EstateDebts.default_spouse_half
#print axioms CnLaw.Semantics.EstateDebts.qualified_reserve_iff
#print axioms CnLaw.Semantics.EstateDebts.reserve_requires_both_conditions
#print axioms CnLaw.Semantics.EstateDebts.accepting_heir_limits
#print axioms CnLaw.Semantics.EstateDebts.protected_receipt
#print axioms CnLaw.Semantics.EstateDebts.renunciation_needs_confirmation
#print axioms CnLaw.Semantics.EstateDebts.cash_legacy_exact_limit
#print axioms CnLaw.Semantics.EstateDebts.reserved_cash_legacy
#print axioms CnLaw.Semantics.EstateDebts.mixed_domain
#print axioms CnLaw.Semantics.EstateDebts.mixed_priority_and_shares
#print axioms CnLaw.Semantics.EstateDebts.mixed_conservation
#print axioms CnLaw.Semantics.EstateDebts.mixed_individual_cap
#print axioms CnLaw.Semantics.EstateDebts.mixed_cash_example

-- Shanghai 2025 disability employment security fund pilot (#223).
#print axioms CnLaw.Semantics.ShanghaiDisabilityFund.smallEnterpriseThreshold
#print axioms CnLaw.Semantics.ShanghaiDisabilityFund.exemption_independent_of_disability_certification
#print axioms CnLaw.Semantics.ShanghaiDisabilityFund.nonExempt_unconfirmed_stays_open
#print axioms CnLaw.Semantics.ShanghaiDisabilityFund.positive_fee_below_required_ratio
#print axioms CnLaw.Semantics.ShanghaiDisabilityFund.earlier_hire_crosses_exemption
#print axioms CnLaw.Semantics.ShanghaiDisabilityFund.same_headcount_employment_credit
#print axioms CnLaw.Semantics.ShanghaiDisabilityFund.unrounded_ratio_comparison
#print axioms CnLaw.Semantics.ShanghaiDisabilityFund.other_assessment_year_open

#print axioms CnLaw.Semantics.AnnualLeaveTransfer.agrees_with_annual_leave

-- Motor insurance reservation under Guangdong's trial guidance.
#print axioms CnLaw.Semantics.TrafficVictimReservation.split_filing_does_not_select_article19
#print axioms CnLaw.Semantics.TrafficVictimReservation.completed_notice_leaves_reservation_to_waiver_record
#print axioms CnLaw.Semantics.TrafficVictimReservation.outstanding_notice_independent_of_reservation
#print axioms CnLaw.Semantics.TrafficVictimReservation.unresolved_waiver_stays_unresolved
#print axioms CnLaw.Semantics.TrafficVictimReservation.outside_guangdong_scope_stays_open
#print axioms CnLaw.Semantics.TrafficVictimReservation.express_waiver_takes_this_victim_out_of_reservation
#print axioms CnLaw.Semantics.TrafficVictimReservation.concurrent_claims_follow_article19

-- Special and general sentencing routes for unpaid wages.
#print axioms CnLaw.Semantics.UnpaidWagesSentencing.post_prosecution_special_route
#print axioms CnLaw.Semantics.UnpaidWagesSentencing.serious_consequences_apply_separate_discretion
#print axioms CnLaw.Semantics.UnpaidWagesSentencing.unconfirmed_cure_does_not_open_special_route
#print axioms CnLaw.Semantics.UnpaidWagesSentencing.unconfirmed_severity_stays_open
#print axioms CnLaw.Semantics.UnpaidWagesSentencing.art67_exemption_requires_both_findings
#print axioms CnLaw.Semantics.UnpaidWagesSentencing.surrender_alone_leaves_exemption_open
#print axioms CnLaw.Semantics.UnpaidWagesSentencing.serious_unconfirmed_cure_stays_open
#print axioms CnLaw.Semantics.UnpaidWagesSentencing.distinct_routes_can_coexist

-- VAT general-method credit: legacy return and first new-form rollover.
#print axioms CnLaw.Semantics.VatAdditionalCredit.requires_review_iff
#print axioms CnLaw.Semantics.VatAdditionalCredit.supported_formula
#print axioms CnLaw.Semantics.VatAdditionalCredit.accepted_conserves
#print axioms CnLaw.Semantics.VatAdditionalCredit.when_due_is_zero
#print axioms CnLaw.Semantics.VatAdditionalCredit.when_credit_is_small
#print axioms CnLaw.Semantics.VatAdditionalCredit.when_due_is_small
#print axioms CnLaw.Semantics.VatAdditionalCredit.verified_cases

#print axioms CnLaw.Semantics.VatCurrentSettlement.accepted_iff

#print axioms CnLaw.Semantics.VatMixedUseEquipment.reject_scope
#print axioms CnLaw.Semantics.VatMixedUseEquipment.reject_unknown_value
#print axioms CnLaw.Semantics.VatMixedUseEquipment.reject_missing_credit
#print axioms CnLaw.Semantics.VatMixedUseEquipment.reject_zero_book
#print axioms CnLaw.Semantics.VatMixedUseEquipment.small
#print axioms CnLaw.Semantics.VatMixedUseEquipment.large
#print axioms CnLaw.Semantics.VatCurrentSettlement.rejected_iff
#print axioms CnLaw.Semantics.VatCurrentSettlement.zero_offsets
#print axioms CnLaw.Semantics.VatCurrentSettlement.full_additional
#print axioms CnLaw.Semantics.VatCurrentSettlement.full_reduction
#print axioms CnLaw.Semantics.VatCurrentSettlement.full_prepayment

#print axioms CnLaw.Semantics.VatCreditTransition.used_le_both
#print axioms CnLaw.Semantics.VatCreditTransition.split_conserves
#print axioms CnLaw.Semantics.VatCreditTransition.split_branches
#print axioms CnLaw.Semantics.VatCreditTransition.computeLegacy_none_iff
#print axioms CnLaw.Semantics.VatCreditTransition.newOpening_some_iff
#print axioms CnLaw.Semantics.VatCreditTransition.migrate_preserves_ending
#print axioms CnLaw.Semantics.VatCreditTransition.migrate_refuses_nonlegacy
#print axioms CnLaw.Semantics.VatCreditTransition.migrate_refuses_later_filing
#print axioms CnLaw.Semantics.VatCreditTransition.acceptance_three_cases
#print axioms CnLaw.Semantics.VatCreditTransition.acceptance_additional_credit_boundary
#print axioms CnLaw.Semantics.VatCreditTransition.acceptance_bridge

-- Mental-distress awards: applicable edition and the ordinary benchmark.
#print axioms CnLaw.Semantics.StateCompensationDiscretion.accepted_pending_uses_new_rule
#print axioms CnLaw.Semantics.StateCompensationDiscretion.unconfirmed_posture_leaves_modern_version_open
#print axioms CnLaw.Semantics.StateCompensationDiscretion.concluded_case_is_not_a_pending_transition
#print axioms CnLaw.Semantics.StateCompensationDiscretion.insufficiency_ground_requires_both_findings
#print axioms CnLaw.Semantics.StateCompensationDiscretion.exactly_half_within_ordinary_band
#print axioms CnLaw.Semantics.StateCompensationDiscretion.either_exception_suffices
#print axioms CnLaw.Semantics.StateCompensationDiscretion.above_half_with_missing_evidence_stays_open
#print axioms CnLaw.Semantics.StateCompensationDiscretion.monetary_relief_unknown

-- Consumer Rights Protection Law Art. 23(3).
#print axioms CnLaw.Semantics.ConsumerDefect.operator_iff
#print axioms CnLaw.Semantics.ConsumerDefect.filing_independent
#print axioms CnLaw.Semantics.ConsumerDefect.excluded
#print axioms CnLaw.Semantics.ConsumerDefect.incomplete
#print axioms CnLaw.Semantics.ConsumerDefect.reversed_dates
#print axioms CnLaw.Semantics.ConsumerDefect.late_discovery
#print axioms CnLaw.Semantics.ConsumerDefect.cutoff
#print axioms CnLaw.Semantics.ConsumerDefect.crossing_iff

-- Prepaid consumption, Fa Shi [2025] No. 4, Arts. 15 and 18–20.
#print axioms CnLaw.Semantics.PrepaidSettlement.scale_pos
#print axioms CnLaw.Semantics.PrepaidSettlement.agreement_refund
#print axioms CnLaw.Semantics.PrepaidSettlement.consumer_refund
#print axioms CnLaw.Semantics.PrepaidSettlement.market_refund
#print axioms CnLaw.Semantics.PrepaidSettlement.discount_refund
#print axioms CnLaw.Semantics.PrepaidSettlement.credit_refund
#print axioms CnLaw.Semantics.PrepaidSettlement.denial_iff
#print axioms CnLaw.Semantics.PrepaidSettlement.undecided_iff
#print axioms CnLaw.Semantics.PrepaidSettlement.discount_denial
#print axioms CnLaw.Semantics.PrepaidSettlement.credit_denial
#print axioms CnLaw.Semantics.PrepaidSettlement.credit_endpoint

-- SPC prepaid consumption interpretation, Article 14.
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.scope_iff
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.invalid_iff
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.swap_sources
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.later_first_receipt
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.valid_cases
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.statutory_iff
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.better_term
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.seventh_day
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.other_operator_before
#print axioms CnLaw.Semantics.PrepaidRefundEligibility.eighth_day

-- Consumer Rights Protection Law Art. 55(1), Regulations Art. 49 (phase 3).
#print axioms CnLaw.Semantics.ConsumerFraud.additional_floor
#print axioms CnLaw.Semantics.ConsumerFraud.additional_triple_lower_bound
#print axioms CnLaw.Semantics.ConsumerFraud.additional_floor_iff
#print axioms CnLaw.Semantics.ConsumerFraud.additional_triple_iff
#print axioms CnLaw.Semantics.ConsumerFraud.additional_monotone
#print axioms CnLaw.Semantics.ConsumerFraud.additional_one_fen_bound
#print axioms CnLaw.Semantics.ConsumerFraud.additional_threshold_examples
#print axioms CnLaw.Semantics.ConsumerFraud.benign_defect_iff
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_unknown_facts
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_eligible
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_eligible_missing_base
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_award_iff
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_none_iff
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_nonconsumer
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_special_law
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_excluded
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_no_fraud
#print axioms CnLaw.Semantics.ConsumerFraud.evaluate_not_requested
#print axioms CnLaw.Semantics.ConsumerFraud.acceptance_examples

#print axioms CnLaw.Semantics.ConsumerDefectPunitiveCap.sources_exist
#print axioms CnLaw.Semantics.ConsumerDefectPunitiveCap.inapplicable_iff
#print axioms CnLaw.Semantics.ConsumerDefectPunitiveCap.unresolved_iff
#print axioms CnLaw.Semantics.ConsumerDefectPunitiveCap.cap_iff
#print axioms CnLaw.Semantics.ConsumerDefectPunitiveCap.zero_loss_cap
#print axioms CnLaw.Semantics.ConsumerDefectPunitiveCap.inclusive_boundary
#print axioms CnLaw.Semantics.ConsumerDefectPunitiveCap.acceptance_example
#print axioms CnLaw.Generated.consumer_protection_law_numbering_ok
#print axioms CnLaw.Generated.consumer_protection_law_increasing_ok
#print axioms CnLaw.Generated.administrative_penalty_law_numbering_ok
#print axioms CnLaw.Generated.administrative_penalty_law_increasing_ok
#print axioms CnLaw.Generated.legal_aid_law_numbering_ok
#print axioms CnLaw.Generated.legal_aid_law_increasing_ok
#print axioms CnLaw.Generated.consumer_protection_impl_numbering_ok
#print axioms CnLaw.Generated.consumer_protection_impl_increasing_ok

#print axioms CnLaw.Semantics.ConsumerFraud.independent_basis_not_benign
#print axioms CnLaw.Semantics.ConsumerFraud.independent_fraud_with_unrelated_typo

-- Shanghai maternity-benefit documentation and source scope.
#print axioms CnLaw.Semantics.ShanghaiMaternityBenefit.current_check_independent_of_legacy_fields
#print axioms CnLaw.Semantics.ShanghaiMaternityBenefit.retrieved_record_matches_submitted_record
#print axioms CnLaw.Semantics.ShanghaiMaternityBenefit.commitment_is_scoped_to_authorized_evidence
#print axioms CnLaw.Semantics.ShanghaiMaternityBenefit.outside_notice_window_stays_open
#print axioms CnLaw.Semantics.ShanghaiMaternityBenefit.substantive_conditions_unconfirmed_stay_open
#print axioms CnLaw.Semantics.ShanghaiMaternityBenefit.audit_entry_closed_in_two_steps

-- 《公司法》第 68、73、120、124、125、139 条董事会双过半与上市公司关联董事回避
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.ordinary_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.ordinary_approved_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.ordinary_quorum_not_met_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.ordinary_rejected_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.ordinary_approval_implies_quorum
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.ordinary_attending_majority_insufficient
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.ordinary_even_board_split_deadlock
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_refer_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_quorum_not_met_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_approved_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_rejected_iff
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_unrelated_total_lt_three_always_refers
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_zero_related_agrees_with_ordinary
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_three_to_two_recusal_organ_shift
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_three_unrelated_attendance_three_to_two_shift
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.art139_four_unrelated_three_present_requires_unanimous
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.seat_related_nonrecusal_rejected
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.related_absence_agrees_with_recusal
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.related_absence_does_not_shift_decision_organ
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.seat_related_proxy_rejected
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.seat_counts_consistent
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.tallySeats_produces_valid_tally
#print axioms CnLaw.Semantics.CompanyLaw.BoardRecusal.seat_level_fifth_director_four_way_contrast

-- Quarterly land appreciation tax for ordinary-standard residential tail sales.
#print axioms CnLaw.Semantics.LandAppreciationTail.quarter_exempt_iff
#print axioms CnLaw.Semantics.LandAppreciationTail.quarter_first_band
#print axioms CnLaw.Semantics.LandAppreciationTail.old_notice_outside
#print axioms CnLaw.Semantics.LandAppreciationTail.pre_conclusion_sale_outside
#print axioms CnLaw.Semantics.LandAppreciationTail.unverified_bucket_outside
#print axioms CnLaw.Semantics.LandAppreciationTail.official_exemption_example
#print axioms CnLaw.Semantics.LandAppreciationTail.split_quarter_example
#print axioms CnLaw.Semantics.LandAppreciationTail.equal_sales_control

#print axioms CnLaw.Semantics.VatCreditCarryforward.nonnegative_rows
#print axioms CnLaw.Semantics.VatCreditCarryforward.negative_available
#print axioms CnLaw.Semantics.VatCreditCarryforward.secondOpening_nonnegative
#print axioms CnLaw.Semantics.VatCreditCarryforward.two_period_formula_balance
#print axioms CnLaw.Semantics.VatCreditCarryforward.acceptance_signed_and_ordinary

#print axioms CnLaw.Semantics.NonresidentEquityInstallments.account_eq
#print axioms CnLaw.Semantics.NonresidentEquityInstallments.installment_partition_invariant
#print axioms CnLaw.Semantics.NonresidentEquityInstallments.checked_iff
#print axioms CnLaw.Semantics.NonresidentEquityInstallments.acceptance
#print axioms CnLaw.Semantics.NonresidentEquityInstallments.official_example

-- Scope of collective distribution remedies.
#print axioms CnLaw.Semantics.CollectiveDistributionRemedies.unknown_qualification_stays_open
#print axioms CnLaw.Semantics.CollectiveDistributionRemedies.other_exclusion_survives
#print axioms CnLaw.Semantics.CollectiveDistributionRemedies.exception_has_no_effect_on_others
#print axioms CnLaw.Semantics.CollectiveDistributionRemedies.exception_includes_qualified_recipient
#print axioms CnLaw.Semantics.CollectiveDistributionRemedies.removed_clause_reaches_all_qualified
#print axioms CnLaw.Semantics.CollectiveDistributionRemedies.two_person_scope

-- Residence and household registration for motorized wheelchair registration.
#print axioms CnLaw.Semantics.WheelchairRegistration.office_independent_of_hukou
#print axioms CnLaw.Semantics.WheelchairRegistration.local_hukou_gate_ignores_residence_document
#print axioms CnLaw.Semantics.WheelchairRegistration.not_residing_here
#print axioms CnLaw.Semantics.WheelchairRegistration.other_requirements_stay_required
#print axioms CnLaw.Semantics.WheelchairRegistration.alternative_preserves_local_hukou_path
#print axioms CnLaw.Semantics.WheelchairRegistration.nonlocal_hukou_uses_residence_document
#print axioms CnLaw.Semantics.WheelchairRegistration.identical_residence_comparison

-- 《公司法》第 210、214(2)、225 条公积金提取、补亏顺位与简易减资分红限制
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.halfRegCapitalCeilFen_iff
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.tenPctCeilFen_iff
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.tenPctCeilFen_le_self
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.tenPctCeilFen_eq_div_of_dvd
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_prior_loss_absorption_conserved
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_no_profit_after_loss_zero_extraction
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_literal_50pct_cliff_universal
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_literal_vs_capped_concrete
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_capped_monotone_distributable
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_capped_never_overshoots_50pct
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_capped_agrees_away_from_cap
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_allocation_conserved
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art210_no_dividend_when_loss_uncovered
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.loss_waterfall_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.loss_waterfall_conserved
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.loss_waterfall_stat_priority
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.loss_waterfall_capital_reserve_priority
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.loss_waterfall_simple_reduction_priority
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.loss_waterfall_scope_bounds
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_missing_reserve_entries
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_prior_reserve_entries_required
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_plan_and_actual_entries_differ
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_request_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_request_valid_iff
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_request_rejects_violations
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_dividend_lock_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_dividend_lock_pass_iff
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_post_reduction_blocks_immediate_dividend
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_statutory_only_requires_5x_profit
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.totalFloorTenPct_mul_le
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_multiyear_statutory_floor_requires_5x_profit
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.totalCeilTenPct_mul_le
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_multiyear_statutory_ceil_requires_5x_bound
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_discretionary_reserve_accelerates_unlock
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_unlock_does_not_waive_art210_statutory_extraction
#print axioms CnLaw.Semantics.CompanyLaw.ReservesWaterfall.art225_full_lifecycle_concrete

#print axioms CnLaw.Semantics.VatGeneralMainline.Annex1A.accepted_report_is_col12
#print axioms CnLaw.Semantics.VatGeneralMainline.outside_b10
#print axioms CnLaw.Semantics.VatGeneralMainline.convert_exact
#print axioms CnLaw.Semantics.VatGeneralMainline.used_exact
#print axioms CnLaw.Semantics.VatGeneralMainline.runWithAnnex_eq
#print axioms CnLaw.Semantics.VatInputTransfer.rows_iff
#print axioms CnLaw.Semantics.VatInputTransfer.rejected_iff
#print axioms CnLaw.Semantics.VatInputTransfer.accepted_lot
#print axioms CnLaw.Semantics.VatInputTransfer.accepted_no_duplicates
#print axioms CnLaw.Semantics.VatInputTransfer.accepted_matches_form
#print axioms CnLaw.Semantics.VatInputTransfer.run_eq
#print axioms CnLaw.Semantics.VatInputTransfer.mismatch_rejected
#print axioms CnLaw.Semantics.VatInputCredit.accepted_iff
#print axioms CnLaw.Semantics.VatInputCredit.rejected_iff
#print axioms CnLaw.Semantics.VatInputCredit.accepted_invoice_supported
#print axioms CnLaw.Semantics.VatInputCredit.accepted_no_duplicate_ids
#print axioms CnLaw.Semantics.VatInputCredit.accepted_matches_form
#print axioms CnLaw.Semantics.VatInputCredit.runWithVerifiedInput_eq
#print axioms CnLaw.Semantics.VatInputCredit.runWithVerifiedInput_rejects

#print axioms CnLaw.Semantics.VatLocationNexus.missing_year
#print axioms CnLaw.Semantics.VatLocationNexus.prior_year
#print axioms CnLaw.Semantics.VatLocationNexus.unsupported_refused
#print axioms CnLaw.Semantics.VatLocationNexus.goods_refused_iff
#print axioms CnLaw.Semantics.VatLocationNexus.goods_met_iff
#print axioms CnLaw.Semantics.VatLocationNexus.goods_not_met_iff
#print axioms CnLaw.Semantics.VatLocationNexus.goods_unresolved_iff
#print axioms CnLaw.Semantics.VatLocationNexus.situs_only
#print axioms CnLaw.Semantics.VatDeemedTransaction.refused_iff
#print axioms CnLaw.Semantics.VatDeemedTransaction.item_one_iff
#print axioms CnLaw.Semantics.VatDeemedTransaction.item_two_iff
#print axioms CnLaw.Semantics.VatDeemedTransaction.item_three_iff
#print axioms CnLaw.Semantics.VatDeemedTransaction.free_service
#print axioms CnLaw.Semantics.VatDeemedTransaction.no_match_iff

#print axioms CnLaw.Semantics.VatFilingBaseline.invalid_refused
#print axioms CnLaw.Semantics.VatFilingBaseline.unknown_refused
#print axioms CnLaw.Semantics.VatFilingBaseline.unsupported_refused
#print axioms CnLaw.Semantics.VatFilingBaseline.accepted_iff
#print axioms CnLaw.Semantics.VatFilingBaseline.nominal_day_fifteen
#print axioms CnLaw.Semantics.VatFilingBaseline.period_contains_input_month
#print axioms CnLaw.Semantics.VatFilingBaseline.nominal_next_month

-- 城乡养老保险制度衔接暂行办法第5–7条
#print axioms CnLaw.Generated.pension_system_transition_numbering_ok
#print axioms CnLaw.Generated.pension_system_transition_increasing_ok

-- Shenzhen wage recipients (Article 16).
#print axioms CnLaw.Semantics.ShenzhenWageRecipient.bank_iff
#print axioms CnLaw.Semantics.ShenzhenWageRecipient.personal_cash
#print axioms CnLaw.Semantics.ShenzhenWageRecipient.proxy_iff
#print axioms CnLaw.Semantics.ShenzhenWageRecipient.no_written_authority
#print axioms CnLaw.Semantics.ShenzhenWageRecipient.cash_only_iff
#print axioms CnLaw.Semantics.ShenzhenWageRecipient.after_death_iff

-- Shanghai special occupations and transitional pension (2026 notice, Parts I, III–V).
#print axioms CnLaw.Generated.shanghai_enterprise_pension_notice_numbering_ok
#print axioms CnLaw.Generated.shanghai_enterprise_pension_notice_increasing_ok
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.edition_and_path
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.longest_standard
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.last_month
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.missing_scope
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.invalid_day
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.excluded
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.missing_service
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.confirmed
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.no_service
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.height_and_underground
#print axioms CnLaw.Semantics.ShanghaiSpecialWorkDuration.date_boundaries

#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.edition_window_matches
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.components_exact
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.rounding_least
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.exact_jiao_unchanged
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.one_fen_advances_next_jiao
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.subfen_remainder_advances_next_jiao
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.missing_scope_requires_review
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.invalid_application_day_requires_review
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.scope_excluded
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.missing_amount_requires_review
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.confirmed_amount
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.confirmed_zero_components
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.date_boundaries
#print axioms CnLaw.Semantics.ShanghaiTransitionalPension.example_amount
#print axioms CnLaw.Semantics.PensionSystemTransition.settle_none_iff
#print axioms CnLaw.Semantics.PensionSystemTransition.settle_some_iff
#print axioms CnLaw.Semantics.PensionSystemTransition.to_employee_keeps_months_and_transfers_balance
#print axioms CnLaw.Semantics.PensionSystemTransition.to_resident_combines_months_and_transfers_balance
#print axioms CnLaw.Semantics.PensionSystemTransition.resident_only_iff
#print axioms CnLaw.Semantics.PensionSystemTransition.to_resident_month_iff
#print axioms CnLaw.Semantics.PensionSystemTransition.credited_nodup
#print axioms CnLaw.Semantics.PensionSystemTransition.overlap_iff
#print axioms CnLaw.Semantics.PensionSystemTransition.refund_eq_annual_formula
#print axioms CnLaw.Semantics.PensionSystemTransition.no_overlap_no_refund
#print axioms CnLaw.Semantics.PensionSystemTransition.insufficient_resident_balance_rejected
#print axioms CnLaw.Semantics.PensionSystemTransition.exact_resident_balance_accepted
#print axioms CnLaw.Semantics.PensionSystemTransition.empty_ledgers
#print axioms CnLaw.Semantics.PensionSystemTransition.one_overlap_exact_twelfths
#print axioms CnLaw.Semantics.PensionSystemTransition.twelve_overlaps_refund_full_principal
#print axioms CnLaw.Semantics.PensionSystemTransition.settlement_conserves
#print axioms CnLaw.Semantics.PensionSystemTransition.six_months_to_resident
#print axioms CnLaw.Semantics.PensionSystemTransition.six_months_to_employee

-- 社会保险法第86条
#print axioms CnLaw.Semantics.SocialInsuranceArrears.source_valid
#print axioms CnLaw.Semantics.SocialInsuranceArrears.lateFee_pending_iff
#print axioms CnLaw.Semantics.SocialInsuranceArrears.lateFee_exact
#print axioms CnLaw.Semantics.SocialInsuranceArrears.fine_pending_iff
#print axioms CnLaw.Semantics.SocialInsuranceArrears.fine_range_iff
#print axioms CnLaw.Semantics.SocialInsuranceArrears.fine_notTriggered_iff
#print axioms CnLaw.Semantics.SocialInsuranceArrears.one_fen
#print axioms CnLaw.Semantics.SocialInsuranceArrears.ten_days_example

-- 《社会保险法》第 48 条：领金期间的职工医保
#print axioms CnLaw.Semantics.UnemploymentMedicalInsurance.sources_valid
#print axioms CnLaw.Semantics.UnemploymentMedicalInsurance.receipt_needs_review_iff
#print axioms CnLaw.Semantics.UnemploymentMedicalInsurance.outside_period_iff
#print axioms CnLaw.Semantics.UnemploymentMedicalInsurance.coverage_iff
#print axioms CnLaw.Semantics.UnemploymentMedicalInsurance.pending_amount_iff
#print axioms CnLaw.Semantics.UnemploymentMedicalInsurance.fund_pays_full_premium
#print axioms CnLaw.Semantics.UnemploymentMedicalInsurance.zero_or_one_fen
#print axioms CnLaw.Semantics.UnemploymentMedicalInsurance.monthly_400_yuan

-- 社会保险法第14条及人社部令第13号第6条第1款
#print axioms CnLaw.Generated.social_insurance_law_implementation_numbering_ok
#print axioms CnLaw.Generated.social_insurance_law_implementation_increasing_ok
#print axioms CnLaw.Semantics.PensionAccountAbroad.sources_valid
#print axioms CnLaw.Semantics.PensionAccountAbroad.terminate_and_pay_iff
#print axioms CnLaw.Semantics.PensionAccountAbroad.needs_review_iff
#print axioms CnLaw.Semantics.PensionAccountAbroad.out_of_scope
#print axioms CnLaw.Semantics.PensionAccountAbroad.retain_if_nationality_kept
#print axioms CnLaw.Semantics.PensionAccountAbroad.retain_if_no_application
#print axioms CnLaw.Semantics.PensionAccountAbroad.retain_if_no_notice
#print axioms CnLaw.Semantics.PensionAccountAbroad.retain_if_no_confirmation
#print axioms CnLaw.Semantics.PensionAccountAbroad.zero_or_one_fen
#print axioms CnLaw.Semantics.PensionAccountAbroad.application_only_retains_80000_yuan
#print axioms CnLaw.Semantics.PensionAccountAbroad.notified_and_confirmed_pays_80000_yuan

-- Company Law Arts. 51–52 capital calls and forfeiture.
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art47_llc_due_day_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art47_llc_due_day_valid_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art47_llc_five_year_exact_boundary
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art98_jsc_upfront_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art98_jsc_upfront_valid_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.boardApproval_multi_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.boardApproval_multi_pass_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_stepPay_conserves_capital
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_stepPay_full_clears_debt
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_stepPay_partial_reduces_unpaid_only
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_pay_after_forfeiture_none
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_call_some_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_call_rejects_defects
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_forfeiture_requires_prior_call
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_forfeiture_some_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_forfeiture_rejects_last_day_of_grace
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_forfeiture_rejects_oral_or_invalid_board
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_forfeiture_preserves_paid_equity
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_disposal_and_liability_exclusive
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_post_forfeiture_preserves_capital
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_backfill_requires_verified_noncompletion
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.disposal_capital_distinguishes_cancellation
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_objection_rejects_impossible_receipt
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_objection_missing_receipt
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_objection_timely_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_dispatch_vs_receipt_asymmetry
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_objection_window_can_outlive_early_disposal
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art224_fits_none_iff
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art224_announcement_window_requires_later_day
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_art224_window_squeeze_universal
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_art224_max_announce_delay_squeeze
#print axioms CnLaw.Semantics.CompanyLaw.ForfeitureLifecycle.art52_full_lifecycle_concrete

-- Organization, temporal territory, and cross-norm authority model (Issue #138)
#print axioms CnLaw.Organization.FactStatus.and_eq_established_iff
#print axioms CnLaw.Organization.FactStatus.and_undetermined_not_established
#print axioms CnLaw.Organization.FactStatus.or_eq_negated_iff
#print axioms CnLaw.Organization.FactStatus.all_eq_established_iff
#print axioms CnLaw.Organization.intervalContains_end_excluded
#print axioms CnLaw.Organization.intervalsOverlap_adjacent_false
#print axioms CnLaw.Organization.intervalsOverlap_of_common_day
#print axioms CnLaw.Organization.resolveTerritoryAt_active_sound
#print axioms CnLaw.Organization.resolveTerritoryAt_malformed_conflict
#print axioms CnLaw.Organization.referenceArea_without_relation_unanchored
#print axioms CnLaw.Organization.resolveCodeAt_active_sound
#print axioms CnLaw.Organization.noRetiredCodeReuseSince_rejects_post_cutover_reuse
#print axioms CnLaw.Organization.resolveOrgAt_active_sound
#print axioms CnLaw.Organization.resolveOrgAt_malformed_conflict
#print axioms CnLaw.Organization.resolveOrgAt_overlap_conflict
#print axioms CnLaw.Organization.hasActiveRelationAt_sound
#print axioms CnLaw.Organization.evaluateAuthority_authorized_sound
#print axioms CnLaw.Organization.distinct_actor_without_chain_never_authorized
#print axioms CnLaw.Organization.specific_delegation_no_redelegation
#print axioms CnLaw.Organization.undetermined_facts_never_authorized
#print axioms CnLaw.Organization.inactive_grantee_never_authorized
#print axioms CnLaw.Organization.unanchored_territory_never_authorized
#print axioms CnLaw.Organization.evaluateAuthorityWithTerritories_territory_conflict
#print axioms CnLaw.Organization.dynamicDivision_ended_not_anchored
#print axioms CnLaw.Organization.fixedHistorical_before_begins_unanchored
#print axioms CnLaw.Organization.resolveGrantById_unique_sound
#print axioms CnLaw.Organization.tempAdjustment_outside_territory_unmodified
#print axioms CnLaw.Organization.tempAdjustment_conflicting_duplicate_ref_case
#print axioms CnLaw.Organization.tempAdjustment_unanchored_ref_area_not_saved_by_sibling
#print axioms CnLaw.Organization.tempAdjustment_before_begins_unmodified
#print axioms CnLaw.Organization.tempAdjustment_respects_text_notInForce
#print axioms CnLaw.Organization.tempAdjustment_post_expiry_not_presumed
#print axioms CnLaw.Organization.tempAdjustment_restored_unmodified_even_if_territory_unknown
#print axioms CnLaw.Organization.tempAdjustment_unknown_territory_stays_undetermined
#print axioms CnLaw.Organization.evaluateAdjustmentWithTerritories_unrelated_unmodified
#print axioms CnLaw.Organization.evaluateAdjustmentWithTerritories_territory_conflict
#print axioms CnLaw.Organization.verifyBoundaryExceptionAt_sound
#print axioms CnLaw.Organization.resolveProvisionWithOrgCerts_inForce_ancestors_certified
#print axioms CnLaw.Organization.evaluateProvisionApplicability_two_distinct_active_conflict
#print axioms CnLaw.Organization.evaluateProvisionValidityAndApplicability_textValidity
#print axioms CnLaw.Organization.evaluateProvisionValidityAndApplicability_caseApplicability
#print axioms CnLaw.Organization.evaluateProvisionValidityAndApplicability_textFailures
#print axioms CnLaw.Organization.evaluateProvisionValidityAndApplicabilityWithOrgCerts_textValidity
#print axioms CnLaw.Organization.evaluateProvisionValidityAndApplicabilityWithOrgCerts_caseApplicability
#print axioms CnLaw.Semantics.OrganizationAuthority.nextYmdDay_exact_bound
#print axioms CnLaw.Semantics.OrganizationAuthority.orgTypeOfDepartment_agrees_with_legislation_art91
#print axioms CnLaw.Semantics.OrganizationAuthority.matterKeyOfReserved_injective
#print axioms CnLaw.Semantics.OrganizationAuthority.bridged_art12_authorized_implies_legislation_art12
#print axioms CnLaw.Semantics.OrganizationAuthority.bridged_art12_prohibits_redelegation
#print axioms CnLaw.Semantics.OrganizationAuthority.adminDivisionCodeAction2025_art6_iff
#print axioms CnLaw.Semantics.OrganizationAuthority.recommended_standard_not_authority_source
#print axioms CnLaw.Semantics.OrganizationAuthority.shanghai_2015_2016_merger_empirical_regression
#print axioms CnLaw.Semantics.OrganizationAuthority.csrc_2023_reform_and_2024_organic_law_regression
#print axioms CnLaw.Semantics.OrganizationAuthority.substantive_entrustment_and_art12_adapter_regression
#print axioms CnLaw.Semantics.OrganizationAuthority.externalAmendment_predecessor_iff_successor
#print axioms CnLaw.Semantics.OrganizationAuthority.ftz_2021_empirical_accounting_two_editions_and_isolation
#print axioms CnLaw.Semantics.OrganizationAuthority.ftz_2021_joint_provision_evaluation
#print axioms CnLaw.Semantics.OrganizationAuthority.hypothetical_code_and_post_expiry_branches_regression
#print axioms CnLaw.Semantics.OrganizationAuthority.dated_reference_boundary_exception_org_bridge_regression
#print axioms CnLaw.Semantics.OrganizationAuthority.dated_reference_boundary_exception_joint_evaluation

-- Enterprise annuity plan termination and follow-up duties (Articles 12–13).
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.terminates_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.occurrence_alone
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.vesting_ground_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.termination_full_vesting
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.no_event
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.amendment_only
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.termination_duties
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.filed_boundary
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.outstanding_boundary
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Termination.late_despite_notice

-- Enterprise annuity contribution caps under Article 15.
#print axioms CnLaw.Semantics.EnterpriseAnnuityCaps.pending_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityCaps.passes_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityCaps.zero_payroll_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityCaps.employer_only_over
#print axioms CnLaw.Semantics.EnterpriseAnnuityCaps.combined_only_over
#print axioms CnLaw.Semantics.EnterpriseAnnuityCaps.both_at_limit
#print axioms CnLaw.Semantics.EnterpriseAnnuityCaps.million_yuan_examples

-- Enterprise annuity fund management, Article 56.
#print axioms CnLaw.Semantics.AnnuityAccountFee.enterprise_iff
#print axioms CnLaw.Semantics.AnnuityAccountFee.deduction_iff
#print axioms CnLaw.Semantics.AnnuityAccountFee.accepted_bound
#print axioms CnLaw.Semantics.AnnuityAccountFee.over_limit_rejects
#print axioms CnLaw.Semantics.AnnuityAccountFee.total_bound
#print axioms CnLaw.Semantics.AnnuityAccountFee.full_period_bound
#print axioms CnLaw.Semantics.AnnuityAccountFee.attainable

-- Employee contributions under Cai Shui (2013) No. 103, Art. 1(2)–(4).
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.base_uncapped
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.base_capped
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.base_one_fen
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.full_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.excess
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.wages_positive_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.conserved
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.zero_payment
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.zero_personal
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.first_excess_fen
#print axioms CnLaw.Semantics.EnterpriseAnnuityDeduction.example_amounts

-- Enterprise annuity plan effectiveness under Article 10.
#print axioms CnLaw.Semantics.EnterpriseAnnuity.submission_alone
#print axioms CnLaw.Semantics.EnterpriseAnnuity.receipt_before_submission
#print axioms CnLaw.Semantics.EnterpriseAnnuity.deadline_from_receipt
#print axioms CnLaw.Semantics.EnterpriseAnnuity.silence_event_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.before_deadline
#print axioms CnLaw.Semantics.EnterpriseAnnuity.silence_at_expiry
#print axioms CnLaw.Semantics.EnterpriseAnnuity.timely_objection_blocks
#print axioms CnLaw.Semantics.EnterpriseAnnuity.late_objection_preserves_event

-- Enterprise annuity make-up contributions under Article 16.
#print axioms CnLaw.Semantics.EnterpriseAnnuityMakeup.pending_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityMakeup.within_caps_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityMakeup.exact_caps
#print axioms CnLaw.Semantics.EnterpriseAnnuityMakeup.zero_caps
#print axioms CnLaw.Semantics.EnterpriseAnnuityMakeup.duration_only
#print axioms CnLaw.Semantics.EnterpriseAnnuityMakeup.amount_only
#print axioms CnLaw.Semantics.EnterpriseAnnuityMakeup.both_exceeded

-- Enterprise annuity vesting and account treatment under Articles 19–22.
#print axioms CnLaw.Generated.enterprise_annuity_fund_numbering_ok
#print axioms CnLaw.Generated.enterprise_annuity_fund_increasing_ok
#print axioms CnLaw.Semantics.AnnuityFundRoles.missing
#print axioms CnLaw.Semantics.AnnuityFundRoles.one_iff
#print axioms CnLaw.Semantics.AnnuityFundRoles.extra_party
#print axioms CnLaw.Semantics.AnnuityFundRoles.overlap_iff
#print axioms CnLaw.Semantics.AnnuityFundRoles.counts_iff
#print axioms CnLaw.Semantics.AnnuityFundRoles.conflict_iff
#print axioms CnLaw.Semantics.AnnuityFundRoles.custodian_invests
#print axioms CnLaw.Semantics.AnnuityFundRoles.supported_iff
#print axioms CnLaw.Semantics.AnnuityFundRoles.passes_iff
#print axioms CnLaw.Semantics.AnnuityFundRoles.qualified_investor

#print axioms CnLaw.Generated.enterprise_annuity_measures_numbering_ok
#print axioms CnLaw.Generated.enterprise_annuity_measures_increasing_ok
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.source_exists
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.pending_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.zero_participants
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.compliant_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.exceeds_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.zero_total
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.lower_highest
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.one_fen_crossing
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.exact_boundary
#print axioms CnLaw.Semantics.EnterpriseAnnuityAllocation.ten_participants
#print axioms CnLaw.Semantics.EnterpriseAnnuity.agreed_rate_without_ground
#print axioms CnLaw.Semantics.EnterpriseAnnuity.agreed_rate_nondecreasing
#print axioms CnLaw.Semantics.EnterpriseAnnuity.from_outset_full
#print axioms CnLaw.Semantics.EnterpriseAnnuity.ground_overrides_schedule
#print axioms CnLaw.Semantics.EnterpriseAnnuity.full_at_or_after_eight_years
#print axioms CnLaw.Semantics.EnterpriseAnnuity.personal_always_vested
#print axioms CnLaw.Semantics.EnterpriseAnnuity.settlement_conserves
#print axioms CnLaw.Semantics.EnterpriseAnnuity.full_rate_vests_only_allocated
#print axioms CnLaw.Semantics.EnterpriseAnnuity.zero_rate_keeps_employer_in_enterprise
#print axioms CnLaw.Semantics.EnterpriseAnnuity.zero_balances
#print axioms CnLaw.Semantics.EnterpriseAnnuity.one_fen_split_exactly
#print axioms CnLaw.Semantics.EnterpriseAnnuity.credits_rejected_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.credits_conserve
#print axioms CnLaw.Semantics.EnterpriseAnnuity.credits_exhaust_balance
#print axioms CnLaw.Semantics.EnterpriseAnnuity.must_transfer_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.corporate_retention_without_receiving_plan
#print axioms CnLaw.Semantics.EnterpriseAnnuity.council_retention_requires_agreement
#print axioms CnLaw.Semantics.EnterpriseAnnuity.account_handling_preserves_worker_equity
#print axioms CnLaw.Semantics.EnterpriseAnnuity.six_year_resignation_vs_employer_termination
#print axioms CnLaw.Semantics.EnterpriseAnnuity.illustrative_vesting_deadline_boundary

#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.mayReceive_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.reached_age
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.at_threshold
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.complete_loss
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.installments_before_age_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.settlement_only
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.barred_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.barred_excludes_payment
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.partial_before_age
#print axioms CnLaw.Semantics.EnterpriseAnnuityWithdrawal.two_years_before
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Council.minimum_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Council.minimum_tight
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Council.meets_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Council.fails_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Council.minimum_attainable
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Council.extra_outside_breaks_iff
#print axioms CnLaw.Semantics.EnterpriseAnnuity.Council.nine_to_ten

-- 《民法典》第 301、305–306 条及《物权编解释（一）》第 9、11–13 条按份共有处分与优先购买权
#print axioms CnLaw.Semantics.CoOwnershipPreemption.art301_two_thirds_and_joint_concrete
#print axioms CnLaw.Semantics.CoOwnershipPreemption.art301_zero_total_share_rejected
#print axioms CnLaw.Semantics.CoOwnershipPreemption.interp1_art11_notice_floor_at_least_15
#print axioms CnLaw.Semantics.CoOwnershipPreemption.interp1_art11_all_none_fallback_180
#print axioms CnLaw.Semantics.CoOwnershipPreemption.interp1_art11_deadline_cliffs_concrete
#print axioms CnLaw.Semantics.CoOwnershipPreemption.interp1_art9_inheritance_excluded
#print axioms CnLaw.Semantics.CoOwnershipPreemption.interp1_art13_internal_transfer_excluded
#print axioms CnLaw.Semantics.CoOwnershipPreemption.interp1_art12_material_alteration_and_none_claim
#print axioms CnLaw.Semantics.CoOwnershipPreemption.art306_competing_allocation_conserved
#print axioms CnLaw.Semantics.CoOwnershipPreemption.art306_competing_allocation_concrete

-- 《民法典》第 220、221、311 条及《物权编解释（一）》第 4、5、14、15、20 条异议/预告登记与善意取得阻断
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.art220_objection_15day_cliff_concrete
#print axioms CnLaw.Semantics.ObjectionRemedies.late_filing_no_revival
#print axioms CnLaw.Semantics.ObjectionRemedies.expiry_does_not_bar_review
#print axioms CnLaw.Semantics.ObjectionRemedies.support_route_iff
#print axioms CnLaw.Semantics.ObjectionRemedies.joinder_iff
#print axioms CnLaw.Semantics.ObjectionRemedies.acquisition_iff
#print axioms CnLaw.Semantics.ObjectionRemedies.existing_bar_preserved
#print axioms CnLaw.Semantics.ObjectionRemedies.knowledge_cutoff
#print axioms CnLaw.Semantics.ObjectionRemedies.other_right_or_negligence_blocks
#print axioms CnLaw.Semantics.ObjectionRemedies.late_claim_transfer_iff
#print axioms CnLaw.Semantics.ObjectionRemedies.day_sixteen_comparison
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.art221_prenotice_90day_cliff_concrete
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.interp1_art15_valid_objection_blocks_bona_fide
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.art221_valid_prenotice_unconsented_blocks_both
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.interp1_art15_seizure_blocks_bona_fide
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.interp1_art20_invalid_contract_blocks_bona_fide
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.interp1_art5_extinguished_claim_invalidates_prenotice
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.option_none_registry_branches
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.art220_no_lawsuit_after_15_days_expires
#print axioms CnLaw.Semantics.RegistryProtectionBonaFide.bona_fide_block_and_release_concrete

-- 《民法典》第 311、312、317、318 条动产善意取得、遗失物二年回复与一年归国家规则
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art311_art312_cliff_and_reimbursement_concrete
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art312_lost_property_recoverable_within_2_years
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art312_unknown_transferee_never_expires
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art312_reimbursement_equals_recourse
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art311_missing_good_faith_blocks_acquisition
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art317_embezzlement_forfeits_all_claims
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art317_honest_finder_preserves_claims
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art318_one_year_escheat_cliff_concrete
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art318_no_notice_never_escheats
#print axioms CnLaw.Semantics.LostPropertyAcquisition.art318_within_365_days_never_escheats

-- 《民法典》第 401、413、419、423、428、453、455 条流押流质清算、留置宽限期与最高额抵押确定
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art401_art428_forfeiture_clause_invariance
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art413_art455_liquidation_double_conservation
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art401_art413_liquidation_concrete
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art453_lien_60day_and_perishable_cliff_concrete
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art453_non_perishable_none_blocked_before_60
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art453_perishable_waives_grace
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art419_mortgage_limitation_protection
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art423_max_mortgage_2year_cliff_concrete
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art423_none_period_none_request_uncrystallized
#print axioms CnLaw.Semantics.SecurityLiquidationAndLimits.art423_statutory_event_immediately_crystallizes

-- 《民法典》第 235、332、359、368–370、462 条用益物权期限、居住权与占有 1 年除斥期间
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art332_art359_usufruct_terms_and_renewal_concrete
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art332_rural_term_inclusion_ladder
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art368_unregistered_habitation_never_active
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art369_transfer_and_inheritance_always_prohibited
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art370_death_always_extinguishes_habitation
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art368_to_370_habitation_and_mortgage_priority_concrete
#print axioms CnLaw.Semantics.UsufructHabitationPossession.habitation_mortgage_strict_registration_order
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art462_exclusion_period_immune_to_suspension
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art462_none_claim_not_alive
#print axioms CnLaw.Semantics.UsufructHabitationPossession.art462_vs_art235_one_year_cliff_concrete

-- 《民法典》第 1134–1140 条六类遗嘱形式要件、打印遗嘱逐页签名与见证人资格排除
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1140_disqualified_witness_never_counts
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1134_holographic_requires_all_three_and_ymd
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1135_scribed_requires_two_qualified_witnesses
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1136_printed_missing_page2_signature_invalid_concrete
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1136_printed_any_invalid_page_invalidates_will
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1136_printed_empty_pages_invalid
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1137_audiovideo_requires_identity_date_and_witnesses
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1138_oral_invalid_when_emergency_ended_and_capable
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1138_oral_survives_if_emergency_ongoing_or_incapable_concrete
#print axioms CnLaw.Semantics.WillFormalityRequirements.art1139_1140_notarized_and_witness_exclusion_concrete

-- 《民法典》第 686–702 条及《担保制度解释》第 32 条保证方式推定、保证期间与主合同变动
#print axioms CnLaw.Semantics.SuretyshipContract.art686_default_mode_is_general
#print axioms CnLaw.Semantics.SuretyshipContract.art687_prior_execution_defense_and_exceptions_concrete
#print axioms CnLaw.Semantics.SuretyshipContract.interp32_until_paid_off_falls_back_180
#print axioms CnLaw.Semantics.SuretyshipContract.art692_early_agreed_resets_to_180_and_none_due
#print axioms CnLaw.Semantics.SuretyshipContract.art692_art693_180day_cliff_and_dual_branch_concrete
#print axioms CnLaw.Semantics.SuretyshipContract.art693_unclaimed_always_extinguishes
#print axioms CnLaw.Semantics.SuretyshipContract.art695_unconsented_increase_capped_reduction_passes
#print axioms CnLaw.Semantics.SuretyshipContract.art697_unconsented_transfer_released_joinder_unaffected
#print axioms CnLaw.Semantics.SuretyshipContract.art690_max_amount_never_exceeds_cap
#print axioms CnLaw.Semantics.SuretyshipContract.art699_701_702_defenses_and_cosurety_concrete

-- 《民法典》第 1077 条离婚冷静期全 Option 日期状态机与双 30 日双向边界（结合第 201 条第 1 款）
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_all_none_no_application
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_phase1_30day_withdrawal_cliff_concrete
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_phase2_30day_cert_cliff_concrete
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_valid_withdrawal_blocks_certificate
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_late_withdrawal_ignored_under_para1
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_no_joint_apply_after_60_deemed_withdrawn
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_single_party_cannot_apply_for_cert
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_early_cert_apply_during_cooling_rejected
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_late_cert_apply_after_60_rejected
#print axioms CnLaw.Semantics.DivorceCoolingOff.art1077_windows_strictly_disjoint


-- Interpretive authority layer (有权/无权解释判定).
#print axioms CnLaw.InterpretiveAuthority.local_court_never_authorized
#print axioms CnLaw.InterpretiveAuthority.draft_carrier_not_authorized
#print axioms CnLaw.InterpretiveAuthority.wrong_document_number_not_authorized
#print axioms CnLaw.InterpretiveAuthority.pending_filing_is_not_incompetent
#print axioms CnLaw.InterpretiveAuthority.pending_filing_keeps_binding_effect
#print axioms CnLaw.InterpretiveAuthority.guidingPoint_not_forceOfLaw
#print axioms CnLaw.InterpretiveAuthority.unauthorized_has_no_binding
#print axioms CnLaw.InterpretiveAuthority.eligible_requires_basis_binding

-- 《民法典》合同编合同解除权行使期限、通知解除与解除后果（第 563–566 条）
#print axioms CnLaw.Semantics.ContractTermination.art564_one_year_and_demand_cliff_concrete
#print axioms CnLaw.Semantics.ContractTermination.art565_notice_cure_and_litigation_concrete
#print axioms CnLaw.Semantics.ContractTermination.art563_indefinite_contract_requires_advance_notice
#print axioms CnLaw.Semantics.ContractTermination.art564_unexercised_none_always_unexercised
#print axioms CnLaw.Semantics.ContractTermination.art564_statutory_or_agreed_deadline_exact_cliff
#print axioms CnLaw.Semantics.ContractTermination.art564_after_one_year_always_extinguished
#print axioms CnLaw.Semantics.ContractTermination.art564_demand_grace_shortens_one_year
#print axioms CnLaw.Semantics.ContractTermination.art565_cure_performance_prevents_auto_termination
#print axioms CnLaw.Semantics.ContractTermination.art566_not_terminated_yields_none
#print axioms CnLaw.Semantics.ContractTermination.art566_breach_and_guarantor_default_rules

-- National 310-statute static audit kernel proofs (Scheme A, lexifina/china-law@8cfb75c)
#print axioms CnLaw.Generated.NationalAudit310.catalog_partition_sound
#print axioms CnLaw.Generated.NationalAudit310.repealed_registry_dates_valid
#print axioms CnLaw.Generated.NationalAudit310.all_repealed_citations_verified
#print axioms CnLaw.Generated.NationalAudit310.all_dangling_out_of_range_verified
#print axioms CnLaw.Generated.NationalAudit310.all_numbering_gaps_verified
#print axioms CnLaw.Generated.NationalAudit310.all_punctuation_imbalances_verified

-- 《民法典》婚姻家庭编诉讼离婚分居期间、再次起诉与离婚请求权限制（第 1079–1082 条）
#print axioms CnLaw.Semantics.DivorceLitigation.art1079_separation_2yr_and_refiling_1yr_concrete
#print axioms CnLaw.Semantics.DivorceLitigation.art1082_bar_and_exceptions_concrete
#print axioms CnLaw.Semantics.DivorceLitigation.art1079_declared_missing_grants_divorce
#print axioms CnLaw.Semantics.DivorceLitigation.art1079_post_denial_one_year_grants_divorce
#print axioms CnLaw.Semantics.DivorceLitigation.art1079_general_breakdown_requires_failed_mediation
#print axioms CnLaw.Semantics.DivorceLitigation.art1080_dissolution_triggers_iff
#print axioms CnLaw.Semantics.DivorceLitigation.art1081_military_consent_or_major_fault
#print axioms CnLaw.Semantics.DivorceLitigation.art1082_wife_filing_or_court_necessity_lifts_bar
#print axioms CnLaw.Semantics.DivorceLitigation.art1082_pregnancy_always_bars_husband_without_exception
#print axioms CnLaw.Semantics.DivorceLitigation.art1082_all_none_not_pregnant_not_barred

-- 《民法典》合同编债权人撤销权成立、一年/五年期间与行使范围（第 538–542 条及合同编通则解释第 42、45 条）
#print axioms CnLaw.Semantics.CreditorRevocation.art541_one_year_and_five_year_cliff_concrete
#print axioms CnLaw.Semantics.CreditorRevocation.interp42_price_threshold_cross_mul_concrete
#print axioms CnLaw.Semantics.CreditorRevocation.art538_gratuitous_no_counterparty_knowledge_needed
#print axioms CnLaw.Semantics.CreditorRevocation.art539_onerous_requires_counterparty_knowledge
#print axioms CnLaw.Semantics.CreditorRevocation.interp42_related_party_not_bound_by_70_130_threshold
#print axioms CnLaw.Semantics.CreditorRevocation.art540_divisible_revocable_le_claim
#print axioms CnLaw.Semantics.CreditorRevocation.interp45_indivisible_revokes_full_act
#print axioms CnLaw.Semantics.CreditorRevocation.art541_five_year_absolute_cap_extinguishes
#print axioms CnLaw.Semantics.CreditorRevocation.art541_unexercised_none_is_unexercised
#print axioms CnLaw.Semantics.CreditorRevocation.art542_revoked_act_void_ab_initio

-- 《民法典》合同编不安抗辩权中止履行、通知、恢复履行与解除转换（第 527–528 条）
#print axioms CnLaw.Semantics.InsecurityDefense.art527_528_state_machine_concrete
#print axioms CnLaw.Semantics.InsecurityDefense.art527_four_grounds_all_valid_with_evidence
#print axioms CnLaw.Semantics.InsecurityDefense.art527_no_evidence_suspension_is_breach
#print axioms CnLaw.Semantics.InsecurityDefense.art527_no_ground_suspension_is_breach
#print axioms CnLaw.Semantics.InsecurityDefense.art527_not_first_performer_not_applicable
#print axioms CnLaw.Semantics.InsecurityDefense.art528_must_notify_after_valid_suspension
#print axioms CnLaw.Semantics.InsecurityDefense.art528_appropriate_security_requires_resumption
#print axioms CnLaw.Semantics.InsecurityDefense.art528_restored_capacity_prevents_termination
#print axioms CnLaw.Semantics.InsecurityDefense.art528_missing_grace_or_dates_never_auto_terminates
#print axioms CnLaw.Semantics.InsecurityDefense.art528_grace_expired_without_cure_allows_termination

-- 《民法典》买卖合同检验期间、质量保证期、二年通知期限与签收单推定（第 620–623 条）
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art621_two_year_and_warranty_switch_concrete
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art622_art623_short_period_and_receipt_concrete
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art621_seller_bad_faith_always_unrestricted
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art621_missing_delivery_day_undetermined
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art621_agreed_period_no_notice_deemed_conforming
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art621_warranty_overrides_two_year_cap
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art622_statutory_floor_never_shortened
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art622_too_short_agreed_period_only_binds_apparent
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art623_contrary_evidence_rebuts_presumption
#print axioms CnLaw.Semantics.SaleInspectionPeriod.art623_presumption_requires_no_agreed_period_and_listed_specs

-- 《民法典》第 807 条及施工合同司法解释（一）建设工程价款优先受偿权行使期限、顺位与放弃限制
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp41_18month_and_reasonable_cliff_concrete
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp36_allocation_conservation_concrete
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp36_contractor_outranks_mortgage_and_ordinary
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp36_proceeds_conserved
#print axioms CnLaw.Semantics.ConstructionPricePriority.art807_unsuitable_project_denied
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp35_non_contractor_denied
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp37_decoration_suitable_supported
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp41_effective_deadline_never_exceeds_540
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp42_waiver_harming_workers_invalid
#print axioms CnLaw.Semantics.ConstructionPricePriority.interp42_waiver_not_harming_workers_denies

-- 《民法典》侵权责任编机动车交通事故三层赔偿顺位与好意同乘减责（第 1213、1217 条）
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1213_three_tier_boundaries_concrete
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1217_gratuitous_ride_all_branches_concrete
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1213_allocation_conserved
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1213_not_at_fault_returns_none
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1213_within_compulsory_limit_zero_commercial_and_tortfeasor
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1213_no_commercial_insurance_tortfeasor_pays_remainder
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1213_tier_caps_respected
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1217_operating_vehicle_no_reduction
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1217_intentional_or_gross_negligence_bars_reduction
#print axioms CnLaw.Semantics.TrafficCompensationOrder.art1217_reduction_iff

-- Integrated from PR #240
-- TortLiabilityBoundaries: v3 resubmission.
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.selfRisk_noLiability_iff
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.selfRisk_exception_blocks_exemption
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.organizerRoute_iff
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.safety_direct_iff
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.safety_supplementary_iff
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.safety_no_liability_iff
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.third_party_never_direct
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.recourse_iff
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.ride_reduced_iff
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.ride_exception_blocks_reduction
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.ride_never_exempts
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.fault_blocks_self_risk_and_ride_leniency
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.selfRisk_example
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.selfRisk_gross_negligence_example
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.safety_supplementary_example
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.ride_reduced_example
#print axioms CnLaw.Semantics.TortLiabilityBoundaries.ride_gross_negligence_example

-- Integrated from PR #388
-- 债权转让后的抵销依据（《民法典》第549条）

-- Integrated from PR #389
-- 不当得利返还与损失赔偿依据（《民法典》第985–987条）

-- Integrated from PR #222
#print axioms CnLaw.Semantics.DomesticAnnualTaxRows.unsupported_iff
#print axioms CnLaw.Semantics.DomesticAnnualTaxRows.eligible_lines
#print axioms CnLaw.Semantics.DomesticAnnualTaxRows.ordinary_lines
#print axioms CnLaw.Semantics.DomesticAnnualTaxRows.equivalent_to_direct_tax_for_all_inputs
#print axioms CnLaw.Semantics.DomesticAnnualTaxRows.worked_example
#print axioms CnLaw.Semantics.DomesticAnnualTaxRows.cap_and_one_yuan_above
#print axioms CnLaw.Semantics.DomesticAnnualTaxRows.earlier_form_excluded
#print axioms CnLaw.Semantics.DomesticAnnualSettlement.unsupported_iff
#print axioms CnLaw.Semantics.DomesticAnnualSettlement.row_identities
#print axioms CnLaw.Semantics.DomesticAnnualSettlement.balance_sign
#print axioms CnLaw.Semantics.DomesticAnnualSettlement.prepay_increase
#print axioms CnLaw.Semantics.DomesticAnnualSettlement.linked
#print axioms CnLaw.Semantics.DomesticAnnualSettlement.worked_example
#print axioms CnLaw.Semantics.DomesticAnnualFinalTax.supported_iff
#print axioms CnLaw.Semantics.DomesticAnnualFinalTax.exact_result
#print axioms CnLaw.Semantics.DomesticAnnualFinalTax.signed_balance_identity
#print axioms CnLaw.Semantics.DomesticAnnualFinalTax.worked_example
#print axioms CnLaw.Semantics.BusinessEntertainmentAdjustment.caps
#print axioms CnLaw.Semantics.BusinessEntertainmentAdjustment.switch_at
#print axioms CnLaw.Semantics.BusinessEntertainmentAdjustment.booking_reconciles
#print axioms CnLaw.Semantics.BusinessEntertainmentAdjustment.rejects_fractional_fen
#print axioms CnLaw.Semantics.BusinessEntertainmentAdjustment.transfers_exact_totals
#print axioms CnLaw.Semantics.BusinessEntertainmentAdjustment.threshold_and_fraction_examples
#print axioms CnLaw.Semantics.BusinessEntertainmentAdjustment.worked_example
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.month_bounds
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.outside_window
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.start_stop_and_cap
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.rejects_iff
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.annual_exact
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.totals_split
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.directions
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.month_examples
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.residual_and_rejection_examples
#print axioms CnLaw.Semantics.ProductionMachineDepreciation.offset_and_final_example
#print axioms CnLaw.Semantics.WageAndWelfareAdjustment.welfare_caps
#print axioms CnLaw.Semantics.WageAndWelfareAdjustment.wage_cap_binds
#print axioms CnLaw.Semantics.WageAndWelfareAdjustment.no_deductible_wage_no_welfare
#print axioms CnLaw.Semantics.WageAndWelfareAdjustment.rejects_iff
#print axioms CnLaw.Semantics.WageAndWelfareAdjustment.reconciles
#print axioms CnLaw.Semantics.WageAndWelfareAdjustment.welfare_threshold_examples
#print axioms CnLaw.Semantics.WageAndWelfareAdjustment.worked_example
#print axioms CnLaw.Semantics.PublicBenefitDonation.total_deducted
#print axioms CnLaw.Semantics.PublicBenefitDonation.older_first
#print axioms CnLaw.Semantics.PublicBenefitDonation.ledger_rolls_without_expired
#print axioms CnLaw.Semantics.PublicBenefitDonation.conservation
#print axioms CnLaw.Semantics.PublicBenefitDonation.adjustments_not_netted
#print axioms CnLaw.Semantics.PublicBenefitDonation.rejects_fractional_cap
#print axioms CnLaw.Semantics.PublicBenefitDonation.nonbinding_exact
#print axioms CnLaw.Semantics.PublicBenefitDonation.fractional_examples
#print axioms CnLaw.Semantics.PublicBenefitDonation.nonpositive_profit
#print axioms CnLaw.Semantics.PublicBenefitDonation.expiration_example
#print axioms CnLaw.Semantics.PublicBenefitDonation.worked_example
#print axioms CnLaw.Semantics.AdvertisingCarryforward.current_before_older
#print axioms CnLaw.Semantics.AdvertisingCarryforward.deduction_and_ledger
#print axioms CnLaw.Semantics.AdvertisingCarryforward.no_expiry_when_no_headroom
#print axioms CnLaw.Semantics.AdvertisingCarryforward.ineligible_not_carried
#print axioms CnLaw.Semantics.AdvertisingCarryforward.split_after_netting
#print axioms CnLaw.Semantics.AdvertisingCarryforward.rejects_iff
#print axioms CnLaw.Semantics.AdvertisingCarryforward.nonbinding_exact
#print axioms CnLaw.Semantics.AdvertisingCarryforward.fractional_examples
#print axioms CnLaw.Semantics.AdvertisingCarryforward.two_year_example
#print axioms CnLaw.Semantics.AdvertisingCarryforward.worked_example
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.rejects_form
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.rejects_nonconsecutive
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.rejects_scope
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.successful_stages
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.balances_and_next_year
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.tax_base_reconciles
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.exact_conversion
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_main_lines
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_pay_zero_refund
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_second_year
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_exclusions
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_sme_cap
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_loss_from_one_year_to_next
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.rejects_unsupported_relief
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.deemed_sales_rows_separate
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_project_relief_guard
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_deemed_sales_not_netted
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_fractional_caps
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.full_exemption_limit_iff
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.ordinary_losses_not_rejected
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_project_relief_cannot_create_loss
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_relief_uses_adjusted_income
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.investment_limit_iff
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_investment27_exact_and_over
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_investment27_after_relief_and_losses
#print axioms CnLaw.Semantics.DomesticAnnualTaxPipeline.acceptance_investment27_negative_income

-- Integrated from PR #357
#print axioms CnLaw.Semantics.VatSimplifiedBaseline.wholeFen_iff
#print axioms CnLaw.Semantics.VatSimplifiedBaseline.noWholeFen_iff
#print axioms CnLaw.Semantics.VatSimplifiedBaseline.baseline_mono
#print axioms CnLaw.Semantics.VatSimplifiedBaseline.baseline_strict
#print axioms CnLaw.Semantics.VatSimplifiedBaseline.baseline_add
#print axioms CnLaw.Semantics.VatSimplifiedBaseline.wholeYuan_exact

-- Integrated from PR #365
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.receipt_and_claim
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.only_claim
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.choose_invoice_iff
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.choose_ordinary_iff
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.choose_tie_iff
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.choose_date
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.assessed_issued
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.assessed_no_invoice
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.unknown_invoice
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.unknown_claim
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.unknown_receipt
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.unsupported_scope
#print axioms CnLaw.Semantics.VatGoodsTaxPoint.preTransaction_requires_review

-- Integrated from PR #366
#print axioms CnLaw.Semantics.VatMonthlySmallPolicy.select_none_iff
#print axioms CnLaw.Semantics.VatMonthlySmallPolicy.below_exempt_iff
#print axioms CnLaw.Semantics.VatMonthlySmallPolicy.full_base_iff
#print axioms CnLaw.Semantics.VatMonthlySmallPolicy.reduced_exact_iff
#print axioms CnLaw.Semantics.VatMonthlySmallPolicy.reduced_fractional_iff

-- Integrated from PR #346
#print axioms CnLaw.Semantics.TrainingServicePeriod.provisions_pinned
#print axioms CnLaw.Semantics.TrainingServicePeriod.agreement_scope_gates
#print axioms CnLaw.Semantics.TrainingServicePeriod.agreement_evidence_gates
#print axioms CnLaw.Semantics.TrainingServicePeriod.agreement_checks_iff
#print axioms CnLaw.Semantics.TrainingServicePeriod.scope_gates
#print axioms CnLaw.Semantics.TrainingServicePeriod.departure_gates
#print axioms CnLaw.Semantics.TrainingServicePeriod.employer_art26_same_caps
#print axioms CnLaw.Semantics.TrainingServicePeriod.trigger_needs_agreement
#print axioms CnLaw.Semantics.TrainingServicePeriod.trigger_without_agreed_penalty
#print axioms CnLaw.Semantics.TrainingServicePeriod.stipulated_needs_fees_and_allocation
#print axioms CnLaw.Semantics.TrainingServicePeriod.invalid_duration_iff
#print axioms CnLaw.Semantics.TrainingServicePeriod.assessed_bounds
#print axioms CnLaw.Semantics.TrainingServicePeriod.claim_cap_iff
#print axioms CnLaw.Semantics.TrainingServicePeriod.assessed_claim_iff
#print axioms CnLaw.Semantics.TrainingServicePeriod.no_service_yet
#print axioms CnLaw.Semantics.TrainingServicePeriod.service_completed
#print axioms CnLaw.Semantics.TrainingServicePeriod.zero_money
#print axioms CnLaw.Semantics.TrainingServicePeriod.one_fen_threshold
#print axioms CnLaw.Semantics.TrainingServicePeriod.claim_cap_nonincreasing
#print axioms CnLaw.Semantics.TrainingServicePeriod.half_served_examples
#print axioms CnLaw.Semantics.TrainingServicePeriod.over_fee_agreement_example

-- Integrated from PR #372
#print axioms CnLaw.Semantics.CrossLocalMinimumWage.registration_iff
#print axioms CnLaw.Semantics.CrossLocalMinimumWage.performance_iff
#print axioms CnLaw.Semantics.CrossLocalMinimumWage.pending_iff
#print axioms CnLaw.Semantics.CrossLocalMinimumWage.zero_rates_pending
#print axioms CnLaw.Semantics.CrossLocalMinimumWage.one_fen_boundary

-- Integrated from PR #316
#print axioms CnLaw.Generated.disability_allowance_measures_numbering_ok
#print axioms CnLaw.Generated.disability_allowance_measures_increasing_ok
#print axioms CnLaw.Semantics.DisabilityAllowance.initialRoute_none_iff
#print axioms CnLaw.Semantics.DisabilityAllowance.initialRoute_article3_iff
#print axioms CnLaw.Semantics.DisabilityAllowance.initialRoute_article4_iff
#print axioms CnLaw.Semantics.DisabilityAllowance.initialRoute_article5_iff
#print axioms CnLaw.Semantics.DisabilityAllowance.continued_none_iff
#print axioms CnLaw.Semantics.DisabilityAllowance.continued_recalculate_iff
#print axioms CnLaw.Semantics.DisabilityAllowance.continued_article4_before_boundary
#print axioms CnLaw.Semantics.DisabilityAllowance.continued_article4_after_boundary
#print axioms CnLaw.Semantics.DisabilityAllowance.continued_article5_no_switch
#print axioms CnLaw.Semantics.DisabilityAllowance.target_provisions_pinned
#print axioms CnLaw.Semantics.DisabilityAllowance.acceptance_examples

-- Integrated from PR #327
#print axioms CnLaw.Generated.occupational_annuity_measures_numbering_ok
#print axioms CnLaw.Generated.occupational_annuity_measures_increasing_ok
#print axioms CnLaw.Generated.pension_fund_investment_numbering_ok
#print axioms CnLaw.Generated.pension_fund_investment_increasing_ok
#print axioms CnLaw.Semantics.OccupationalAnnuity.contribution_rates_exact
#print axioms CnLaw.Semantics.OccupationalAnnuity.post_fully_fiscal
#print axioms CnLaw.Semantics.OccupationalAnnuity.post_not_fully_fiscal
#print axioms CnLaw.Semantics.OccupationalAnnuity.post_personal_always_cash
#print axioms CnLaw.Semantics.OccupationalAnnuity.post_total
#print axioms CnLaw.Semantics.OccupationalAnnuity.post_zero
#print axioms CnLaw.Semantics.OccupationalAnnuity.post_one_fen
#print axioms CnLaw.Semantics.OccupationalAnnuity.fund_none_iff
#print axioms CnLaw.Semantics.OccupationalAnnuity.fund_some_iff
#print axioms CnLaw.Semantics.OccupationalAnnuity.fund_last_day
#print axioms CnLaw.Semantics.OccupationalAnnuity.fund_retirement_day
#print axioms CnLaw.Semantics.OccupationalAnnuity.fund_conserves
#print axioms CnLaw.Semantics.OccupationalAnnuity.fund_cannot_repeat
#print axioms CnLaw.Semantics.OccupationalAnnuity.ten_thousand_yuan_postings

-- 上海城乡居民基本养老保险办法第十六条
#print axioms CnLaw.Generated.shanghai_resident_pension_measures_numbering_ok
#print axioms CnLaw.Generated.shanghai_resident_pension_measures_increasing_ok
#print axioms CnLaw.Semantics.ShanghaiResidentPensionDeath.stopped_none_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionDeath.stopped_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionDeath.december_rollover
#print axioms CnLaw.Semantics.ShanghaiResidentPensionDeath.funding_none_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionDeath.funding_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionDeath.recovery_boundary
#print axioms CnLaw.Semantics.ShanghaiResidentPensionDeath.june_example
#print axioms CnLaw.Semantics.ShanghaiResidentPensionDeath.edition_boundaries

-- Shanghai long-term care insurance pilot, Articles 3, 8, 13 and 26.
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.outside_version_iff
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.in_version
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.participation_iff
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.application_iff
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.assessment_iff
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.eligibility_iff
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.under_sixty
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.not_enrolled
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.expired
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.grade_bounds
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.scheme_comparison
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.boundary_pair

-- 上海城乡居保集体补助与个人账户（沪府规〔2023〕18号第七、十条）
#print axioms CnLaw.Semantics.ShanghaiCollectiveCredit.outsideScope_iff
#print axioms CnLaw.Semantics.ShanghaiCollectiveCredit.overLimit_iff
#print axioms CnLaw.Semantics.ShanghaiCollectiveCredit.credited_iff
#print axioms CnLaw.Semantics.ShanghaiCollectiveCredit.zero_and_one_fen
#print axioms CnLaw.Semantics.ShanghaiCollectiveCredit.cap_boundary
#print axioms CnLaw.Semantics.ShanghaiCollectiveCredit.hypothetical_boundary
#print axioms CnLaw.Semantics.ShanghaiCollectiveCredit.published_schedule
#print axioms CnLaw.Semantics.ShanghaiCollectiveCredit.implementation_window

-- Occupational annuity, Article 8.
#print axioms CnLaw.Semantics.OccupationalAnnuityTransfer.unresolved_iff
#print axioms CnLaw.Semantics.OccupationalAnnuityTransfer.transfer_iff
#print axioms CnLaw.Semantics.OccupationalAnnuityTransfer.retention_iff
#print axioms CnLaw.Semantics.OccupationalAnnuityTransfer.balance_preserved
#print axioms CnLaw.Semantics.OccupationalAnnuityTransfer.zero_and_one_fen
#print axioms CnLaw.Semantics.OccupationalAnnuityTransfer.enterprise_example

#print axioms CnLaw.Semantics.OccupationalAnnuityElection.pending_iff
#print axioms CnLaw.Semantics.OccupationalAnnuityElection.prerequisites_unmet_iff
#print axioms CnLaw.Semantics.OccupationalAnnuityElection.first_choice
#print axioms CnLaw.Semantics.OccupationalAnnuityElection.insurance_terms
#print axioms CnLaw.Semantics.OccupationalAnnuityElection.account_terms
#print axioms CnLaw.Semantics.OccupationalAnnuityElection.same_method
#print axioms CnLaw.Semantics.OccupationalAnnuityElection.change_denied_iff
#print axioms CnLaw.Semantics.OccupationalAnnuityElection.before_first_payment
#print axioms CnLaw.Semantics.OccupationalAnnuityElection.after_three_months

-- 沪人社规〔2024〕4号五（五）
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.next_month_exact
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.suspended_iff
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.community_excluded
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.outside_receipt
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.completion_alone
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.before_review
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.inconsistent_review_iff
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.reviewed_iff
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.march_april_may
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.december_application_january_review
#print axioms CnLaw.Semantics.ShanghaiPensionResumption.corpus_window

-- Integrated from PR #328
#print axioms CnLaw.Generated.shanghai_resident_pension_implementation_numbering_ok
#print axioms CnLaw.Generated.shanghai_resident_pension_implementation_increasing_ok
#print axioms CnLaw.Generated.shanghai_resident_pension_subsidy_numbering_ok
#print axioms CnLaw.Generated.shanghai_resident_pension_subsidy_increasing_ok
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.pending_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.next_month
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.december
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.zero_rate
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.version_window
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.full_year
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.rounding_least
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.rounding_edges
#print axioms CnLaw.Semantics.ShanghaiResidentPensionInterest.september_example
#print axioms CnLaw.Semantics.ShanghaiResidentPensionSubsidy.subsidy_none_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionSubsidy.annual_tier_positive
#print axioms CnLaw.Semantics.ShanghaiResidentPensionSubsidy.same_tier_boundary
#print axioms CnLaw.Semantics.ShanghaiResidentPensionSubsidy.zero_subsidy_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionSubsidy.zero_and_one_fen_rejected
#print axioms CnLaw.Semantics.ShanghaiResidentPensionSubsidy.same_1700_yuan
#print axioms CnLaw.Semantics.ShanghaiResidentPensionSubsidy.version_endpoints
#print axioms CnLaw.Semantics.ShanghaiResidentPensionSubsidy.version_endpoints_match_corpus

-- Shanghai Notice No. 4 (2024), X(2).
#print axioms CnLaw.Semantics.ShanghaiTownPensionTransfer.none_iff
#print axioms CnLaw.Semantics.ShanghaiTownPensionTransfer.credit_iff
#print axioms CnLaw.Semantics.ShanghaiTownPensionTransfer.application_alone
#print axioms CnLaw.Semantics.ShanghaiTownPensionTransfer.overlap
#print axioms CnLaw.Semantics.ShanghaiTownPensionTransfer.no_prior_resident_months
#print axioms CnLaw.Semantics.ShanghaiTownPensionTransfer.no_one_fen_transfer
#print axioms CnLaw.Semantics.ShanghaiTownPensionTransfer.eight_plus_seven
#print axioms CnLaw.Semantics.ShanghaiTownPensionTransfer.version_matches_corpus

-- Integrated from PR #331
#print axioms CnLaw.Generated.personal_pension_tax_notice_numbering_ok
#print axioms CnLaw.Generated.personal_pension_tax_notice_increasing_ok
#print axioms CnLaw.Generated.personal_pension_withdrawal_notice_numbering_ok
#print axioms CnLaw.Generated.personal_pension_withdrawal_notice_increasing_ok
#print axioms CnLaw.Semantics.PersonalPensionOpening.ready_iff
#print axioms CnLaw.Semantics.PersonalPensionOpening.fresh_iff
#print axioms CnLaw.Semantics.PersonalPensionOpening.existing_iff
#print axioms CnLaw.Semantics.PersonalPensionOpening.parallel_excluded
#print axioms CnLaw.Semantics.PersonalPensionOpening.multiple_excluded
#print axioms CnLaw.Semantics.PersonalPensionOpening.failed_checks
#print axioms CnLaw.Semantics.PersonalPensionOpening.resident_boundary

#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.includes_iff
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.window_endpoints
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.aligned_iff
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.contribution_excluded
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.contribution_covered
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.contribution_missing
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.total_missing_iff
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.outside_catalogue_cannot_close_gap
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.compare_triggered_iff
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.compare_not_triggered_iff
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.equality_and_one_fen
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.missing_window
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.before_effective_day
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.assess_needs_review_iff
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.assess_verified
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.verified_empty_ledger
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.provision_pinned
#print axioms CnLaw.Semantics.PersonalPensionMedicalExpenses.acceptance_examples

-- 个人养老金跨行换户（人社部发〔2022〕70号）
#print axioms CnLaw.Generated.personal_pension_measures_numbering_ok
#print axioms CnLaw.Generated.personal_pension_measures_increasing_ok
#print axioms CnLaw.Semantics.PersonalPensionTransfer.change_missing_iff
#print axioms CnLaw.Semantics.PersonalPensionTransfer.change_restricted
#print axioms CnLaw.Semantics.PersonalPensionTransfer.original_missing
#print axioms CnLaw.Semantics.PersonalPensionTransfer.original_restricted
#print axioms CnLaw.Semantics.PersonalPensionTransfer.carry_iff
#print axioms CnLaw.Semantics.PersonalPensionTransfer.carry_pending
#print axioms CnLaw.Semantics.PersonalPensionTransfer.carry_exact
#print axioms CnLaw.Semantics.PersonalPensionTransfer.no_reset
#print axioms CnLaw.Semantics.PersonalPensionTransfer.assess_pending
#print axioms CnLaw.Semantics.PersonalPensionTransfer.accepted_iff
#print axioms CnLaw.Semantics.PersonalPensionTransfer.reject_iff
#print axioms CnLaw.Semantics.PersonalPensionTransfer.exact_limit
#print axioms CnLaw.Semantics.PersonalPensionTransfer.one_fen_over
#print axioms CnLaw.Semantics.PersonalPensionTransfer.provisions_pinned
#print axioms CnLaw.Semantics.PersonalPensionTransfer.transfer_example

-- Personal pension withdrawal, item (5): unemployment benefits.
#print axioms CnLaw.Semantics.PersonalPensionUnemployment.provision_pinned
#print axioms CnLaw.Semantics.PersonalPensionUnemployment.before_effective_day
#print axioms CnLaw.Semantics.PersonalPensionUnemployment.needs_review_iff
#print axioms CnLaw.Semantics.PersonalPensionUnemployment.verified_window
#print axioms CnLaw.Semantics.PersonalPensionUnemployment.separated_periods
#print axioms CnLaw.Semantics.PersonalPensionUnemployment.one_month_boundary
#print axioms CnLaw.Semantics.PersonalPensionUnemployment.zero_months
#print axioms CnLaw.Semantics.PersonalPensionUnemployment.acceptance_examples

-- Migrant worker wage funds, Article 33.
#print axioms CnLaw.Semantics.WageFundProtection.source_exists
#print axioms CnLaw.Semantics.WageFundProtection.prohibition_iff
#print axioms CnLaw.Semantics.WageFundProtection.cross_project
#print axioms CnLaw.Semantics.WageFundProtection.same_project
#print axioms CnLaw.Semantics.WageFundProtection.other_purpose
#print axioms CnLaw.Semantics.WageFundProtection.applicable_other_law
#print axioms CnLaw.Semantics.WageFundProtection.ordinary_fund
#print axioms CnLaw.Semantics.WageFundProtection.unknown_fund
#print axioms CnLaw.Semantics.WageFundProtection.pending_iff

-- Integrated from PR #347
#print axioms CnLaw.Generated.construction_wage_guarantee_numbering_ok
#print axioms CnLaw.Generated.construction_wage_guarantee_increasing_ok
#print axioms CnLaw.Generated.migrant_worker_wage_payment_regulation_numbering_ok
#print axioms CnLaw.Generated.migrant_worker_wage_payment_regulation_increasing_ok
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_no_wages
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_cause_ruled_out
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_needs_review_iff
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_calculation
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_bounded_and_conserves
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_balance_shortfall
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_balance_covers
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_zero_balance
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art29_one_fen_boundary
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art30_no_wages
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art30_default_ruled_out
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art30_needs_review_iff
#print axioms CnLaw.Semantics.ConstructionWageAdvance.art30_clears_full_wages
#print axioms CnLaw.Semantics.ConstructionWageAdvance.acceptance

-- Work Injury Insurance Regulations, Article 34
#print axioms CnLaw.Generated.work_injury_regulation_article_34_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_34_increasing_ok
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.source_paths
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.payable_iff
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.pending_iff
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.confirmed_amount
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.three_rates
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.payment_mono
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.zero_pending
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.one_fen
#print axioms CnLaw.Semantics.WorkInjuryLivingCare.monthly_examples

-- Work Injury Insurance Regulations, Article 41 and referral to Article 39
#print axioms CnLaw.Generated.work_injury_regulation_articles_39_41_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_articles_39_41_increasing_ok
#print axioms CnLaw.Semantics.WorkInjuryMissing.source_paths
#print axioms CnLaw.Semantics.WorkInjuryMissing.pending_iff
#print axioms CnLaw.Semantics.WorkInjuryMissing.outside_iff
#print axioms CnLaw.Semantics.WorkInjuryMissing.court_referral_iff
#print axioms CnLaw.Semantics.WorkInjuryMissing.wage_window
#print axioms CnLaw.Semantics.WorkInjuryMissing.from_fourth_month
#print axioms CnLaw.Semantics.WorkInjuryMissing.hardship_conditions
#print axioms CnLaw.Semantics.WorkInjuryMissing.november_boundary
#print axioms CnLaw.Semantics.WorkInjuryMissing.november_example

-- 工伤保险条例第四十四条
#print axioms CnLaw.Generated.work_injury_regulation_article_44_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_44_increasing_ok
#print axioms CnLaw.Semantics.WorkInjuryOverseas.article_path
#print axioms CnLaw.Semantics.WorkInjuryOverseas.suspended_iff
#print axioms CnLaw.Semantics.WorkInjuryOverseas.not_suspended_iff
#print axioms CnLaw.Semantics.WorkInjuryOverseas.outside_iff
#print axioms CnLaw.Semantics.WorkInjuryOverseas.review_iff
#print axioms CnLaw.Semantics.WorkInjuryOverseas.duration_irrelevant
#print axioms CnLaw.Semantics.WorkInjuryOverseas.unable_eighteen_months

-- Integrated from PR #353
#print axioms CnLaw.Generated.work_injury_regulation_article_35_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_35_increasing_ok
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.source_item_path
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.assessment_applies_iff
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.assessment_outside_iff
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.assessment_pending_iff
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.supplement_zero_iff
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.supplement_shortfall
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.supplement_one_fen_boundary
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.supplement_zero_amounts
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.assessed_payment_total
#print axioms CnLaw.Semantics.WorkInjuryRetirementSupplement.monthly_examples

-- Work Injury Insurance Regulations, Article 43(3)
#print axioms CnLaw.Generated.work_injury_regulation_article_43_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_43_increasing_ok
#print axioms CnLaw.Semantics.WorkInjurySecondment.article_path
#print axioms CnLaw.Semantics.WorkInjurySecondment.applies_iff
#print axioms CnLaw.Semantics.WorkInjurySecondment.outside_iff
#print axioms CnLaw.Semantics.WorkInjurySecondment.pending_iff
#print axioms CnLaw.Semantics.WorkInjurySecondment.no_unit_iff
#print axioms CnLaw.Semantics.WorkInjurySecondment.agreement_independent
#print axioms CnLaw.Semantics.WorkInjurySecondment.borrower_never_selected
#print axioms CnLaw.Semantics.WorkInjurySecondment.original_for_all_terms

-- Integrated from PR #358
#print axioms CnLaw.Generated.medical_leave_regulation_numbering_ok
#print axioms CnLaw.Generated.medical_leave_regulation_increasing_ok
#print axioms CnLaw.Generated.shenzhen_wage_payment_numbering_ok
#print axioms CnLaw.Generated.shenzhen_wage_payment_increasing_ok
#print axioms CnLaw.Semantics.MedicalLeave.quota_lt_window
#print axioms CnLaw.Semantics.MedicalLeave.all_quota_window_pairs
#print axioms CnLaw.Semantics.MedicalLeave.art3_rejects_bad_service
#print axioms CnLaw.Semantics.MedicalLeave.art3_under_ten
#print axioms CnLaw.Semantics.MedicalLeave.art3_over_ten
#print axioms CnLaw.Semantics.MedicalLeave.art3_exact_total_ten
#print axioms CnLaw.Semantics.MedicalLeave.art3_exact_employer_five
#print axioms CnLaw.Semantics.MedicalLeave.art3_other_employer_endpoints
#print axioms CnLaw.Semantics.MedicalLeave.used_append
#print axioms CnLaw.Semantics.MedicalLeave.return_to_work_keeps_credit
#print axioms CnLaw.Semantics.MedicalLeave.ledger_rejects_outside_or_overlap
#print axioms CnLaw.Semantics.MedicalLeave.ledger_rejects_empty_span
#print axioms CnLaw.Semantics.MedicalLeave.ledger_rejects_zero_sick_credit
#print axioms CnLaw.Semantics.MedicalLeave.ledger_accepts_last_span_at_end
#print axioms CnLaw.Semantics.MedicalLeave.threshold_reached_iff
#print axioms CnLaw.Semantics.MedicalLeave.threshold_exact_and_one_unit_short
#print axioms CnLaw.Semantics.MedicalLeave.assess_unconfirmed_scope
#print axioms CnLaw.Semantics.MedicalLeave.assess_missing_service
#print axioms CnLaw.Semantics.MedicalLeave.assess_missing_window
#print axioms CnLaw.Semantics.MedicalLeave.assess_missing_ledger
#print axioms CnLaw.Semantics.MedicalLeave.assess_result
#print axioms CnLaw.Semantics.MedicalLeave.assess_return_to_work_keeps_balance
#print axioms CnLaw.Semantics.MedicalLeave.assess_invalid_window_or_ledger
#print axioms CnLaw.Semantics.MedicalLeave.assess_confirmed_no_credit
#print axioms CnLaw.Semantics.MedicalLeave.example_eight_and_two

-- 国发〔2015〕48号，第38条
#print axioms CnLaw.Semantics.PensionFutures.source_valid
#print axioms CnLaw.Semantics.PensionFutures.cap_pending_iff
#print axioms CnLaw.Semantics.PensionFutures.cap_pass_iff
#print axioms CnLaw.Semantics.PensionFutures.cap_fail_iff
#print axioms CnLaw.Semantics.PensionFutures.zero_boundaries
#print axioms CnLaw.Semantics.PensionFutures.assess_pass_iff
#print axioms CnLaw.Semantics.PensionFutures.assess_fail_iff
#print axioms CnLaw.Semantics.PensionFutures.assess_pending_iff
#print axioms CnLaw.Semantics.PensionFutures.equality_and_one_fen
#print axioms CnLaw.Semantics.PensionFutures.nonhedging_fails
#print axioms CnLaw.Semantics.PensionFutures.stock_index_examples

#print axioms CnLaw.Semantics.MedicalInsuranceTransfer.follows_iff
#print axioms CnLaw.Semantics.MedicalInsuranceTransfer.employee_never_optional
#print axioms CnLaw.Semantics.MedicalInsuranceTransfer.employee_negative_iff
#print axioms CnLaw.Semantics.MedicalInsuranceTransfer.employee_pending_iff
#print axioms CnLaw.Semantics.MedicalInsuranceTransfer.resident_permission_iff
#print axioms CnLaw.Semantics.MedicalInsuranceTransfer.resident_negative_iff
#print axioms CnLaw.Semantics.MedicalInsuranceTransfer.resident_pending_iff

-- Integrated from PR #373
#print axioms CnLaw.Generated.employee_pension_decision_numbering_ok
#print axioms CnLaw.Generated.employee_pension_decision_increasing_ok
#print axioms CnLaw.Semantics.EmployeePensionPaymentMonths.scheduleMonths_none_iff
#print axioms CnLaw.Semantics.EmployeePensionPaymentMonths.scheduleMonths_pos
#print axioms CnLaw.Semantics.EmployeePensionPaymentMonths.monthlyStandard_none_iff
#print axioms CnLaw.Semantics.EmployeePensionPaymentMonths.monthlyStandard_of_schedule
#print axioms CnLaw.Semantics.EmployeePensionPaymentMonths.monthlyStandard_zero_and_one_fen
#print axioms CnLaw.Semantics.EmployeePensionPaymentMonths.schedule_endpoints
#print axioms CnLaw.Semantics.EmployeePensionPaymentMonths.same_balance_examples

-- Social Insurance Law, Article 30.
#print axioms CnLaw.Semantics.MedicalAdvance.scope_iff
#print axioms CnLaw.Semantics.MedicalAdvance.excluded
#print axioms CnLaw.Semantics.MedicalAdvance.no_duplicate
#print axioms CnLaw.Semantics.MedicalAdvance.self_payment_irrelevant
#print axioms CnLaw.Semantics.MedicalAdvance.unpaid_branches
#print axioms CnLaw.Semantics.MedicalAdvance.review_iff
#print axioms CnLaw.Semantics.MedicalAdvance.advance_iff
#print axioms CnLaw.Semantics.MedicalAdvance.zero_assessment
#print axioms CnLaw.Semantics.MedicalAdvance.zero_and_one_fen
#print axioms CnLaw.Semantics.MedicalAdvance.actual_boundary
#print axioms CnLaw.Semantics.MedicalAdvance.demand_iff
#print axioms CnLaw.Semantics.MedicalAdvance.after_payment
#print axioms CnLaw.Semantics.MedicalAdvance.provisions_pinned
#print axioms CnLaw.Semantics.MedicalAdvance.acceptance

-- Integrated from PR #380
#print axioms CnLaw.Generated.social_insurance_fund_advance_measures_numbering_ok
#print axioms CnLaw.Generated.social_insurance_fund_advance_measures_increasing_ok
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.employer_duty_iff
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.scope_boundaries
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.application_boundaries
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.notice_boundaries
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.missing_fund_items
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.overpayment_record_needs_review
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.no_duplicate_or_zero_advance
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.missing_deadline_needs_review
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.payment_window_boundary
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.advance_due_iff
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.one_fen_shortfall
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.disbursement_unconfirmed_or_zero
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.repayment_principal_iff
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.unverified_disbursement_needs_review
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.target_provisions_pinned
#print axioms CnLaw.Semantics.WorkInjuryFundAdvance.acceptance_examples

-- 支付令分项异议与申请执行
#print axioms CnLaw.Semantics.PaymentOrderClaims.neutral_prepend
#print axioms CnLaw.Semantics.PaymentOrderClaims.other_claims
#print axioms CnLaw.Semantics.PaymentOrderClaims.late
#print axioms CnLaw.Semantics.PaymentOrderClaims.ineffective
#print axioms CnLaw.Semantics.PaymentOrderClaims.last_day
#print axioms CnLaw.Semantics.PaymentOrderClaims.lapsed_iff
#print axioms CnLaw.Semantics.PaymentOrderClaims.may_apply_iff
#print axioms CnLaw.Semantics.PaymentOrderClaims.complement
#print axioms CnLaw.Semantics.PaymentOrderClaims.before_expiry
#print axioms CnLaw.Semantics.PaymentOrderClaims.empty
#print axioms CnLaw.Semantics.PaymentOrderClaims.two_claims

-- 核验法院调解书最后签收与协议签章生效的分流
#print axioms CnLaw.Semantics.CourtMediation.sources_live
#print axioms CnLaw.Semantics.CourtMediation.both_missing_iff
#print axioms CnLaw.Semantics.CourtMediation.parties_symmetric
#print axioms CnLaw.Semantics.CourtMediation.both_by
#print axioms CnLaw.Semantics.CourtMediation.all_four
#print axioms CnLaw.Semantics.CourtMediation.missing_mark
#print axioms CnLaw.Semantics.CourtMediation.must_judge
#print axioms CnLaw.Semantics.CourtMediation.last_receipt
#print axioms CnLaw.Semantics.CourtMediation.pending_receipt
#print axioms CnLaw.Semantics.CourtMediation.omitted_iff
#print axioms CnLaw.Semantics.CourtMediation.agreed_iff
#print axioms CnLaw.Semantics.CourtMediation.later_refusal
#print axioms CnLaw.Semantics.CourtMediation.annex_difference
#print axioms CnLaw.Semantics.CourtMediation.example_dates

-- Integrated from PR #381
#print axioms CnLaw.Generated.women_workers_protection_numbering_ok
#print axioms CnLaw.Generated.women_workers_protection_increasing_ok
#print axioms CnLaw.Generated.child_labor_prohibition_numbering_ok
#print axioms CnLaw.Generated.child_labor_prohibition_increasing_ok
#print axioms CnLaw.Generated.social_insurance_handling_article_55_numbering_ok
#print axioms CnLaw.Generated.social_insurance_handling_article_55_increasing_ok
#print axioms CnLaw.Semantics.BreastfeedingProtection.unknown_worker_needs_review
#print axioms CnLaw.Semantics.BreastfeedingProtection.unknown_nursing_facts_need_review
#print axioms CnLaw.Semantics.BreastfeedingProtection.outside_scope
#print axioms CnLaw.Semantics.BreastfeedingProtection.known_no_nursing
#print axioms CnLaw.Semantics.BreastfeedingProtection.one_infant_under_one
#print axioms CnLaw.Semantics.BreastfeedingProtection.one_infant_at_or_above_one
#print axioms CnLaw.Semantics.BreastfeedingProtection.multiple_birth_hours
#print axioms CnLaw.Semantics.BreastfeedingProtection.all_at_or_above_one
#print axioms CnLaw.Semantics.BreastfeedingProtection.no_multiple_birth_base_hour
#print axioms CnLaw.Semantics.BreastfeedingProtection.unconfirmed_multiple_birth_needs_review
#print axioms CnLaw.Semantics.BreastfeedingProtection.mixed_age_bands_need_review
#print axioms CnLaw.Semantics.BreastfeedingProtection.applied_duties
#print axioms CnLaw.Semantics.BreastfeedingProtection.acceptance

-- 《民法典》合同编买卖章所有权保留买卖取回权、75%边界与再出卖清算（第 641-643 条及买卖合同解释第 26 条）
#print axioms CnLaw.Semantics.RetentionOfTitleSale.art641_opposition_truth_table_concrete
#print axioms CnLaw.Semantics.RetentionOfTitleSale.art641_unregistered_good_faith_requires_registration
#print axioms CnLaw.Semantics.RetentionOfTitleSale.art642_retrieval_right_iff
#print axioms CnLaw.Semantics.RetentionOfTitleSale.art642_retrieval_grounds_concrete
#print axioms CnLaw.Semantics.RetentionOfTitleSale.art642_effective_right_and_route_concrete
#print axioms CnLaw.Semantics.RetentionOfTitleSale.interp26_75_percent_cliff_concrete
#print axioms CnLaw.Semantics.RetentionOfTitleSale.interp26_75_cliff_iff_quarter_ratio
#print axioms CnLaw.Semantics.RetentionOfTitleSale.art643_1_redemption_period_discipline
#print axioms CnLaw.Semantics.RetentionOfTitleSale.art643_2_redemption_blocks_resale
#print axioms CnLaw.Semantics.RetentionOfTitleSale.art643_2_liquidation_conserved

-- 《人身损害赔偿解释》残疾赔偿金、死亡赔偿金二十年分段、丧葬费六个月与被扶养人生活费计算（第 12、14、15、17 条）
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp12_15_17_years_age_cliffs_concrete
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp12_15_17_years_bounded_5_to_20
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp12_disability_compensation_both_branches
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp12_15_tiered_amounts_concrete
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp15_death_compensation_capped_at_20_year_income
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp14_funeral_expenses_six_months_concrete
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp17_dependent_minor_years_to_eighteen
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp17_dependent_adult_qualified_years
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp17_dependent_adult_unqualified_none
#print axioms CnLaw.Semantics.PersonalInjuryDamages.interp17_dependent_amounts_concrete

-- 行政处罚当场决定与当场收缴
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.sources_live
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.deferred_iff
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.fine_iff
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.warning_iff
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.no_collection
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.collection_deferred_iff
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.art57_iff
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.art51_collection_iff
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.separation_iff
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.small_fine
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.enforcement_exception
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.refusal_iff
#print axioms CnLaw.Semantics.AdministrativeOnSiteFine.citizen_101

-- 《行政处罚法》追责时效分档、一事不再罚款与从旧兼从轻（第 29、36、37 条）
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art36_two_year_discovery_cliff_concrete
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art36_five_year_tier_discovery_cliff_concrete
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art36_continuous_start_shift_cliff_concrete
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art29_higher_norm_single_fine_concrete
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art37_from_old_plus_lighter_new_concrete
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art36_two_year_in_time_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art36_continuous_in_time_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art36_out_of_scope_none
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art29_single_fine_conservation
#print axioms CnLaw.Semantics.AdministrativePenaltyLimitation.art37_apply_new_iff

-- 《工伤保险条例》第26、28条再次鉴定与复查鉴定申请
#print axioms CnLaw.Semantics.WorkInjuryAssessment.provisions_pinned
#print axioms CnLaw.Semantics.WorkInjuryAssessment.reassess_pending_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.review_pending_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.reassess_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.review_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.receipt_boundaries
#print axioms CnLaw.Semantics.WorkInjuryAssessment.decision_boundaries
#print axioms CnLaw.Semantics.WorkInjuryAssessment.expired_but_reviewable
#print axioms CnLaw.Semantics.WorkInjuryAssessment.acceptance_examples

-- 广东省工伤保险条例第十条第一款第（三）项、第二款及第十一条
#print axioms CnLaw.Semantics.GuangdongAcutePoisoning.statutoryBar_iff
#print axioms CnLaw.Semantics.GuangdongAcutePoisoning.deemed_iff
#print axioms CnLaw.Semantics.GuangdongAcutePoisoning.checkOtherRoutes_iff
#print axioms CnLaw.Semantics.GuangdongAcutePoisoning.countyCanteen
#print axioms CnLaw.Semantics.GuangdongAcutePoisoning.outpatientOnly

-- 行政处罚法第 63 条第 1 款、第 64 条第（一）（二）项及第 85 条。
#print axioms CnLaw.Semantics.PenaltyHearing.sources_exist
#print axioms CnLaw.Semantics.PenaltyHearing.inform_iff
#print axioms CnLaw.Semantics.PenaltyHearing.combined_penalties
#print axioms CnLaw.Semantics.PenaltyHearing.other_grounds
#print axioms CnLaw.Semantics.PenaltyHearing.before_request
#print axioms CnLaw.Semantics.PenaltyHearing.outside_iff
#print axioms CnLaw.Semantics.PenaltyHearing.organize_iff
#print axioms CnLaw.Semantics.PenaltyHearing.late_iff
#print axioms CnLaw.Semantics.PenaltyHearing.timely_iff
#print axioms CnLaw.Semantics.PenaltyHearing.notices_iff
#print axioms CnLaw.Semantics.PenaltyHearing.missing_blocks
#print axioms CnLaw.Semantics.PenaltyHearing.shortfall
#print axioms CnLaw.Semantics.PenaltyHearing.two_deadlines
#print axioms CnLaw.Semantics.PenaltyHearing.notice_boundary

-- Administrative Penalty Law, Articles 44, 45 and 62.
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.sources_exist
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.notice_complete_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.bar_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.missing_amount_blocks
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.refusal_blocks
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.silence_and_waiver
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.handled_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.separate_duties
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.omitted_item_fails
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.increase_boundary
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.full_review_no_exception
#print axioms CnLaw.Semantics.AdministrativePenaltyDefence.fine_example

-- Administrative Penalty Law, Articles 30–31
#print axioms CnLaw.Semantics.AdministrativePenaltyCapacity.noPenalty_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyCapacity.mustLessen_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyCapacity.mayLessen_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyCapacity.mustPenalize_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyCapacity.noRule_iff
#print axioms CnLaw.Semantics.AdministrativePenaltyCapacity.age_capacity_boundaries

-- 《工伤保险条例》第十五条第一款第（一）项48小时视同工伤悬崖与第十四条第（六）项上下班途中三要素（含第十六条第（一）项故意犯罪排除及法释〔2014〕9号第一条、第六条）
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.forty_eight_hour_boundary_anchors
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.deemed_within_window_iff
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.sudden_illness_undetermined_death_not_deemed
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.commute_accident_all_branches_concrete
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.commute_pattern_all_four_admissible
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.recognized_commute_iff_three_elements
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.conclusion_paths_and_exclusion_anchors
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.intentional_crime_excludes_both_tracks
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.track_predicates_disjoint
#print axioms CnLaw.Semantics.WorkInjuryFortyEightHours.conclude_mutually_exclusive

-- 买卖合同司法解释第6、7条，普通与特殊动产的多重买卖。
#print axioms CnLaw.Semantics.MultipleSales.neither_iff
#print axioms CnLaw.Semantics.MultipleSales.strict_priority
#print axioms CnLaw.Semantics.MultipleSales.missing_order
#print axioms CnLaw.Semantics.MultipleSales.outside_iff
#print axioms CnLaw.Semantics.MultipleSales.delivery_iff
#print axioms CnLaw.Semantics.MultipleSales.receipt_controls
#print axioms CnLaw.Semantics.MultipleSales.delivery_order_unresolved
#print axioms CnLaw.Semantics.MultipleSales.competing_priorities
#print axioms CnLaw.Semantics.MultipleSales.second_order_unresolved
#print axioms CnLaw.Semantics.MultipleSales.contract_fallback
#print axioms CnLaw.Semantics.MultipleSales.no_contract_priority
#print axioms CnLaw.Semantics.MultipleSales.tie_stops
#print axioms CnLaw.Semantics.MultipleSales.irrelevant_facts
#print axioms CnLaw.Semantics.MultipleSales.different_buyers

-- 《民法典》合同编买卖章分期付款买卖五分之一解除悬崖、催告规则与双选择权（第 634 条）
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_one_fifth_cliff_boundary_concrete
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_grace_period_boundary_concrete
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_below_one_fifth_no_remedy
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_grace_period_none_blocks_remedy
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_prerequisites_exhaustive
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_established_election_stands
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_elect_seller_remedy_iff
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_cliff_monotone
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_remedy_available_on_grace_end_day
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_full_payment_claim_concrete
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_full_payment_claim_conserved
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_acceleration_and_termination_consequences_concrete
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_termination_without_use_fee_claim
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_use_fee_claim_passthrough
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_acceleration_keeps_contract_alive
#print axioms CnLaw.Semantics.InstallmentSaleTermination.art634_dual_remedy_mutually_exclusive

-- 分期买卖解除后的超扣价金返还（民法典第634条、买卖合同解释第27、28条）
#print axioms CnLaw.Semantics.InstallmentRefund.invalid_iff
#print axioms CnLaw.Semantics.InstallmentRefund.outside_iff
#print axioms CnLaw.Semantics.InstallmentRefund.pending_iff
#print axioms CnLaw.Semantics.InstallmentRefund.no_excess_iff
#print axioms CnLaw.Semantics.InstallmentRefund.refund_iff
#print axioms CnLaw.Semantics.InstallmentRefund.refund_accounting
#print axioms CnLaw.Semantics.InstallmentRefund.installments_boundary
#print axioms CnLaw.Semantics.InstallmentRefund.one_fen_boundary
#print axioms CnLaw.Semantics.InstallmentRefund.zero_charges
#print axioms CnLaw.Semantics.InstallmentRefund.refund_minimum
#print axioms CnLaw.Semantics.InstallmentRefund.refund_increases
#print axioms CnLaw.Semantics.InstallmentRefund.refund_example

-- 《民法典》合同编提存成立、通知义务、风险负担与领取权五年悬崖（第 570–574 条）
#print axioms CnLaw.Semantics.PerformanceDeposit.art570_five_scenarios_all_branches_concrete
#print axioms CnLaw.Semantics.PerformanceDeposit.art570_may_deposit_iff_ground_and_difficulty
#print axioms CnLaw.Semantics.PerformanceDeposit.art570_proceeds_deposit_branches_concrete
#print axioms CnLaw.Semantics.PerformanceDeposit.art570_proceeds_follows_auction_ground_iff
#print axioms CnLaw.Semantics.PerformanceDeposit.art571_establishment_switch_concrete
#print axioms CnLaw.Semantics.PerformanceDeposit.art571_deemed_delivery_iff_after_establishment
#print axioms CnLaw.Semantics.PerformanceDeposit.art572_notice_duty_all_branches_concrete
#print axioms CnLaw.Semantics.PerformanceDeposit.art572_notice_duty_iff
#print axioms CnLaw.Semantics.PerformanceDeposit.art573_risk_switch_concrete
#print axioms CnLaw.Semantics.PerformanceDeposit.art573_risk_bearer_flips_exactly_at_establishment
#print axioms CnLaw.Semantics.PerformanceDeposit.art573_risk_bearer_switch_at_delivery_day
#print axioms CnLaw.Semantics.PerformanceDeposit.art573_fruits_fees_risk_burden_switch_iff
#print axioms CnLaw.Semantics.PerformanceDeposit.art574_refusal_rule_iff
#print axioms CnLaw.Semantics.PerformanceDeposit.art574_refusal_cliff_concrete
#print axioms CnLaw.Semantics.PerformanceDeposit.art574_five_year_cliff_concrete
#print axioms CnLaw.Semantics.PerformanceDeposit.art574_claim_window_iff
#print axioms CnLaw.Semantics.PerformanceDeposit.art574_state_ownership_iff
#print axioms CnLaw.Semantics.PerformanceDeposit.art574_withdraw_window_refusal_concrete
#print axioms CnLaw.Semantics.PerformanceDeposit.art574_debtor_retrieval_iff
#print axioms CnLaw.Semantics.PerformanceDeposit.art574_debtor_retrieval_concrete

-- 《民法典》合同编通则法定抵销与约定抵销（第 568、569 条）
#print axioms CnLaw.Semantics.StatutoryOffset.art568_availability_cliffs_concrete
#print axioms CnLaw.Semantics.StatutoryOffset.art568_availability_iff
#print axioms CnLaw.Semantics.StatutoryOffset.art568_any_undue_debt_bars
#print axioms CnLaw.Semantics.StatutoryOffset.art568_proviso_bars
#print axioms CnLaw.Semantics.StatutoryOffset.art568_equal_extinction_concrete
#print axioms CnLaw.Semantics.StatutoryOffset.art568_notice_before_arrival_no_effect
#print axioms CnLaw.Semantics.StatutoryOffset.art568_conditional_notice_invalid
#print axioms CnLaw.Semantics.StatutoryOffset.art568_notice_effect_at_arrival
#print axioms CnLaw.Semantics.StatutoryOffset.art568_extinction_conserved
#print axioms CnLaw.Semantics.StatutoryOffset.art568_surplus_unaffected
#print axioms CnLaw.Semantics.StatutoryOffset.art569_consensual_offset_iff
#print axioms CnLaw.Semantics.StatutoryOffset.art569_no_consensus_no_offset
#print axioms CnLaw.Semantics.StatutoryOffset.art569_different_kind_consensus_enables

-- 《民法典》第 192、193、568 条与合同编通则解释第 57、58 条，抵销方向与抗辩
#print axioms CnLaw.Semantics.SetoffDefences.protected_iff
#print axioms CnLaw.Semantics.SetoffDefences.limitation_iff
#print axioms CnLaw.Semantics.SetoffDefences.passes_iff
#print axioms CnLaw.Semantics.SetoffDefences.other_party
#print axioms CnLaw.Semantics.SetoffDefences.no_plea
#print axioms CnLaw.Semantics.SetoffDefences.post_expiry_agreement
#print axioms CnLaw.Semantics.SetoffDefences.reverse_notice
#print axioms CnLaw.Semantics.SetoffDefences.protected_debt_blocks
#print axioms CnLaw.Semantics.SetoffDefences.preserves_base
#print axioms CnLaw.Semantics.SetoffDefences.direction_examples

-- National 300-Statute Semantic Sweep Verified Discoveries (10 dual-model CONFIRMED_HIGH discoveries, 27 theorems)
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.stateComp_art19_all_four_refs_shifted
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.stateComp_art19_ref15_hits_plea_leniency
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.stateComp_art19_patched_all_four_valid
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.election_art31_indirect_one_seat_no_solution
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.election_art31_indirect_two_seats_unique_three
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.election_art31_direct_always_solvable
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.election_art31_indirect_patched_always_solvable
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.farmlandTax_art8_omits_para3_and_para4
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.farmlandTax_art8_patched_covers_all_four_tiers
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.insurance_art159_ceiling_inversion_witness
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.insurance_art159_inversion_band
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.insurance_art159_patchA_monotone
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.insurance_art159_patchB_monotone
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.criminal_art333_minor_injury_ceiling_below_no_injury_floor
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.criminal_art333_patched_floor_monotone
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.mineral_art64_ceiling_inversion_witness
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.mineral_art64_inversion_band
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.mineral_art64_patched_monotone
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.fundLaw_art58_exact_minimum_excluded_by_strict_gt
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.fundLaw_art58_patched_includes_minimum
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.securities_art103_art124_company_ref_shifted
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.securities_art103_art124_patched_valid
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.consumer_art56_one_yuan_inversion_witness
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.consumer_art56_inversion_band
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.consumer_art56_patched_monotone
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.specialEquip_art90_art91_omit_extraordinary
#print axioms CnLaw.Semantics.NationalSweepDiscoveries.specialEquip_patched_all_four_levels_strictly_increasing

-- 《民法典》合同编债权转让通知效力切换、从权利随附、抗辩延续与债务人抵销权（第 546–549 条）
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art546_payment_switch_concrete
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art546_no_notice_payment_to_assignor_effective
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art546_before_arrival_payment_to_assignor_effective
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art546_on_or_after_arrival_must_pay_assignee
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art546_notice_irrevocable_iff
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art546_notice_irrevocable_concrete
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art547_accessory_acquired_iff
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art547_registration_possession_non_blocking
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art547_accessory_concrete
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art548_defense_continuation_iff
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art548_defense_concrete
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art549_earlier_or_same_due_allows_setoff
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art549_same_contract_allows_later_due_setoff
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art549_later_due_without_same_contract_bars_setoff
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art549_setoff_gate_iff
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art549_setoff_concrete_threestate
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art549_setoff_amount_conserved
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art549_no_setoff_without_eligibility
#print axioms CnLaw.Semantics.DebtAssignmentNotice.art549_setoff_amount_concrete

-- 《民法典》时间效力司法解释深度形式化（法释〔2020〕15号第 1–5、8、14–15、20、23、25、27–28 条）
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art28_before_commencement_false
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art28_applies_on_or_after_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art5_final_judgment_retrial_always_old
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art1_para1_after_always_code
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art1_para2_special_override_code
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art1_para3_spanning_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art2_beneficial_retroactivity_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art3_gap_filling_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art4_principle_only_reasoning
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art8_rescues_pre2021_contract_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art14_subrogation_retroactive_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art15_printed_will_retroactive_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art20_applies_civil_code_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art20_boundary_anchors
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art23_invalid_chronology_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art23_cross_era_new_will_uses_civil_code
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art23_pre2021_death_uses_old_law
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art23_both_pre2021_death_post2021_gap_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art25_one_year_from_commencement_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art25_post_commencement_uses_art564_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art27_ambiguous_supported_iff
#print axioms CnLaw.Semantics.CivilCodeTimeEffect.art27_omitted_supported_iff

-- 最高法涉彩礼纠纷司法解释深度形式化（法释〔2024〕1号第 1–7 条联动婚姻家庭编解释（一）第 5 条）
#print axioms CnLaw.Semantics.BridePriceRules.art3_exclusions_not_bride_price
#print axioms CnLaw.Semantics.BridePriceRules.art4_divorce_bars_parent_co_parties
#print axioms CnLaw.Semantics.BridePriceRules.art4_engagement_allows_actual_parents_iff
#print axioms CnLaw.Semantics.BridePriceRules.art2_extortion_always_returns
#print axioms CnLaw.Semantics.BridePriceRules.art5_married_without_divorce_requires_divorce
#print axioms CnLaw.Semantics.BridePriceRules.family_interp1_art5_unmarried_no_cohab_supported
#print axioms CnLaw.Semantics.BridePriceRules.family_interp1_art5_divorced_grounds_supported
#print axioms CnLaw.Semantics.BridePriceRules.art5_married_cohabited_exception_iff
#print axioms CnLaw.Semantics.BridePriceRules.art5_single_prong_insufficient
#print axioms CnLaw.Semantics.BridePriceRules.art6_unmarried_cohabited_discretionary
#print axioms CnLaw.Semantics.BridePriceRules.art7_before_effective_false
#print axioms CnLaw.Semantics.BridePriceRules.art7_on_or_after_effective_iff

-- 《民法典》总则编第三人欺诈可撤销要件、相对人善意悬崖与撤销请求现实可提性（第 149 条）
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_revocation_cliffs_concrete
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_revocable_iff
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_good_faith_bars
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_counterparty_bad_faith_iff
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_knew_suffices
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_ought_to_know_suffices
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_third_party_fraud_required
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_against_true_intent_required
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_good_faith_iff_not_bad_faith
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_faith_exhaustive
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_given_elements_revocable_iff_bad_faith
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_request_day_none_unavailable
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_request_available_iff
#print axioms CnLaw.Semantics.ThirdPartyFraudVoidable.art149_request_cliffs_concrete

-- 《民法典》总则编意思表示生效时点：对话、非对话与数据电文（第 137 条）
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_conversational_knowledge_cliff_concrete
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_conversational_effective_iff
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_nonconversational_arrival_cliff_concrete
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_nonconversational_effective_iff
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_designated_entry_cliff_concrete
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_designated_effective_iff
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_undesignated_knowledge_cliff_concrete
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_undesignated_effective_iff
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_agreement_override_cliff_concrete
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_agreement_only_binds_data_message
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_rule_isolation_concrete
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_missing_fact_never_effective
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_no_dual_effective_point
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_effective_day_among_fact_days
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_undesignated_effective_day_is_knowledge_not_entry
#print axioms CnLaw.Semantics.ContractFormationTiming.art137_effective_on_iff

-- 《民法典》要约撤回时序与撤回优先顺序（第 141、475 条）
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_withdrawal_cliff_concrete
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_option_branches_concrete
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_class_decide_concrete
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_succeeds_iff_not_after
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_survives_iff_strictly_after
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_priority_partition
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_mutual_exclusion
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_before_arrival_succeeds
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_simultaneous_arrival_succeeds
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_after_arrival_bars_withdrawal
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_translation_invariant
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_option_known_some_iff
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_option_unknown_none
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_class_before_iff
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_class_simultaneous_iff
#print axioms CnLaw.Semantics.OfferWithdrawalPriority.art141_class_after_iff

-- 《民法典》第146条通谋虚伪表示（表面行为无效）与隐藏行为效力双分支（第143、153、502条）
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_surface_void_iff_false_declaration
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_surface_void_concrete
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_hidden_act_valid_iff
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_capacity_required
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_true_intent_required
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_hidden_branches_concrete
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_mandatory_proviso_iff
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_mandatory_proviso_concrete
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_public_order_void
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_approval_none_not_effective
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_approval_some_effective
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_approval_cliff_concrete
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_hidden_price_divergence_iff
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_hidden_price_none_branch
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_hidden_price_divergence_concrete
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_branch_iff
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_branch_concrete
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_single_evaluation_invariant
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_effective_act_iff
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_hidden_independent_of_surface
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_evasion_mandatory_branch
#print axioms CnLaw.Semantics.ShamContractHiddenAct.art146_evasion_approval_branch

-- 《民法典》第 150 条胁迫撤销权除斥期间起算点与一年除斥窗口（第 150 条、第 152 条第 1 款第（二）项）
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_duress_ground_cliffs_concrete
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_duress_ground_iff
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_third_party_ground_iff
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_one_year_cliff_concrete
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_deadline_determined_by_termination
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_correct_anchor_not_earlier
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_act_anchor_wrong_concrete
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_knowledge_anchor_wrong_concrete
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_status_trichotomy
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_status_mutex
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_alive_extinguished_conserved
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_status_consistency
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_window_length_conserved
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_unterminated_alive_iff
#print axioms CnLaw.Semantics.DuressRevocableWindow.art150_unterminated_not_extinguished

-- 《民法典》附条件民事法律行为不正当促成/阻止的双向拟制（第 159 条）
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_distortion_core_iff
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_distortion_iff
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_deemed_opposite_iff
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_distortion_flips_actual
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_no_distortion_preserves_actual
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_deemed_iff
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_improper_prevention_deems_achieved
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_improper_promotion_deems_unachieved
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_proper_conduct_no_fiction
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_not_for_own_benefit_no_fiction
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_neither_conduct_no_fiction
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_incoherent_prevention_no_fiction
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_incoherent_promotion_no_fiction
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_four_quadrants_concrete
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_deemed_day_some_iff_deemed
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_unachieved_day_none
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_actual_unfulfilled_iff_day_none
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_improper_prevention_day
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_promotion_deemed_day_none
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_efficacy_switch_concrete
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_efficacy_iff
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_benefit_none_not_zero
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_realized_benefit_some_iff
#print axioms CnLaw.Semantics.ConditionsFabricated.art159_benefit_preserved_when_effective

-- 《民法典》第 137、145 条与总则编解释第 5、29 条，追认前的善意撤销权
#print axioms CnLaw.Semantics.LimitedCapacityRatification.sources
#print axioms CnLaw.Semantics.LimitedCapacityRatification.no_ratification_needed
#print axioms CnLaw.Semantics.LimitedCapacityRatification.may_revoke_iff
#print axioms CnLaw.Semantics.LimitedCapacityRatification.needs_review_iff
#print axioms CnLaw.Semantics.LimitedCapacityRatification.no_demand_silence
#print axioms CnLaw.Semantics.LimitedCapacityRatification.effective_boundary
#print axioms CnLaw.Semantics.LimitedCapacityRatification.paper_arrival
#print axioms CnLaw.Semantics.LimitedCapacityRatification.conversation_knowledge
#print axioms CnLaw.Semantics.LimitedCapacityRatification.data_agreement
#print axioms CnLaw.Semantics.LimitedCapacityRatification.designated_entry
#print axioms CnLaw.Semantics.LimitedCapacityRatification.undesignated_knowledge
#print axioms CnLaw.Semantics.LimitedCapacityRatification.missing_time
#print axioms CnLaw.Semantics.LimitedCapacityRatification.examples

-- 《民法典》总则编无权代理的三十日催告期、追认前善意撤销与赔偿上限（第 171 条）
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.effectiveAgainstPrincipal_eq_timely
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_three_defects_all_unauthorized_concrete
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_three_defects_same_outcome
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_ratification_window_cliffs_concrete
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_within_window_iff
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_effective_iff_timely_ratification
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_silence_deemed_refusal_cliffs_concrete
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_explicit_refusal_never_effective
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_late_ratification_is_refusal
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_revocation_before_ratification_wins_concrete
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_ratification_before_revocation_wins_concrete
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_no_revocation_means_effective_concrete
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_ratification_revocation_mutually_exclusive
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_effect_trichotomy
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_bad_faith_no_revocation
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_damages_cap_concrete
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_recoverable_damages_capped
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_recoverable_none_when_expected_none
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_recoverable_none_when_claimed_none
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_fault_shares_conserved
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_bad_faith_bars_good_faith_relief
#print axioms CnLaw.Semantics.UnauthorizedAgencyTriple.art171_fault_liability_iff

-- 《民法典》总则编自己代理与双方代理的同意/追认除外与效力布尔悬崖（第 168 条）
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_self_consent_exception_iff
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_self_prohibited_without_approval
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_dual_both_required_iff
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_dual_one_sided_ineffective
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_consent_ratification_equivalent
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_consent_alone_sufficient
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_ratification_alone_sufficient
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_ratification_none_not_approval
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_ratification_some_is_approval
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_consideration_independent
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_consideration_independence_concrete
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_effect_trichotomy
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_effect_mutex
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_effect_iff_approval_count_conserved
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_self_dealing_quadrant_cliffs_concrete
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_dual_agency_quadrant_cliffs_concrete
#print axioms CnLaw.Semantics.SelfDealingAgency.art168_ratification_suffices_concrete

-- 《民法典》合同编减损义务的损失切割、扩大禁止与合理费用负担（第 591 条）
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_loss_split_concrete
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_mitigated_expansion_concrete
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_omission_without_causation_concrete
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_zero_expansion_concrete
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_disallowed_eq_expanded_iff
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_disallowed_pos_iff
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_loss_conserved
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_disallowed_monotone
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_compensable_le_total
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_compensable_eq_total_iff_no_disallowance
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_mitigated_full_compensation
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_no_causation_no_disallowance
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_cost_none_zero
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_cost_some_passthrough
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_total_burden_conserved
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_mitigation_taken_increases_compensable
#print axioms CnLaw.Semantics.DamageMitigationSplit.art591_cut_equals_expanded_when_omission

-- Civil Code arts. 766–767: factoring collections.
#print axioms CnLaw.Semantics.FactoringSurplus.source_exists
#print axioms CnLaw.Semantics.FactoringSurplus.rejected_iff
#print axioms CnLaw.Semantics.FactoringSurplus.accepted_iff
#print axioms CnLaw.Semantics.FactoringSurplus.recourse_split
#print axioms CnLaw.Semantics.FactoringSurplus.nonrecourse_split
#print axioms CnLaw.Semantics.FactoringSurplus.conservation
#print axioms CnLaw.Semantics.FactoringSurplus.refund_positive_iff
#print axioms CnLaw.Semantics.FactoringSurplus.refunds_differ_iff
#print axioms CnLaw.Semantics.FactoringSurplus.at_or_below
#print axioms CnLaw.Semantics.FactoringSurplus.zero_collection
#print axioms CnLaw.Semantics.FactoringSurplus.one_fen_over
#print axioms CnLaw.Semantics.NssfHandover.outside_iff
#print axioms CnLaw.Semantics.NssfHandover.common_iff
#print axioms CnLaw.Semantics.NssfHandover.manager_iff
#print axioms CnLaw.Semantics.NssfHandover.custodian_iff
#print axioms CnLaw.Semantics.NssfHandover.consent_changes_iff
#print axioms CnLaw.Semantics.NssfHandover.no_consent
#print axioms CnLaw.Semantics.NssfHandover.before_designation
#print axioms CnLaw.Semantics.NssfHandover.retirement_iff
#print axioms CnLaw.Semantics.NssfHandover.filing_pending_iff
#print axioms CnLaw.Semantics.NssfHandover.transition
#print axioms CnLaw.Semantics.NssfHandover.consent_transition
#print axioms CnLaw.Semantics.NssfHandover.independent_change

-- Enterprise Bankruptcy Law and SPC Interpretation II, Article 39.
#print axioms CnLaw.Semantics.Bankruptcy.Transit.sources
#print axioms CnLaw.Semantics.Bankruptcy.Transit.outside_iff
#print axioms CnLaw.Semantics.Bankruptcy.Transit.deliver_iff
#print axioms CnLaw.Semantics.Bankruptcy.Transit.transit_iff
#print axioms CnLaw.Semantics.Bankruptcy.Transit.no_application_iff
#print axioms CnLaw.Semantics.Bankruptcy.Transit.allow_iff
#print axioms CnLaw.Semantics.Bankruptcy.Transit.refuse_iff
#print axioms CnLaw.Semantics.Bankruptcy.Transit.one_fen_switch
#print axioms CnLaw.Semantics.Bankruptcy.Transit.carrier_example

-- Civil Code Art. 1051 and Marriage and Family Interpretations I and II.
#print axioms CnLaw.Semantics.MarriageInvalidity.code_paths
#print axioms CnLaw.Semantics.MarriageInvalidity.none_iff
#print axioms CnLaw.Semantics.MarriageInvalidity.defense_iff
#print axioms CnLaw.Semantics.MarriageInvalidity.continuing_iff
#print axioms CnLaw.Semantics.MarriageInvalidity.claim_iff
#print axioms CnLaw.Semantics.MarriageInvalidity.age_remains_iff
#print axioms CnLaw.Semantics.MarriageInvalidity.either_cause
#print axioms CnLaw.Semantics.MarriageInvalidity.examples

-- Company Law Art. 50 and Civil Code Art. 520(1).
#print axioms CnLaw.Semantics.CompanyFormation.sources
#print axioms CnLaw.Semantics.CompanyFormation.charter_positive
#print axioms CnLaw.Semantics.CompanyFormation.property_positive
#print axioms CnLaw.Semantics.CompanyFormation.pending_iff
#print axioms CnLaw.Semantics.CompanyFormation.excluded
#print axioms CnLaw.Semantics.CompanyFormation.joint_iff
#print axioms CnLaw.Semantics.CompanyFormation.no_partner
#print axioms CnLaw.Semantics.CompanyFormation.later_invariant
#print axioms CnLaw.Semantics.CompanyFormation.credit_exact
#print axioms CnLaw.Semantics.CompanyFormation.shared_balance
#print axioms CnLaw.Semantics.CompanyFormation.formation_example

-- 行政许可法第 32、82 条。受理、补正与工作日期限。
#print axioms CnLaw.Semantics.LicenseIntake.initial_routes
#print axioms CnLaw.Semantics.LicenseIntake.on_site_and_next
#print axioms CnLaw.Semantics.LicenseIntake.ready_acceptance
#print axioms CnLaw.Semantics.LicenseIntake.invalid_iff
#print axioms CnLaw.Semantics.LicenseIntake.submission_order
#print axioms CnLaw.Semantics.LicenseIntake.acceptance_origin
#print axioms CnLaw.Semantics.LicenseIntake.silence_iff
#print axioms CnLaw.Semantics.LicenseIntake.notice_due_iff
#print axioms CnLaw.Semantics.LicenseIntake.uncertain
#print axioms CnLaw.Semantics.LicenseIntake.incomplete_effect_unresolved
#print axioms CnLaw.Semantics.LicenseIntake.awaiting_iff
#print axioms CnLaw.Semantics.LicenseIntake.supplied_iff
#print axioms CnLaw.Semantics.LicenseIntake.late_notice_preserves_origin
#print axioms CnLaw.Semantics.LicenseIntake.fifth_and_sixth

-- 行政强制法第39、40条
#print axioms CnLaw.Semantics.EnforcementSuspension.stay_iff
#print axioms CnLaw.Semantics.EnforcementSuspension.party_conditions
#print axioms CnLaw.Semantics.EnforcementSuspension.terminate_iff
#print axioms CnLaw.Semantics.EnforcementSuspension.start_iff
#print axioms CnLaw.Semantics.EnforcementSuspension.cease_iff
#print axioms CnLaw.Semantics.EnforcementSuspension.time_alone_insufficient
#print axioms CnLaw.Semantics.EnforcementSuspension.resume_iff
#print axioms CnLaw.Semantics.EnforcementSuspension.remain_iff
#print axioms CnLaw.Semantics.EnforcementSuspension.three_year_boundary
#print axioms CnLaw.Semantics.EnforcementSuspension.restart_clock
#print axioms CnLaw.Semantics.EnforcementSuspension.termination_final
#print axioms CnLaw.Semantics.PatentLawfulSource.exempt_iff
#print axioms CnLaw.Semantics.PatentLawfulSource.outside_iff
#print axioms CnLaw.Semantics.PatentLawfulSource.unrequested
#print axioms CnLaw.Semantics.PatentLawfulSource.exception_iff
#print axioms CnLaw.Semantics.PatentLawfulSource.support_iff
#print axioms CnLaw.Semantics.PatentLawfulSource.payment_changes_iff
#print axioms CnLaw.Semantics.PatentLawfulSource.use_vs_resale

-- Insurance Law art. 65 and SPC Interpretation IV art. 15
#print axioms CnLaw.Semantics.LiabilityInsurance.unpaid_bar
#print axioms CnLaw.Semantics.LiabilityInsurance.mayFindDelay_iff
#print axioms CnLaw.Semantics.LiabilityInsurance.outside_iff
#print axioms CnLaw.Semantics.LiabilityInsurance.duty_iff
#print axioms CnLaw.Semantics.LiabilityInsurance.claim_iff
#print axioms CnLaw.Semantics.LiabilityInsurance.unresolved_iff
#print axioms CnLaw.Semantics.LiabilityInsurance.discretion
#print axioms CnLaw.Semantics.LiabilityInsurance.claim_bounds
#print axioms CnLaw.Semantics.LiabilityInsurance.one_fen_short
#print axioms CnLaw.Semantics.LiabilityInsurance.full_claim_iff
#print axioms CnLaw.Semantics.LiabilityInsurance.request_redirects

-- Enterprise Bankruptcy Law, Arts. 62–63
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.quarter_invalid
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.quarter_iff
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.below_quarter_iff
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.split_claim
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.independent_ground
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.creditors_only
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.first_iff
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.unresolved_iff
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.meets_iff
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.missing_notice
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.short_notice
#print axioms CnLaw.Semantics.Bankruptcy.Meeting.first_feasible

#print axioms CnLaw.Semantics.SocialInsuranceAssessment.source_valid
#print axioms CnLaw.Semantics.SocialInsuranceAssessment.review_iff
#print axioms CnLaw.Semantics.SocialInsuranceAssessment.outside_iff
#print axioms CnLaw.Semantics.SocialInsuranceAssessment.provisional_exact
#print axioms CnLaw.Semantics.SocialInsuranceAssessment.zero_and_one_fen
#print axioms CnLaw.Semantics.SocialInsuranceAssessment.settlement_exact
#print axioms CnLaw.Semantics.SocialInsuranceAssessment.settlement_balance
#print axioms CnLaw.Semantics.SocialInsuranceAssessment.settlement_boundaries
#print axioms CnLaw.Semantics.SocialInsuranceAssessment.overpaid_500_yuan

-- Social Insurance Law, Arts. 54–56 (2018).
#print axioms CnLaw.Semantics.MaternityBenefits.missing_common_facts
#print axioms CnLaw.Semantics.MaternityBenefits.unpaid
#print axioms CnLaw.Semantics.MaternityBenefits.neither_basis
#print axioms CnLaw.Semantics.MaternityBenefits.medical_scope
#print axioms CnLaw.Semantics.MaternityBenefits.employee_allowance_scope
#print axioms CnLaw.Semantics.MaternityBenefits.missing_expense
#print axioms CnLaw.Semantics.MaternityBenefits.outside_expense
#print axioms CnLaw.Semantics.MaternityBenefits.outside_event
#print axioms CnLaw.Semantics.MaternityBenefits.missing_employee_event
#print axioms CnLaw.Semantics.MaternityBenefits.same_medical_scope
#print axioms CnLaw.Semantics.MaternityBenefits.spouse_no_allowance
#print axioms CnLaw.Semantics.MaternityBenefits.spouse_joint_claim

-- 《工伤保险条例》第二十条
#print axioms CnLaw.Semantics.WorkInjuryDecisionPeriod.limit_cases
#print axioms CnLaw.Semantics.WorkInjuryDecisionPeriod.pending_review_iff
#print axioms CnLaw.Semantics.WorkInjuryDecisionPeriod.overdue_eq
#print axioms CnLaw.Semantics.WorkInjuryDecisionPeriod.last_day
#print axioms CnLaw.Semantics.WorkInjuryDecisionPeriod.next_day
#print axioms CnLaw.Semantics.WorkInjuryDecisionPeriod.fully_suspended
#print axioms CnLaw.Semantics.WorkInjuryDecisionPeriod.day_sixteen
-- Shenzhen wage payment, Art. 12
#print axioms CnLaw.Semantics.ShenzhenWageDelay.noDelay_iff
#print axioms CnLaw.Semantics.ShenzhenWageDelay.through_five
#print axioms CnLaw.Semantics.ShenzhenWageDelay.six_to_fifteen
#print axioms CnLaw.Semantics.ShenzhenWageDelay.past_cap
#print axioms CnLaw.Semantics.ShenzhenWageDelay.no_writing
-- 财税〔2018〕164号第五条第（二）项
#print axioms CnLaw.Semantics.EarlyRetirementTax.excluded_iff
#print axioms CnLaw.Semantics.EarlyRetirementTax.tax_eq_progressive
#print axioms CnLaw.Semantics.EarlyRetirementTax.assessed
#print axioms CnLaw.Semantics.EarlyRetirementTax.zero_iff
#print axioms CnLaw.Semantics.EarlyRetirementTax.thresholds
#print axioms CnLaw.Semantics.EarlyRetirementTax.annual_agreement
#print axioms CnLaw.Semantics.EarlyRetirementTax.acceptance

-- Pension insurance companies, Jin Gui [2023] No. 13, Arts. 40 and 47.
#print axioms CnLaw.Semantics.PensionConcentration.across_funds
#print axioms CnLaw.Semantics.PensionConcentration.same_entity_other_asset
#print axioms CnLaw.Semantics.PensionConcentration.same_asset_other_entity
#print axioms CnLaw.Semantics.PensionConcentration.unavailable_iff
#print axioms CnLaw.Semantics.PensionConcentration.exact_percentages
#print axioms CnLaw.Semantics.PensionConcentration.current_total_irrelevant
#print axioms CnLaw.Semantics.PensionConcentration.invalid_day_iff
#print axioms CnLaw.Semantics.PensionConcentration.timely_iff
#print axioms CnLaw.Semantics.PensionConcentration.late_iff
#print axioms CnLaw.Semantics.PensionConcentration.quarter_example

-- 《养老保险公司监督管理暂行办法》第十五条
#print axioms CnLaw.Semantics.PensionInsurerBoard.invalid_iff
#print axioms CnLaw.Semantics.PensionInsurerBoard.heightened_iff
#print axioms CnLaw.Semantics.PensionInsurerBoard.ordinary_iff
#print axioms CnLaw.Semantics.PensionInsurerBoard.half_boundary
#print axioms CnLaw.Semantics.PensionInsurerBoard.exception_preserves_rest
#print axioms CnLaw.Semantics.PensionInsurerBoard.no_controller
#print axioms CnLaw.Semantics.PensionInsurerBoard.threshold_iff
#print axioms CnLaw.Semantics.PensionInsurerBoard.feasible
#print axioms CnLaw.Semantics.PensionInsurerBoard.increase_iff
#print axioms CnLaw.Semantics.PensionInsurerBoard.nine_directors

-- Interim Regulations on the Human Resources Market, Arts. 2 and 26.
#print axioms CnLaw.Semantics.EntrustedRecruitment.complete_iff
#print axioms CnLaw.Semantics.EntrustedRecruitment.establishment_alternatives
#print axioms CnLaw.Semantics.EntrustedRecruitment.no_establishment_evidence
#print axioms CnLaw.Semantics.EntrustedRecruitment.missing_mandatory
#print axioms CnLaw.Semantics.EntrustedRecruitment.review_none_iff
#print axioms CnLaw.Semantics.EntrustedRecruitment.review_done_iff
#print axioms CnLaw.Semantics.EntrustedRecruitment.review_pending_iff
#print axioms CnLaw.Semantics.EntrustedRecruitment.outside_iff
#print axioms CnLaw.Semantics.EntrustedRecruitment.check_iff
#print axioms CnLaw.Semantics.EntrustedRecruitment.complete_without_review

-- 沪人社规〔2024〕23号第十五、二十条：异地配置与费用承担
#print axioms CnLaw.Semantics.ShanghaiAwayDevice.eligible_iff
#print axioms CnLaw.Semantics.ShanghaiAwayDevice.standard_iff
#print axioms CnLaw.Semantics.ShanghaiAwayDevice.noncontracted
#print axioms CnLaw.Semantics.ShanghaiAwayDevice.unknown_provider
#print axioms CnLaw.Semantics.ShanghaiAwayDevice.dentures_separate
#print axioms CnLaw.Semantics.ShanghaiAwayDevice.contracted_charges

-- 沪人社规〔2024〕23号第十一至十三条
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.agency_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.confirmation_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.no_replacement
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.concurrent_at_minimum
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.provider_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.worker_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.pending_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.outside_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.at_minimum
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.last_month_before_minimum
#print axioms CnLaw.Semantics.ShanghaiAssistiveDevice.initial_zero_and_one_fen

-- 《工会法》第十九条：基层工会人员劳动合同自动延长
#print axioms CnLaw.Semantics.UnionContractExtension.excluded
#print axioms CnLaw.Semantics.UnionContractExtension.fullTime_adds_service
#print axioms CnLaw.Semantics.UnionContractExtension.nonFullTime_short
#print axioms CnLaw.Semantics.UnionContractExtension.nonFullTime_equal_or_longer
#print axioms CnLaw.Semantics.UnionContractExtension.nonFullTime_extends_iff
#print axioms CnLaw.Semantics.UnionContractExtension.fullTime_extends_iff
#print axioms CnLaw.Semantics.UnionContractExtension.never_shortens
#print axioms CnLaw.Semantics.UnionContractExtension.same_duration_gap

-- Shanghai assistive devices before work capacity assessment, arts. 8–9.
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.confirmation_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.confirmation_boundary
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.delivery_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.both_service_boundaries
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.review_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.review_unavailable_iff
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.missing_receipt
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.review_boundary
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.late_service_preserves_review
#print axioms CnLaw.Semantics.ShanghaiAssistiveReview.acceptance_example

-- 劳动争议调解仲裁法第 30 条
#print axioms CnLaw.Semantics.LaborArbitrationReply.within_limit
#print axioms CnLaw.Semantics.LaborArbitrationReply.past_limit
#print axioms CnLaw.Semantics.LaborArbitrationReply.day_zero
#print axioms CnLaw.Semantics.LaborArbitrationReply.before_service
#print axioms CnLaw.Semantics.LaborArbitrationReply.service_boundary
#print axioms CnLaw.Semantics.LaborArbitrationReply.reply_boundary
#print axioms CnLaw.Semantics.LaborArbitrationReply.unanswered_effect
#print axioms CnLaw.Semantics.LaborArbitrationReply.filing_without_receipt
#print axioms CnLaw.Semantics.LaborArbitrationReply.receipt_starts_forwarding
#print axioms CnLaw.Semantics.LaborArbitrationReply.forwarding_active_iff
#print axioms CnLaw.Semantics.LaborArbitrationReply.forwarding_boundary
#print axioms CnLaw.Semantics.LaborArbitrationReply.day_eleven_unanswered

-- Labor Dispute Mediation and Arbitration Law, Article 42.
#print axioms CnLaw.Semantics.LaborArbitrationMediation.procedure
#print axioms CnLaw.Semantics.LaborArbitrationMediation.effective_iff
#print axioms CnLaw.Semantics.LaborArbitrationMediation.incomplete_review
#print axioms CnLaw.Semantics.LaborArbitrationMediation.pending_iff
#print axioms CnLaw.Semantics.LaborArbitrationMediation.second_signature
#print axioms CnLaw.Semantics.LaborArbitrationMediation.repudiation_before_issue
#print axioms CnLaw.Semantics.LaborArbitrationMediation.repudiation_before_service
#print axioms CnLaw.Semantics.LaborArbitrationMediation.repudiation_after_service_review

-- HMT residents, Order No. 41, Articles 8 and 12.
#print axioms CnLaw.Semantics.HmtPensionLocation.arrangement_priority
#print axioms CnLaw.Semantics.HmtPensionLocation.after_receipt
#print axioms CnLaw.Semantics.HmtPensionLocation.pending_or_missing
#print axioms CnLaw.Semantics.HmtPensionLocation.invalid_history
#print axioms CnLaw.Semantics.HmtPensionLocation.current_priority
#print axioms CnLaw.Semantics.HmtPensionLocation.latest_previous
#print axioms CnLaw.Semantics.HmtPensionLocation.all_short
#print axioms CnLaw.Semantics.HmtPensionLocation.unique_last_longest
#print axioms CnLaw.Semantics.HmtPensionLocation.ten_year_boundary
#print axioms CnLaw.Semantics.HmtPensionLocation.tied_eight_years

-- Order No. 41, Articles 7(2) and 12: prior insurance periods on return.
#print axioms CnLaw.Semantics.ReturnInsurance.arrangement_priority
#print axioms CnLaw.Semantics.ReturnInsurance.unknown_arrangement
#print axioms CnLaw.Semantics.ReturnInsurance.unknown_status
#print axioms CnLaw.Semantics.ReturnInsurance.outside_scope
#print axioms CnLaw.Semantics.ReturnInsurance.status_alone_insufficient
#print axioms CnLaw.Semantics.ReturnInsurance.retained_pending
#print axioms CnLaw.Semantics.ReturnInsurance.combine_iff
#print axioms CnLaw.Semantics.ReturnInsurance.exclude_iff
#print axioms CnLaw.Semantics.ReturnInsurance.no_total_iff
#print axioms CnLaw.Semantics.ReturnInsurance.retained_months
#print axioms CnLaw.Semantics.ReturnInsurance.terminated_months
#print axioms CnLaw.Semantics.ReturnInsurance.equal_totals_iff_zero_prior

-- 港澳台受雇人员参保（两部门令第41号）
#print axioms CnLaw.Semantics.HmtEmployeeInsurance.excluded
#print axioms CnLaw.Semantics.HmtEmployeeInsurance.scope_pending
#print axioms CnLaw.Semantics.HmtEmployeeInsurance.arrangement_priority
#print axioms CnLaw.Semantics.HmtEmployeeInsurance.mayOmit_iff
#print axioms CnLaw.Semantics.HmtEmployeeInsurance.three_required
#print axioms CnLaw.Semantics.HmtEmployeeInsurance.all_required
#print axioms CnLaw.Semantics.HmtEmployeeInsurance.terminated
#print axioms CnLaw.Semantics.HmtEmployeeInsurance.election_pending

-- Employment traineeship subsidy (财社〔2026〕1号), Arts. 5(1), 9 and 10.
#print axioms CnLaw.Semantics.EmploymentTraineeship.passes_iff
#print axioms CnLaw.Semantics.EmploymentTraineeship.youth_only
#print axioms CnLaw.Semantics.EmploymentTraineeship.graduate_independent
#print axioms CnLaw.Semantics.EmploymentTraineeship.barred
#print axioms CnLaw.Semantics.EmploymentTraineeship.invalid_iff
#print axioms CnLaw.Semantics.EmploymentTraineeship.may_raise_iff
#print axioms CnLaw.Semantics.EmploymentTraineeship.below_iff
#print axioms CnLaw.Semantics.EmploymentTraineeship.boundary

-- 欠薪名单信用修复与移出（第 11–14、16、17 条）
#print axioms CnLaw.Semantics.WageListCreditRepair.removal_iff
#print axioms CnLaw.Semantics.WageListCreditRepair.expiry_boundary
#print axioms CnLaw.Semantics.WageListCreditRepair.revocation_iff
#print axioms CnLaw.Semantics.WageListCreditRepair.revocation_steps
#print axioms CnLaw.Semantics.WageListCreditRepair.application_iff
#print axioms CnLaw.Semantics.WageListCreditRepair.first_anniversary
#print axioms CnLaw.Semantics.WageListCreditRepair.intake_cases
#print axioms CnLaw.Semantics.WageListCreditRepair.passes_iff
#print axioms CnLaw.Semantics.WageListCreditRepair.repeat_blocks
#print axioms CnLaw.Semantics.WageListCreditRepair.intake_boundary
#print axioms CnLaw.Semantics.WageListCreditRepair.decision_boundary
#print axioms CnLaw.Semantics.WageListCreditRepair.grant_effects
#print axioms CnLaw.Semantics.ForeignWorkerRecognition.support_iff
#print axioms CnLaw.Semantics.ForeignWorkerRecognition.outside_iff
#print axioms CnLaw.Semantics.ForeignWorkerRecognition.permanent_suffices
#print axioms CnLaw.Semantics.ForeignWorkerRecognition.formalities_suffice
#print axioms CnLaw.Semantics.ForeignWorkerRecognition.permit_route_iff
#print axioms CnLaw.Semantics.ForeignWorkerRecognition.permit_alone_insufficient
#print axioms CnLaw.Semantics.ForeignWorkerRecognition.commencement_boundary

-- 劳动争议解释（二）第16、21条
#print axioms CnLaw.Semantics.LaborContinuedPerformance.outside_iff
#print axioms CnLaw.Semantics.LaborContinuedPerformance.discretionary_iff
#print axioms CnLaw.Semantics.LaborContinuedPerformance.no_ground_iff
#print axioms CnLaw.Semantics.LaborContinuedPerformance.expiry_iff
#print axioms CnLaw.Semantics.LaborContinuedPerformance.dissolution_iff
#print axioms CnLaw.Semantics.LaborContinuedPerformance.other_employment_iff
#print axioms CnLaw.Semantics.LaborContinuedPerformance.exceptions_preserve_other_grounds
#print axioms CnLaw.Semantics.LaborContinuedPerformance.merger_alone_insufficient
#print axioms CnLaw.Semantics.LaborContinuedPerformance.both_choices_iff
#print axioms CnLaw.Semantics.LaborContinuedPerformance.pension_preserves_discretion

-- Personal Pension Implementation Measures, Articles 15–16.
#print axioms CnLaw.PersonalPensionInheritance.inheritable_iff
#print axioms CnLaw.PersonalPensionInheritance.outside_inheritance_iff
#print axioms CnLaw.PersonalPensionInheritance.heir_iff
#print axioms CnLaw.PersonalPensionInheritance.participant_iff
#print axioms CnLaw.PersonalPensionInheritance.no_destination_iff
#print axioms CnLaw.PersonalPensionInheritance.review_iff
#print axioms CnLaw.PersonalPensionInheritance.closure_iff
#print axioms CnLaw.PersonalPensionInheritance.pending_iff
#print axioms CnLaw.PersonalPensionInheritance.cash_only_pending
#print axioms CnLaw.PersonalPensionInheritance.last_fen

-- 个人养老金产品交易资金路径（第25、36、37条）
#print axioms CnLaw.Semantics.PersonalPensionRedemption.listed_iff
#print axioms CnLaw.Semantics.PersonalPensionRedemption.unlisted_open
#print axioms CnLaw.Semantics.PersonalPensionRedemption.special_iff
#print axioms CnLaw.Semantics.PersonalPensionRedemption.review_iff
#print axioms CnLaw.Semantics.PersonalPensionRedemption.positive_route
#print axioms CnLaw.Semantics.PersonalPensionRedemption.ordinary_return
#print axioms CnLaw.Semantics.PersonalPensionRedemption.ordinary_debit
#print axioms CnLaw.Semantics.PersonalPensionRedemption.conversion_iff
#print axioms CnLaw.Semantics.PersonalPensionRedemption.redemption_5200

-- Social insurance personal rights records, Articles 2, 15(3) and 22.
#print axioms CnLaw.Semantics.EmployerInsuranceQuery.blocked
#print axioms CnLaw.Semantics.EmployerInsuranceQuery.own_iff
#print axioms CnLaw.Semantics.EmployerInsuranceQuery.employee_iff
#print axioms CnLaw.Semantics.EmployerInsuranceQuery.spell_boundaries
#print axioms CnLaw.Semantics.EmployerInsuranceQuery.july_hire

-- Online recruitment platform records (Order 44, arts. 25–26 and 37).
#print axioms CnLaw.Semantics.OnlineRecruitment.refused_iff
#print axioms CnLaw.Semantics.OnlineRecruitment.before_publication
#print axioms CnLaw.Semantics.OnlineRecruitment.completion_controls
#print axioms CnLaw.Semantics.OnlineRecruitment.ended_short_iff
#print axioms CnLaw.Semantics.OnlineRecruitment.observation_pending_iff
#print axioms CnLaw.Semantics.OnlineRecruitment.unknown_and_absent
#print axioms CnLaw.Semantics.OnlineRecruitment.both_iff
#print axioms CnLaw.Semantics.OnlineRecruitment.either_short
#print axioms CnLaw.Semantics.OnlineRecruitment.exact_boundary
#print axioms CnLaw.Semantics.OnlineRecruitment.default_iff
#print axioms CnLaw.Semantics.OnlineRecruitment.override_iff
#print axioms CnLaw.Semantics.OnlineRecruitment.no_referral_iff
#print axioms CnLaw.Semantics.OnlineRecruitment.admission_requires_updates
#print axioms CnLaw.Semantics.OnlineRecruitment.january_loss
#print axioms CnLaw.Semantics.OnlineRecruitment.july_boundary

-- 医疗机构医疗保障定点管理暂行办法第 14、32、33 条
#print axioms CnLaw.Semantics.DesignatedMedicalSettlement.excluded_iff
#print axioms CnLaw.Semantics.DesignatedMedicalSettlement.checkOtherConditions_iff
#print axioms CnLaw.Semantics.DesignatedMedicalSettlement.settlementBarred_iff
#print axioms CnLaw.Semantics.DesignatedMedicalSettlement.agencyMustRefuse_iff
#print axioms CnLaw.Semantics.DesignatedMedicalSettlement.exception_with_bar_iff
#print axioms CnLaw.Semantics.DesignatedMedicalSettlement.exception_and_refusal_iff
#print axioms CnLaw.Semantics.DesignatedMedicalSettlement.outpatient800

-- 财税〔2015〕72号第17条
#print axioms CnLaw.Semantics.DisabilityFundRelief.unconfirmed_iff
#print axioms CnLaw.Semantics.DisabilityFundRelief.reduction_within_iff
#print axioms CnLaw.Semantics.DisabilityFundRelief.reduction_over_iff
#print axioms CnLaw.Semantics.DisabilityFundRelief.deferral_within_iff
#print axioms CnLaw.Semantics.DisabilityFundRelief.deferral_over_iff
#print axioms CnLaw.Semantics.DisabilityFundRelief.endpoints

-- 事业单位工作人员处分规定第2、5、8、43条
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.simultaneous_none_iff
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.same_kind
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.interval_bounds
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.repeated_downgrade
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.three_downgrades
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.dismissal_controls
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.mixed
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.subsequent_none_iff
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.subsequent_exact
#print axioms CnLaw.Semantics.PublicInstitutionDiscipline.thirty_plus_downgrade

-- 超龄劳动者基本权益保障暂行规定 第10–12、24条
#print axioms CnLaw.Semantics.OveragePay.accepted_iff
#print axioms CnLaw.Semantics.OveragePay.rejected_iff
#print axioms CnLaw.Semantics.OveragePay.specified_iff
#print axioms CnLaw.Semantics.OveragePay.monthly_iff
#print axioms CnLaw.Semantics.OveragePay.substitution_iff
#print axioms CnLaw.Semantics.OveragePay.substitute_never_credited
#print axioms CnLaw.Semantics.OveragePay.minimum_unassessed_iff
#print axioms CnLaw.Semantics.OveragePay.agreed_unassessed_iff
#print axioms CnLaw.Semantics.OveragePay.minimum_met_iff
#print axioms CnLaw.Semantics.OveragePay.agreement_met_iff
#print axioms CnLaw.Semantics.OveragePay.top_up_iff
#print axioms CnLaw.Semantics.OveragePay.both_short
#print axioms CnLaw.Semantics.OveragePay.effective_month
#print axioms CnLaw.Semantics.OveragePay.crossing_effective_month
#print axioms CnLaw.Semantics.OveragePay.august_vouchers
#print axioms CnLaw.Semantics.OveragePay.quarterly_settlement

-- 事业单位工作人员处分规定第2、42、45条
#print axioms CnLaw.Semantics.InstitutionDisciplineTransition.managerial_route_iff
#print axioms CnLaw.Semantics.InstitutionDisciplineTransition.publication_inclusive
#print axioms CnLaw.Semantics.InstitutionDisciplineTransition.closed_then_iff
#print axioms CnLaw.Semantics.InstitutionDisciplineTransition.closed_no_request_iff
#print axioms CnLaw.Semantics.InstitutionDisciplineTransition.pending_new_iff
#print axioms CnLaw.Semantics.InstitutionDisciplineTransition.pending_old_iff
#print axioms CnLaw.Semantics.InstitutionDisciplineTransition.lighter_pending_vs_closed_review

#print axioms CnLaw.Semantics.DisabilityEmployment.inScope
#print axioms CnLaw.Semantics.DisabilityEmployment.outsideIff
#print axioms CnLaw.Semantics.DisabilityEmployment.regionInvariant
#print axioms CnLaw.Semantics.DisabilityEmployment.zeroIff
#print axioms CnLaw.Semantics.DisabilityEmployment.doubleIff
#print axioms CnLaw.Semantics.DisabilityEmployment.singleIff
#print axioms CnLaw.Semantics.DisabilityEmployment.shortTerm
#print axioms CnLaw.Semantics.DisabilityEmployment.oneFenShort
#print axioms CnLaw.Semantics.DisabilityEmployment.crossRegionBoundary

-- 五部门令第56号，第19至21、24条
#print axioms CnLaw.Semantics.OverageDisputes.labor_iff
#print axioms CnLaw.Semantics.OverageDisputes.suit_iff
#print axioms CnLaw.Semantics.OverageDisputes.unresolved_iff
#print axioms CnLaw.Semantics.OverageDisputes.complaint_iff
#print axioms CnLaw.Semantics.OverageDisputes.regulator_iff
#print axioms CnLaw.Semantics.OverageDisputes.withheld_iff
#print axioms CnLaw.Semantics.OverageDisputes.per_claim
#print axioms CnLaw.Semantics.OverageDisputes.arrears_concurrent

-- Housing Provident Fund Regulations, Articles 16–18 (employee contributions).
#print axioms CnLaw.HousingFund.regular_base
#print axioms CnLaw.HousingFund.first_job
#print axioms CnLaw.HousingFund.transfer_payday
#print axioms CnLaw.HousingFund.transfer_earlier_iff
#print axioms CnLaw.HousingFund.same_month_and_base_iff
#print axioms CnLaw.HousingFund.amount_none_iff
#print axioms CnLaw.HousingFund.amount_some_iff
#print axioms CnLaw.HousingFund.endpoints
#print axioms CnLaw.HousingFund.zero_base
#print axioms CnLaw.HousingFund.one_fen
#print axioms CnLaw.HousingFund.march_example

-- 广东省工伤保险条例（2019 年修正）第 29 条、第 64 条第 2 款
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.invalid_grade_iff
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.applies_iff
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.outside_iff
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.address_only
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.schedule_choice
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.pending_iff
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.provincial_rate
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.higher_city_rate
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.city_one_fen_above
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.no_amount_iff
#print axioms CnLaw.Semantics.GuangdongInjuryReturn.grade_four_return

-- Guangdong maternity allowance, Articles 6, 9, 21 and 33.
#print axioms CnLaw.Semantics.GuangdongMaternity.active_iff
#print axioms CnLaw.Semantics.GuangdongMaternity.start_excluded
#print axioms CnLaw.Semantics.GuangdongMaternity.stop_included
#print axioms CnLaw.Semantics.GuangdongMaternity.after_stop
#print axioms CnLaw.Semantics.GuangdongMaternity.allowance_some_iff
#print axioms CnLaw.Semantics.GuangdongMaternity.allowance_none_iff
#print axioms CnLaw.Semantics.GuangdongMaternity.average_none_iff
#print axioms CnLaw.Semantics.GuangdongMaternity.recipient_missing
#print axioms CnLaw.Semantics.GuangdongMaternity.recipient_independent
#print axioms CnLaw.Semantics.GuangdongMaternity.recipient_amount
#print axioms CnLaw.Semantics.GuangdongMaternity.thirty_days
#print axioms CnLaw.Semantics.GuangdongMaternity.employee_base
#print axioms CnLaw.Semantics.GuangdongMaternity.new_employer_base
#print axioms CnLaw.Semantics.GuangdongMaternity.medical_only
#print axioms CnLaw.Semantics.GuangdongMaternity.examples_2026

-- Guangdong work injury insurance, Articles 35 and 64 (2019).
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.allThree_iff
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.firstTwo_iff
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.pending_iff
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.outside_iff
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.assessment_iff
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.funeral_pending_iff
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.lumpSum_pending_iff
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.funeral_exact
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.period_switch
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.fourth_fifth_boundary
#print axioms CnLaw.Semantics.GuangdongInjuryDeath.examples

-- Guangdong maternity medical expenses (Arts. 13–16, 33).
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.transfer_iff
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.direct_iff
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.timely_iff
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.from_next_day
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.anniversary
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.inEdition_iff
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.venue_iff
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.no_venue_iff
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.transfer_invariant
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.cannot_redirect
#print axioms CnLaw.Semantics.GuangdongMaternityVenue.settled_excluded

-- Administrative reconsideration of a single fine (Art. 63 and Regulation Art. 61).
#print axioms CnLaw.Semantics.ReconsiderationFine.ground_iff
#print axioms CnLaw.Semantics.ReconsiderationFine.outside_iff
#print axioms CnLaw.Semantics.ReconsiderationFine.dismiss_iff
#print axioms CnLaw.Semantics.ReconsiderationFine.vary_iff
#print axioms CnLaw.Semantics.ReconsiderationFine.exception_effect_iff
#print axioms CnLaw.Semantics.ReconsiderationFine.one_fen

-- Beijing social insurance fund reporting rewards, Article 12.
#print axioms CnLaw.Semantics.BeijingFundReward.invalid_iff
#print axioms CnLaw.Semantics.BeijingFundReward.no_loss_iff
#print axioms CnLaw.Semantics.BeijingFundReward.joint_uses_organization
#print axioms CnLaw.Semantics.BeijingFundReward.individual_rate
#print axioms CnLaw.Semantics.BeijingFundReward.organization_low
#print axioms CnLaw.Semantics.BeijingFundReward.organization_high
#print axioms CnLaw.Semantics.BeijingFundReward.overlap_iff
#print axioms CnLaw.Semantics.BeijingFundReward.floors
#print axioms CnLaw.Semantics.BeijingFundReward.available_iff
#print axioms CnLaw.Semantics.BeijingFundReward.overlap_distinct_iff
#print axioms CnLaw.Semantics.BeijingFundReward.cumulative
#print axioms CnLaw.Semantics.BeijingFundReward.crossing

-- Company Law, Articles 25–28.
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.unformed_iff
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.article25_independent
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.procedural_exception
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.no_procedural_breach
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.premature
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.notified_iff
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.notified_cutoff
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.omitted_iff
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.invalid_dates
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.missing_knowledge
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.annual_cutoff
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.cancellation_iff
#print axioms CnLaw.Semantics.CompanyLaw.ResolutionRemedies.protection_iff

-- Company Law, Articles 188–189
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.liability_iff
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.llc_request
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.stock_iff
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.exact_percent
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.one_share_short
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.routes
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.received_iff
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.emergency_without_request
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.ineligible_bar
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.refusal_alone
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.waiting_iff
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.wrong_recipient
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.parent_cannot_receive
#print axioms CnLaw.Semantics.CompanyLaw.DerivativeSuit.director_boundary

-- Company Law, Article 88.
#print axioms CnLaw.Semantics.CompanyLaw.EquityTransfer.rejected_iff
#print axioms CnLaw.Semantics.CompanyLaw.EquityTransfer.conservation
#print axioms CnLaw.Semantics.CompanyLaw.EquityTransfer.satisfied_iff
#print axioms CnLaw.Semantics.CompanyLaw.EquityTransfer.before_deadline
#print axioms CnLaw.Semantics.CompanyLaw.EquityTransfer.supplementary_iff
#print axioms CnLaw.Semantics.CompanyLaw.EquityTransfer.defect_orders
#print axioms CnLaw.Semantics.CompanyLaw.EquityTransfer.exclusive_orders
#print axioms CnLaw.Semantics.CompanyLaw.EquityTransfer.examples_2025

-- 行政诉讼法第70、74、75条
#print axioms CnLaw.AdministrativeJudgment.invalid_iff
#print axioms CnLaw.AdministrativeJudgment.failed_request
#print axioms CnLaw.AdministrativeJudgment.outside_iff
#print axioms CnLaw.AdministrativeJudgment.major_harm_iff
#print axioms CnLaw.AdministrativeJudgment.independent_ground
#print axioms CnLaw.AdministrativeJudgment.procedural_iff
#print axioms CnLaw.AdministrativeJudgment.annul_iff
#print axioms CnLaw.AdministrativeJudgment.substantial_damage

-- Civil Code, Arts. 658 and 663–665, revocation of gifts.
#print axioms CnLaw.Semantics.GiftRevocation.atWill_iff
#print axioms CnLaw.Semantics.GiftRevocation.oneYear_iff
#print axioms CnLaw.Semantics.GiftRevocation.sixMonths_iff
#print axioms CnLaw.Semantics.GiftRevocation.anchor_single_or_known_first
#print axioms CnLaw.Semantics.GiftRevocation.earlier_shouldKnow
#print axioms CnLaw.Semantics.GiftRevocation.missing_anchor
#print axioms CnLaw.Semantics.GiftRevocation.missing_extension
#print axioms CnLaw.Semantics.GiftRevocation.timely_iff
#print axioms CnLaw.Semantics.GiftRevocation.reversed_dates
#print axioms CnLaw.Semantics.GiftRevocation.last_day
#print axioms CnLaw.Semantics.GiftRevocation.expired
#print axioms CnLaw.Semantics.GiftRevocation.statutory_survives
#print axioms CnLaw.Semantics.GiftRevocation.excluded_atWill
#print axioms CnLaw.Semantics.GiftRevocation.return_iff
#print axioms CnLaw.Semantics.GiftRevocation.statutory_iff
#print axioms CnLaw.Semantics.GiftRevocation.calendar_examples
#print axioms CnLaw.Semantics.GiftRevocation.notarized_heir_example

-- Administrative Litigation Law, Article 56.
#print axioms CnLaw.Semantics.AdministrativeLitigationStay.mustStay_iff
#print axioms CnLaw.Semantics.AdministrativeLitigationStay.independent_suffices
#print axioms CnLaw.Semantics.AdministrativeLitigationStay.application_changes_result_iff
#print axioms CnLaw.Semantics.AdministrativeLitigationStay.noStay_iff
#print axioms CnLaw.Semantics.AdministrativeLitigationStay.review_iff
#print axioms CnLaw.Semantics.AdministrativeLitigationStay.no_repeat_review
#print axioms CnLaw.Semantics.JointDebtRecourse.rejected_iff
#print axioms CnLaw.Semantics.JointDebtRecourse.accepted_iff
#print axioms CnLaw.Semantics.JointDebtRecourse.positive_rates
#print axioms CnLaw.Semantics.JointDebtRecourse.initial_recourse
#print axioms CnLaw.Semantics.JointDebtRecourse.gap_distributed
#print axioms CnLaw.Semantics.JointDebtRecourse.conserved
#print axioms CnLaw.Semantics.JointDebtRecourse.proportional_increases
#print axioms CnLaw.Semantics.JointDebtRecourse.unable_burdens
#print axioms CnLaw.Semantics.JointDebtRecourse.able_burdens
#print axioms CnLaw.Semantics.JointDebtRecourse.equal_supported
#print axioms CnLaw.Semantics.JointDebtRecourse.equal_shares
#print axioms CnLaw.Semantics.JointDebtRecourse.million_example

-- Criminal Procedure Law, expedited trials in joint crimes.
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.eligible_iff
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.no_window_iff
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.member_blocks
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.joint_veto
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.excluded_person
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.term_outside
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.extension_iff
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.ten_days_iff
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.term_boundaries
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.mustRetry_iff
#print axioms CnLaw.Semantics.CriminalExpeditedTrial.denial_forces_retrial

-- Company Law (2023), Articles 84–85.
#print axioms CnLaw.Semantics.CompanyLaw.Equity.ordinary_waiver_iff
#print axioms CnLaw.Semantics.CompanyLaw.Equity.qualified_iff
#print axioms CnLaw.Semantics.CompanyLaw.Equity.incomplete_notice
#print axioms CnLaw.Semantics.CompanyLaw.Equity.silence_before_expiry
#print axioms CnLaw.Semantics.CompanyLaw.Equity.enforcement_waiver_iff
#print axioms CnLaw.Semantics.CompanyLaw.Equity.enforcement_open
#print axioms CnLaw.Semantics.CompanyLaw.Equity.enforcement_timely
#print axioms CnLaw.Semantics.CompanyLaw.Equity.charter_controls
#print axioms CnLaw.Semantics.CompanyLaw.Equity.blocked
#print axioms CnLaw.Semantics.CompanyLaw.Equity.nonbuyer_irrelevant
#print axioms CnLaw.Semantics.CompanyLaw.Equity.internal_default
#print axioms CnLaw.Semantics.CompanyLaw.Equity.single_buyer
#print axioms CnLaw.Semantics.CompanyLaw.Equity.no_buyer
#print axioms CnLaw.Semantics.CompanyLaw.Equity.negotiation_first
#print axioms CnLaw.Semantics.CompanyLaw.Equity.proportional
#print axioms CnLaw.Semantics.CompanyLaw.Equity.zero_weight
#print axioms CnLaw.Semantics.CompanyLaw.Equity.conserved
#print axioms CnLaw.Semantics.CompanyLaw.Equity.notice_complete_iff
#print axioms CnLaw.Semantics.CompanyLaw.Equity.court_notice_iff
#print axioms CnLaw.Semantics.CompanyLaw.Equity.court_qualified_iff

-- Administrative Reconsideration Law and implementing regulations, Art. 53.
#print axioms CnLaw.Semantics.IncidentalReview.eligible_iff
#print axioms CnLaw.Semantics.IncidentalReview.supplement_iff
#print axioms CnLaw.Semantics.IncidentalReview.rules_excluded
#print axioms CnLaw.Semantics.IncidentalReview.routing_iff
#print axioms CnLaw.Semantics.IncidentalReview.handling_iff
#print axioms CnLaw.Semantics.IncidentalReview.referral_iff
#print axioms CnLaw.Semantics.IncidentalReview.referral_cannot_replace_handling
#print axioms CnLaw.Semantics.IncidentalReview.notice_and_reply_iff
#print axioms CnLaw.Semantics.IncidentalReview.outcome_iff
#print axioms CnLaw.Semantics.IncidentalReview.county_example
#print axioms CnLaw.Semantics.IncidentalReview.deadline_examples

-- Civil Procedure Law, Article 104(1), (3).
#print axioms CnLaw.Semantics.PreActionPreservation.security_iff
#print axioms CnLaw.Semantics.PreActionPreservation.lag_invariant
#print axioms CnLaw.Semantics.PreActionPreservation.invalid_iff
#print axioms CnLaw.Semantics.PreActionPreservation.absent_iff
#print axioms CnLaw.Semantics.PreActionPreservation.timely_either
#print axioms CnLaw.Semantics.PreActionPreservation.lift_iff
#print axioms CnLaw.Semantics.PreActionPreservation.next_day_boundary

-- Civil Procedure Law, arts. 41–43, single-judge appeals.
#print axioms CnLaw.Semantics.CivilAppealPanel.permission_iff
#print axioms CnLaw.Semantics.CivilAppealPanel.denial_iff
#print axioms CnLaw.Semantics.CivilAppealPanel.pending_iff
#print axioms CnLaw.Semantics.CivilAppealPanel.any_bar_denies
#print axioms CnLaw.Semantics.CivilAppealPanel.source_switch
#print axioms CnLaw.Semantics.CivilAppealPanel.group_boundary
#print axioms CnLaw.Semantics.CivilAppealPanel.objection_duties
#print axioms CnLaw.Semantics.CivilAppealPanel.transfer_iff
#print axioms CnLaw.Semantics.CivilAppealPanel.discovery_requires_transfer

-- Company Law, Articles 57 and 110.
#print axioms CnLaw.Semantics.ShareholderInspection.sources_live
#print axioms CnLaw.Semantics.ShareholderInspection.stock_iff
#print axioms CnLaw.Semantics.ShareholderInspection.higher_charter_ignored
#print axioms CnLaw.Semantics.ShareholderInspection.short_holding
#print axioms CnLaw.Semantics.ShareholderInspection.newly_qualified_iff
#print axioms CnLaw.Semantics.ShareholderInspection.lowering_preserves
#print axioms CnLaw.Semantics.ShareholderInspection.subsidiary_same
#print axioms CnLaw.Semantics.ShareholderInspection.ordinary_right
#print axioms CnLaw.Semantics.ShareholderInspection.accounting_copy
#print axioms CnLaw.Semantics.ShareholderInspection.request_iff
#print axioms CnLaw.Semantics.ShareholderInspection.unqualified_iff
#print axioms CnLaw.Semantics.ShareholderInspection.incomplete_iff
#print axioms CnLaw.Semantics.ShareholderInspection.llc_iff
#print axioms CnLaw.Semantics.ShareholderInspection.refusal_iff
#print axioms CnLaw.Semantics.ShareholderInspection.ordinary_unaffected
#print axioms CnLaw.Semantics.ShareholderInspection.reply_iff
#print axioms CnLaw.Semantics.ShareholderInspection.late_reply
#print axioms CnLaw.Semantics.ShareholderInspection.no_reply
#print axioms CnLaw.Semantics.ShareholderInspection.reply_boundary
#print axioms CnLaw.Semantics.ShareholderInspection.report_and_books

-- Juvenile conditional non-prosecution, Criminal Procedure Law arts. 282–284.
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.fixed_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.permission_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.objection_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.innocence
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.outside_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.pending_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.invalid_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.revoke_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.expiry_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.observing_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.discovery_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.violation_iff
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.new_crime_now
#print axioms CnLaw.Semantics.JuvenileConditionalNonprosecution.single_minor

-- Juvenile records, Criminal Procedure Law Art. 286 and Criminal Law Art. 100.
#print axioms CnLaw.Semantics.JuvenileRecord.criminal_sources
#print axioms CnLaw.Semantics.JuvenileRecord.rejected_iff
#print axioms CnLaw.Semantics.JuvenileRecord.protections_iff
#print axioms CnLaw.Semantics.JuvenileRecord.report_required_iff
#print axioms CnLaw.Semantics.JuvenileRecord.one_month_transition_iff
#print axioms CnLaw.Semantics.JuvenileRecord.judgment_age_irrelevant
#print axioms CnLaw.Semantics.JuvenileRecord.confidential_query_iff
#print axioms CnLaw.Semantics.JuvenileRecord.withhold_iff
#print axioms CnLaw.Semantics.JuvenileRecord.boundaries

-- 《女职工劳动保护特别规定》第七条第一款
#print axioms CnLaw.Semantics.MaternityLeave.total_none_iff
#print axioms CnLaw.Semantics.MaternityLeave.remaining_none_iff
#print axioms CnLaw.Semantics.MaternityLeave.singleton
#print axioms CnLaw.Semantics.MaternityLeave.difficult_adds_fifteen
#print axioms CnLaw.Semantics.MaternityLeave.additional_infant
#print axioms CnLaw.Semantics.MaternityLeave.prenatal_within_base
#print axioms CnLaw.Semantics.MaternityLeave.prenatal_conservation
#print axioms CnLaw.Semantics.MaternityLeave.twins

-- Personal pension withdrawal notice, section IV (2025).
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.provision_pinned
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.age_permanent
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.reset_iff
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.zero_unchanged
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.one_fen
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.saving_contribution
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.reentry_iff
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.no_carry_over
#print axioms CnLaw.Semantics.PersonalPensionRecontribution.allowance_example
-- 《社会保险经办条例》第十条
#print axioms CnLaw.Semantics.SocialRegistration.outsideScope_iff
#print axioms CnLaw.Semantics.SocialRegistration.cleared_iff
#print axioms CnLaw.Semantics.SocialRegistration.outstanding_iff
#print axioms CnLaw.Semantics.SocialRegistration.oneFen_blocks
#print axioms CnLaw.Semantics.SocialRegistration.notStarted_iff
#print axioms CnLaw.Semantics.SocialRegistration.within_limit
#print axioms CnLaw.Semantics.SocialRegistration.past_limit
#print axioms CnLaw.Semantics.SocialRegistration.deadline_boundary

-- Migrant worker wage arrears on merger or division, Article 21
#print axioms CnLaw.Semantics.MigrantWageSuccession.no_arrears_iff
#print axioms CnLaw.Semantics.MigrantWageSuccession.clear_before_iff
#print axioms CnLaw.Semantics.MigrantWageSuccession.successor_may_clear_iff
#print axioms CnLaw.Semantics.MigrantWageSuccession.needs_review_iff
#print axioms CnLaw.Semantics.MigrantWageSuccession.oral_only
#print axioms CnLaw.Semantics.MigrantWageSuccession.one_fen
-- 工程完工后的农民工工资专用账户
#print axioms CnLaw.Semantics.WageAccountClosure.mayApply_iff
#print axioms CnLaw.Semantics.WageAccountClosure.blocked_iff
#print axioms CnLaw.Semantics.WageAccountClosure.notice_boundary
#print axioms CnLaw.Semantics.WageAccountClosure.last_day_step
#print axioms CnLaw.Semantics.WageAccountClosure.one_fen_blocks
#print axioms CnLaw.Semantics.WageAccountClosure.barred_iff
#print axioms CnLaw.Semantics.WageAccountClosure.checksPass_iff
#print axioms CnLaw.Semantics.WageAccountClosure.pending_case_blocks
#print axioms CnLaw.Semantics.WageAccountClosure.clear_project
#print axioms CnLaw.Semantics.WageAccountClosure.allocation_iff
#print axioms CnLaw.Semantics.WageAccountClosure.undetermined_iff
#print axioms CnLaw.Semantics.WageAccountClosure.small_balances

-- 沪府规〔2023〕18号第十三条第一、二款
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.none_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.some_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.zero_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.never_one_fen
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.year_step
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.age_bands
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.age_step
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.version_endpoints
#print axioms CnLaw.Semantics.ShanghaiResidentPensionIncrease.examples_checked
#print axioms CnLaw.Semantics.MedicalFundInvestigation.permission_iff
#print axioms CnLaw.Semantics.MedicalFundInvestigation.suspension_iff
#print axioms CnLaw.Semantics.MedicalFundInvestigation.cooperation_ends_suspension
#print axioms CnLaw.Semantics.MedicalFundInvestigation.advance_iff
#print axioms CnLaw.Semantics.MedicalFundInvestigation.no_advance_iff
#print axioms CnLaw.Semantics.MedicalFundInvestigation.none_iff
#print axioms CnLaw.Semantics.MedicalFundInvestigation.full_advance
#print axioms CnLaw.Semantics.MedicalFundInvestigation.pending_iff
#print axioms CnLaw.Semantics.MedicalFundInvestigation.fraud_iff
#print axioms CnLaw.Semantics.MedicalFundInvestigation.manual_claim_iff
#print axioms CnLaw.Semantics.MedicalFundInvestigation.zero_eligible
#print axioms CnLaw.Semantics.MedicalFundInvestigation.exact_bill
#print axioms CnLaw.Semantics.MedicalFundInvestigation.one_fen_over
#print axioms CnLaw.Semantics.MedicalFundInvestigation.example_amounts

-- 深圳市员工工资支付条例第26条
#print axioms CnLaw.Semantics.ShenzhenRestPay.invalid_iff
#print axioms CnLaw.Semantics.ShenzhenRestPay.duty_iff
#print axioms CnLaw.Semantics.ShenzhenRestPay.noConclusion_iff
#print axioms CnLaw.Semantics.ShenzhenRestPay.threshold

-- 《深圳市员工工资支付条例》第27条第（三）项
#print axioms CnLaw.Semantics.ShenzhenWitnessPay.positive_iff
#print axioms CnLaw.Semantics.ShenzhenWitnessPay.excluded
#print axioms CnLaw.Semantics.ShenzhenWitnessPay.observer_only
#print axioms CnLaw.Semantics.ShenzhenWitnessPay.empty_or_disjoint
#print axioms CnLaw.Semantics.ShenzhenWitnessPay.bounded
#print axioms CnLaw.Semantics.ShenzhenWitnessPay.fully_inside
#print axioms CnLaw.Semantics.ShenzhenWitnessPay.split_normal

-- 基本养老保险基金投资管理办法第41至43条
#print axioms CnLaw.Semantics.BasicPensionFees.cap_iff
#print axioms CnLaw.Semantics.BasicPensionFees.withinCaps_iff
#print axioms CnLaw.Semantics.BasicPensionFees.zero_nav
#print axioms CnLaw.Semantics.BasicPensionFees.zero_rate
#print axioms CnLaw.Semantics.BasicPensionFees.at_caps
#print axioms CnLaw.Semantics.BasicPensionFees.rejected_iff
#print axioms CnLaw.Semantics.BasicPensionFees.total_at_limit
#print axioms CnLaw.Semantics.BasicPensionFees.issued_caps
#print axioms CnLaw.Semantics.BasicPensionFees.one_yuan_over

-- 工会法第44条
#print axioms CnLaw.Semantics.UnionPaymentOrder.orderBasis_iff
#print axioms CnLaw.Semantics.UnionPaymentOrder.justified_excluded
#print axioms CnLaw.Semantics.UnionPaymentOrder.execution_iff
#print axioms CnLaw.Semantics.UnionPaymentOrder.execution_blocked
#print axioms CnLaw.Semantics.UnionPaymentOrder.premature_or_contested
#print axioms CnLaw.Semantics.UnionPaymentOrder.both_applicants

-- 工会法第十一条第一款
#print axioms CnLaw.Semantics.TradeUnionCommittee.none_iff
#print axioms CnLaw.Semantics.TradeUnionCommittee.zero_members
#print axioms CnLaw.Semantics.TradeUnionCommittee.zero_workers
#print axioms CnLaw.Semantics.TradeUnionCommittee.options_iff
#print axioms CnLaw.Semantics.TradeUnionCommittee.required_iff
#print axioms CnLaw.Semantics.TradeUnionCommittee.separate_iff
#print axioms CnLaw.Semantics.TradeUnionCommittee.joint_iff
#print axioms CnLaw.Semantics.TradeUnionCommittee.elect_iff
#print axioms CnLaw.Semantics.TradeUnionCommittee.threshold

#print axioms CnLaw.Semantics.TradeUnionFunds.none_iff
#print axioms CnLaw.Semantics.TradeUnionFunds.account_iff
#print axioms CnLaw.Semantics.TradeUnionFunds.zero_due_iff
#print axioms CnLaw.Semantics.TradeUnionFunds.shortfall_iff
#print axioms CnLaw.Semantics.TradeUnionFunds.covered_iff
#print axioms CnLaw.Semantics.TradeUnionFunds.members_only
#print axioms CnLaw.Semantics.TradeUnionFunds.dues_separate
#print axioms CnLaw.Semantics.TradeUnionFunds.one_fen_more
#print axioms CnLaw.Semantics.TradeUnionFunds.payment_boundary
#print axioms CnLaw.Semantics.TradeUnionFunds.sample_result

-- 《人力资源市场暂行条例》第18、42条
#print axioms CnLaw.Semantics.HumanResourceServices.placement_gains
#print axioms CnLaw.Semantics.HumanResourceServices.placement_threshold
#print axioms CnLaw.Semantics.HumanResourceServices.compliant_and_separate
#print axioms CnLaw.Semantics.HumanResourceServices.invalid_iff
#print axioms CnLaw.Semantics.HumanResourceServices.period_open_iff
#print axioms CnLaw.Semantics.HumanResourceServices.correction_iff
#print axioms CnLaw.Semantics.HumanResourceServices.refusal_fine_iff
#print axioms CnLaw.Semantics.HumanResourceServices.filing_never_placement
#print axioms CnLaw.Semantics.HumanResourceServices.no_fine_iff
#print axioms CnLaw.Semantics.HumanResourceServices.fine_ranges
#print axioms CnLaw.Semantics.HumanResourceServices.fine_edges
#print axioms CnLaw.Semantics.HumanResourceServices.consulting_deadline

-- Trade Union Law, Articles 18(1) and 52(1).
#print axioms CnLaw.Semantics.UnionTransfer.outside_iff
#print axioms CnLaw.Semantics.UnionTransfer.protected_term
#print axioms CnLaw.Semantics.UnionTransfer.consent_boundaries
#print axioms CnLaw.Semantics.UnionTransfer.not_triggered_iff
#print axioms CnLaw.Semantics.UnionTransfer.pending_iff
#print axioms CnLaw.Semantics.UnionTransfer.restore_iff
#print axioms CnLaw.Semantics.UnionTransfer.missing_consent_not_enough
#print axioms CnLaw.Semantics.UnionTransfer.six_month_case

-- 工会法第 53 条
#print axioms CnLaw.Semantics.TradeUnionRemedies.empty_iff
#print axioms CnLaw.Semantics.TradeUnionRemedies.two_iff
#print axioms CnLaw.Semantics.TradeUnionRemedies.order_iff
#print axioms CnLaw.Semantics.TradeUnionRemedies.no_joint_order
#print axioms CnLaw.Semantics.TradeUnionRemedies.no_sum
#print axioms CnLaw.Semantics.TradeUnionRemedies.participation_example

-- 财社〔2026〕1号，第7条第（二）项及第9、10条
#print axioms CnLaw.Semantics.PublicPost.extension_iff
#print axioms CnLaw.Semantics.PublicPost.ordinary_iff
#print axioms CnLaw.Semantics.PublicPost.changes_iff
#print axioms CnLaw.Semantics.PublicPost.reset_both
#print axioms CnLaw.Semantics.PublicPost.no_prior_or_capped
#print axioms CnLaw.Semantics.PublicPost.no_third
#print axioms CnLaw.Semantics.PublicPost.blocked_iff
#print axioms CnLaw.Semantics.PublicPost.recipient_use
#print axioms CnLaw.Semantics.PublicPost.household_example

-- 上海长期护理保险按季筹资与分账
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.age_boundary
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.outside_window_iff
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.approved_accounts
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.unconfirmed_accounts
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.employee_independent
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.resident_independent
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.zero_boundaries
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.pooled_recalculation
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.subsidy_iff
#print axioms CnLaw.Semantics.ShanghaiLongTermCare.example_accounts

-- 财社〔2026〕1号 第五条第（二）项、第九、十条
#print axioms CnLaw.Semantics.FirstStartupSubsidy.nonTime_iff
#print axioms CnLaw.Semantics.FirstStartupSubsidy.review_iff
#print axioms CnLaw.Semantics.FirstStartupSubsidy.mayConsider_iff
#print axioms CnLaw.Semantics.FirstStartupSubsidy.shortOperation
#print axioms CnLaw.Semantics.FirstStartupSubsidy.firstAnniversary
#print axioms CnLaw.Semantics.FirstStartupSubsidy.returningFounder_boundary

-- 就业补助资金管理办法 第6、9、10条
#print axioms CnLaw.Semantics.EmploymentTraining.training_iff
#print axioms CnLaw.Semantics.EmploymentTraining.assessment_iff
#print axioms CnLaw.Semantics.EmploymentTraining.empty_evidence
#print axioms CnLaw.Semantics.EmploymentTraining.completion_only
#print axioms CnLaw.Semantics.EmploymentTraining.training_cap
#print axioms CnLaw.Semantics.EmploymentTraining.third_but_no_fourth
#print axioms CnLaw.Semantics.EmploymentTraining.prior_same_trade
#print axioms CnLaw.Semantics.EmploymentTraining.other_trade_irrelevant
#print axioms CnLaw.Semantics.EmploymentTraining.first_pass_with_certificate
#print axioms CnLaw.Semantics.EmploymentTraining.completion_irrelevant
#print axioms CnLaw.Semantics.EmploymentTraining.common_exclusions

-- 就业补助资金管理办法（财社〔2026〕1号）第5条第（三）项、第9、10条
#print axioms CnLaw.Semantics.EmploymentSubsidy.rejected_iff
#print axioms CnLaw.Semantics.EmploymentSubsidy.excluded
#print axioms CnLaw.Semantics.EmploymentSubsidy.prior_payment
#print axioms CnLaw.Semantics.EmploymentSubsidy.graduate_hire_iff
#print axioms CnLaw.Semantics.EmploymentSubsidy.graduate_flexible_iff
#print axioms CnLaw.Semantics.EmploymentSubsidy.excluded_shares
#print axioms CnLaw.Semantics.EmploymentSubsidy.ceiling_iff
#print axioms CnLaw.Semantics.EmploymentSubsidy.last_fen
#print axioms CnLaw.Semantics.EmploymentSubsidy.ordinary
#print axioms CnLaw.Semantics.EmploymentSubsidy.near_retirement
#print axioms CnLaw.Semantics.EmploymentSubsidy.over_three_years_iff
#print axioms CnLaw.Semantics.EmploymentSubsidy.term_bounds
#print axioms CnLaw.Semantics.EmploymentSubsidy.hardship_hire_iff
#print axioms CnLaw.Semantics.EmploymentSubsidy.hardship_flexible_iff
#print axioms CnLaw.Semantics.EmploymentSubsidy.retirement_examples

-- Migrant wage arrears listing, Articles 5–8 (2026 revision).
#print axioms CnLaw.Semantics.MigrantWageListing.triggered_iff
#print axioms CnLaw.Semantics.MigrantWageListing.pending_iff
#print axioms CnLaw.Semantics.MigrantWageListing.outside_iff
#print axioms CnLaw.Semantics.MigrantWageListing.mustList_iff
#print axioms CnLaw.Semantics.MigrantWageListing.mayOmit_iff
#print axioms CnLaw.Semantics.MigrantWageListing.correction_boundary
#print axioms CnLaw.Semantics.MigrantWageListing.delay_at_threshold
#print axioms CnLaw.Semantics.MigrantWageListing.review_iff
#print axioms CnLaw.Semantics.MigrantWageListing.verification_iff
#print axioms CnLaw.Semantics.MigrantWageListing.no_review_clock
#print axioms CnLaw.Semantics.MigrantWageListing.decision_iff
#print axioms CnLaw.Semantics.MigrantWageListing.timely_objection_requires_response
#print axioms CnLaw.Semantics.MigrantWageListing.incident_witness

-- 社会保险个人权益记录管理办法第10至13条、第16条
#print axioms CnLaw.Semantics.SocialRecordTransfer.after_transfer
#print axioms CnLaw.Semantics.SocialRecordTransfer.deletion_fails
#print axioms CnLaw.Semantics.SocialRecordTransfer.before_dispatch
#print axioms CnLaw.Semantics.SocialRecordTransfer.review_iff
#print axioms CnLaw.Semantics.SocialRecordTransfer.correction_iff
#print axioms CnLaw.Semantics.SocialRecordTransfer.no_target_iff
#print axioms CnLaw.Semantics.SocialRecordTransfer.omitted_months
#print axioms CnLaw.Semantics.SocialRecordTransfer.zero_boundary
#print axioms CnLaw.Semantics.SocialRecordTransfer.staffing_iff
#print axioms CnLaw.Semantics.SocialRecordTransfer.log_iff
#print axioms CnLaw.Semantics.SocialRecordTransfer.archive_iff
#print axioms CnLaw.Semantics.SocialRecordTransfer.completed_iff
#print axioms CnLaw.Semantics.SocialRecordTransfer.no_log
#print axioms CnLaw.Semantics.SocialRecordTransfer.transfer_example

-- 医疗机构医疗保障定点管理暂行办法第十二条（三）至（八）
#print axioms CnLaw.Semantics.MedicalDesignation.barred_iff
#print axioms CnLaw.Semantics.MedicalDesignation.clear_iff
#print axioms CnLaw.Semantics.MedicalDesignation.empty_clear
#print axioms CnLaw.Semantics.MedicalDesignation.penalty_independent
#print axioms CnLaw.Semantics.MedicalDesignation.discovery_window
#print axioms CnLaw.Semantics.MedicalDesignation.violation_clear
#print axioms CnLaw.Semantics.MedicalDesignation.breach_clear
#print axioms CnLaw.Semantics.MedicalDesignation.one_to_three
#print axioms CnLaw.Semantics.MedicalDesignation.former_institution_window
#print axioms CnLaw.Semantics.MedicalDesignation.listing_independent

-- 国家医疗保障局令第2号第8、9条
#print axioms CnLaw.Semantics.MedicalDesignationIntake.excluded_refused
#print axioms CnLaw.Semantics.MedicalDesignationIntake.immediate
#print axioms CnLaw.Semantics.MedicalDesignationIntake.notice_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.invalid_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.net_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.timely_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.overdue_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.exact_limit
#print axioms CnLaw.Semantics.MedicalDesignationIntake.reassess_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.initial_no_bar
#print axioms CnLaw.Semantics.MedicalDesignationIntake.premature_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.pass_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.barred_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.expired_iff
#print axioms CnLaw.Semantics.MedicalDesignationIntake.bar_boundary

-- 住房公积金管理条例第 24 条第 1、2 款
#print axioms CnLaw.Semantics.HousingFundWithdrawal.eligible_iff
#print axioms CnLaw.Semantics.HousingFundWithdrawal.no_ground_iff
#print axioms CnLaw.Semantics.HousingFundWithdrawal.housing_works_iff
#print axioms CnLaw.Semantics.HousingFundWithdrawal.mayClose_iff
#print axioms CnLaw.Semantics.HousingFundWithdrawal.closure_requires_eligibility
#print axioms CnLaw.Semantics.HousingFundWithdrawal.incapacity_boundary
#print axioms CnLaw.Semantics.HousingFundWithdrawal.sole_incapacity
#print axioms CnLaw.Semantics.HousingFundWithdrawal.decoration_only_basis
#print axioms CnLaw.Semantics.HousingFundWithdrawal.other_approved_boundary
#print axioms CnLaw.Semantics.HousingFundWithdrawal.incapacity_witness
#print axioms CnLaw.Semantics.HousingFundWithdrawal.concurrent_grounds

-- 医疗机构医疗保障定点管理暂行办法第42至45条
#print axioms CnLaw.Semantics.MedicalAgreement.empty_history
#print axioms CnLaw.Semantics.MedicalAgreement.other_term
#print axioms CnLaw.Semantics.MedicalAgreement.partial_unchanged
#print axioms CnLaw.Semantics.MedicalAgreement.duty_iff
#print axioms CnLaw.Semantics.MedicalAgreement.next_suspension
#print axioms CnLaw.Semantics.MedicalAgreement.uncounted_suspension
#print axioms CnLaw.Semantics.MedicalAgreement.first_suspension
#print axioms CnLaw.Semantics.MedicalAgreement.second_even_if_corrected
#print axioms CnLaw.Semantics.MedicalAgreement.sync_suspend_iff
#print axioms CnLaw.Semantics.MedicalAgreement.sync_rescind_iff
#print axioms CnLaw.Semantics.MedicalAgreement.no_sync_iff
#print axioms CnLaw.Semantics.MedicalAgreement.request_iff
#print axioms CnLaw.Semantics.MedicalAgreement.expiry_iff

-- Housing Provident Fund Regulations, Articles 19, 20 and 40.
#print axioms CnLaw.Semantics.HousingProvidentRelief.approved_iff
#print axioms CnLaw.Semantics.HousingProvidentRelief.review_alone
#print axioms CnLaw.Semantics.HousingProvidentRelief.delegated_deferral
#print axioms CnLaw.Semantics.HousingProvidentRelief.unauthorized_centre
#print axioms CnLaw.Semantics.HousingProvidentRelief.reduction_bounds
#print axioms CnLaw.Semantics.HousingProvidentRelief.deferral_iff
#print axioms CnLaw.Semantics.HousingProvidentRelief.order_iff
#print axioms CnLaw.Semantics.HousingProvidentRelief.no_application_without_order
#print axioms CnLaw.Semantics.HousingProvidentRelief.fifth_day
#print axioms CnLaw.Semantics.HousingProvidentRelief.sixth_day_review_only
#print axioms CnLaw.Semantics.HousingProvidentRelief.last_order_day
#print axioms CnLaw.Semantics.HousingProvidentRelief.application_iff
#print axioms CnLaw.Semantics.HousingProvidentRelief.cured

-- 超龄劳动者基本权益保障暂行规定 第2、6至8、23、24条
#print axioms CnLaw.Semantics.RetirementEngagement.before_commencement
#print axioms CnLaw.Semantics.RetirementEngagement.unknown_pending
#print axioms CnLaw.Semantics.RetirementEngagement.agreement_iff
#print axioms CnLaw.Semantics.RetirementEngagement.ordinary_at_or_below
#print axioms CnLaw.Semantics.RetirementEngagement.delay_priority
#print axioms CnLaw.Semantics.RetirementEngagement.no_effects_iff
#print axioms CnLaw.Semantics.RetirementEngagement.writing_iff
#print axioms CnLaw.Semantics.RetirementEngagement.variation_iff
#print axioms CnLaw.Semantics.RetirementEngagement.termination_iff
#print axioms CnLaw.Semantics.RetirementEngagement.early_rehire_completion
#print axioms CnLaw.Semantics.RetirementEngagement.opening_day_examples

-- 事业单位工作人员处分规定第2、4、14、26、43条
#print axioms CnLaw.Semantics.InstitutionRetirement.retirementBar_iff
#print axioms CnLaw.Semantics.InstitutionRetirement.management_referral
#print axioms CnLaw.Semantics.InstitutionRetirement.unresolved_and_noSanction
#print axioms CnLaw.Semantics.InstitutionRetirement.investigation_iff
#print axioms CnLaw.Semantics.InstitutionRetirement.adjustment_iff
#print axioms CnLaw.Semantics.InstitutionRetirement.below_threshold_iff

-- Guangdong work injury insurance, Articles 31–33 and 64.
#print axioms CnLaw.Semantics.GuangdongInjuryExit.article31
#print axioms CnLaw.Semantics.GuangdongInjuryExit.article32
#print axioms CnLaw.Semantics.GuangdongInjuryExit.higher_city
#print axioms CnLaw.Semantics.GuangdongInjuryExit.province_applies
#print axioms CnLaw.Semantics.GuangdongInjuryExit.floor_inclusive
#print axioms CnLaw.Semantics.GuangdongInjuryExit.inside_inclusive
#print axioms CnLaw.Semantics.GuangdongInjuryExit.cap_inclusive
#print axioms CnLaw.Semantics.GuangdongInjuryExit.keep_personal
#print axioms CnLaw.Semantics.GuangdongInjuryExit.use_departure
#print axioms CnLaw.Semantics.GuangdongInjuryExit.settle_iff
#print axioms CnLaw.Semantics.GuangdongInjuryExit.no_settlement_iff
#print axioms CnLaw.Semantics.GuangdongInjuryExit.invalid_window_iff
#print axioms CnLaw.Semantics.GuangdongInjuryExit.exclusion
#print axioms CnLaw.Semantics.GuangdongInjuryExit.grade_eight_payments

-- 人社部令第49号：举报办结期限
#print axioms CnLaw.Semantics.FundReportClock.close_iff
#print axioms CnLaw.Semantics.FundReportClock.remains_pending_iff
#print axioms CnLaw.Semantics.FundReportClock.restart_iff
#print axioms CnLaw.Semantics.FundReportClock.original_iff
#print axioms CnLaw.Semantics.FundReportClock.refuse_iff
#print axioms CnLaw.Semantics.FundReportClock.closed_new_lead
#print axioms CnLaw.Semantics.FundReportClock.charge_lt_iff
#print axioms CnLaw.Semantics.FundReportClock.full_charge
#print axioms CnLaw.Semantics.FundReportClock.resume
#print axioms CnLaw.Semantics.FundReportClock.invalid_extension_iff
#print axioms CnLaw.Semantics.FundReportClock.limit_bounds
#print axioms CnLaw.Semantics.FundReportClock.extension_edges
#print axioms CnLaw.Semantics.FundReportClock.balance_invalid_iff
#print axioms CnLaw.Semantics.FundReportClock.balance_after_repeat
#print axioms CnLaw.Semantics.FundReportClock.merged_resume
#print axioms CnLaw.Semantics.FundReportClock.due_and_late
#print axioms CnLaw.Semantics.FundReportClock.fifteen_left

-- 民事诉讼法第 47–50、85 条。当事人申请回避与复议。
#print axioms CnLaw.Semantics.CivilRecusal.filing_iff
#print axioms CnLaw.Semantics.CivilRecusal.late_discovery
#print axioms CnLaw.Semantics.CivilRecusal.authority_split
#print axioms CnLaw.Semantics.CivilRecusal.reconsider_iff
#print axioms CnLaw.Semantics.CivilRecusal.suspend_iff
#print axioms CnLaw.Semantics.CivilRecusal.urgent_only
#print axioms CnLaw.Semantics.CivilRecusal.review_continues_iff
#print axioms CnLaw.Semantics.CivilRecusal.no_repeat
#print axioms CnLaw.Semantics.CivilRecusal.reversed_iff
#print axioms CnLaw.Semantics.CivilRecusal.timely_iff
#print axioms CnLaw.Semantics.CivilRecusal.late_iff
#print axioms CnLaw.Semantics.CivilRecusal.due_date
#print axioms CnLaw.Semantics.CivilRecusal.review_before_rejection
#print axioms CnLaw.Semantics.CivilRecusal.both_timely
#print axioms CnLaw.Semantics.CivilRecusal.independent_clocks

-- 民事诉讼法第 165、166、169 条及民诉法解释的小额诉讼规则
#print axioms CnLaw.Semantics.SmallClaims.published_first
#print axioms CnLaw.Semantics.SmallClaims.fallback
#print axioms CnLaw.Semantics.SmallClaims.partition
#print axioms CnLaw.Semantics.SmallClaims.cent_boundaries
#print axioms CnLaw.Semantics.SmallClaims.exclusion_priority
#print axioms CnLaw.Semantics.SmallClaims.invalid_iff
#print axioms CnLaw.Semantics.SmallClaims.outcome
#print axioms CnLaw.Semantics.SmallClaims.exit_iff
#print axioms CnLaw.Semantics.SmallClaims.counterclaim_exit
#print axioms CnLaw.Semantics.SmallClaims.objection_review
#print axioms CnLaw.Semantics.SmallClaims.tenWan

-- 北京市社会保险基金监督举报奖励暂行办法
#print axioms CnLaw.Semantics.BeijingFundReward.scope_iff
#print axioms CnLaw.Semantics.BeijingFundReward.anonymous_waiver_iff
#print axioms CnLaw.Semantics.BeijingFundReward.anonymous_iff
#print axioms CnLaw.Semantics.BeijingFundReward.eligible_iff
#print axioms CnLaw.Semantics.BeijingFundReward.ready_iff
#print axioms CnLaw.Semantics.BeijingFundReward.duty_blocks
#print axioms CnLaw.Semantics.BeijingFundReward.winner_iff
#print axioms CnLaw.Semantics.BeijingFundReward.unique_recipient
#print axioms CnLaw.Semantics.BeijingFundReward.second_accepted_first
#print axioms CnLaw.Semantics.BeijingFundReward.tied_pair
#print axioms CnLaw.Semantics.BeijingFundReward.joint_iff
#print axioms CnLaw.Semantics.BeijingFundReward.joint_none
#print axioms CnLaw.Semantics.BeijingFundReward.agency_remaining
#print axioms CnLaw.Semantics.BeijingFundReward.waiver_iff
#print axioms CnLaw.Semantics.BeijingFundReward.no_receipt
#print axioms CnLaw.Semantics.BeijingFundReward.within_window
#print axioms CnLaw.Semantics.BeijingFundReward.justified_delay
#print axioms CnLaw.Semantics.BeijingFundReward.acceptance_example

-- Public institution staff discipline, Articles 32 and 36–38.
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.release_iff
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.release_effects
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.revocation_iff
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.change_iff
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.treatment_iff
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.compensation_exact
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.compensation_without_adjustment
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.compensation_positive_iff
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.compensation_zero_iff
#print axioms CnLaw.Semantics.InstitutionDisciplinePay.demotion_review

-- Criminal Law, Articles 65–66, 81, 85 and 99.
#print axioms CnLaw.Semantics.CriminalRecidivism.general_iff
#print axioms CnLaw.Semantics.CriminalRecidivism.unfinished_excludes_both
#print axioms CnLaw.Semantics.CriminalRecidivism.before_expiry
#print axioms CnLaw.Semantics.CriminalRecidivism.parole_window
#print axioms CnLaw.Semantics.CriminalRecidivism.five_year_boundary
#print axioms CnLaw.Semantics.CriminalRecidivism.listed_pair
#print axioms CnLaw.Semantics.CriminalRecidivism.unresolved_iff
#print axioms CnLaw.Semantics.CriminalRecidivism.recidivist_iff
#print axioms CnLaw.Semantics.CriminalRecidivism.ordinary_after_five
#print axioms CnLaw.Semantics.CriminalRecidivism.parole_bar
#print axioms CnLaw.Semantics.CriminalRecidivism.parole_none_iff
#print axioms CnLaw.Semantics.CriminalRecidivism.parole_examples

-- 刑事诉讼法第55、56、60条
#print axioms CnLaw.Semantics.CriminalEvidence.statement_excluded_iff
#print axioms CnLaw.Semantics.CriminalEvidence.exhibit_excluded_iff
#print axioms CnLaw.Semantics.CriminalEvidence.unresolved_exhibit_excluded
#print axioms CnLaw.Semantics.CriminalEvidence.passes_iff
#print axioms CnLaw.Semantics.CriminalEvidence.excluded_batch_irrelevant
#print axioms CnLaw.Semantics.CriminalEvidence.only_confessions_block
#print axioms CnLaw.Semantics.CriminalEvidence.without_confession
#print axioms CnLaw.Semantics.CriminalEvidence.document_boundary

-- Execution objection actions, Article 11.
#print axioms CnLaw.Semantics.HousingConsumer.timely_total_iff
#print axioms CnLaw.Semantics.HousingConsumer.support_iff
#print axioms CnLaw.Semantics.HousingConsumer.full_payment
#print axioms CnLaw.Semantics.HousingConsumer.single_top_up
#print axioms CnLaw.Semantics.HousingConsumer.invalid_account
#print axioms CnLaw.Semantics.HousingConsumer.shortfall
#print axioms CnLaw.Semantics.HousingConsumer.transfer_iff
#print axioms CnLaw.Semantics.HousingConsumer.return_iff
#print axioms CnLaw.Semantics.HousingConsumer.million_example

-- Direct administrative filing periods (Arts. 46, 48 and 法释〔2026〕3号).
#print axioms CnLaw.Semantics.DirectAdminFiling.anchor_eq_max
#print axioms CnLaw.Semantics.DirectAdminFiling.unresolved_iff
#print axioms CnLaw.Semantics.DirectAdminFiling.timely_iff
#print axioms CnLaw.Semantics.DirectAdminFiling.correct_iff
#print axioms CnLaw.Semantics.DirectAdminFiling.omitted_iff
#print axioms CnLaw.Semantics.DirectAdminFiling.unaware_iff
#print axioms CnLaw.Semantics.DirectAdminFiling.annual_binds
#print axioms CnLaw.Semantics.DirectAdminFiling.last_day
#print axioms CnLaw.Semantics.DirectAdminFiling.past_deadline
#print axioms CnLaw.Semantics.DirectAdminFiling.outer_bar
#print axioms CnLaw.Semantics.DirectAdminFiling.knowledge_too_late
#print axioms CnLaw.Semantics.DirectAdminFiling.outer_binds

-- 公司法第 224、225、235 条，减资和清算的债权人通知、公告与行权期间
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.sources
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.notice_excluded_iff
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.notice_ten_days
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.publication_timely_iff
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.publication_gap
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.reduction_exception
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.receipt_controls
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.receipt_boundary
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.publication_boundary
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.missing_evidence
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.receipt_unresolved_iff
#print axioms CnLaw.Semantics.CompanyLaw.CreditorNotice.two_clocks

-- 公司法第218–220条 母子公司吸收合并
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.recombine
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.all_combinations
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.stake_step
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.charter_exception
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.last_fen
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.one_fen_step
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.both_limits
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.add_price
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.minority_iff
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.omission_iff
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.resolution_taken
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.creditors_both
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.both_skipped
#print axioms CnLaw.Semantics.CompanyLaw.Absorption.example_yuan

-- Administrative Litigation Law, Arts. 34–36 and SPC Interpretation Art. 34.
#print axioms CnLaw.Semantics.AdminLitigationEvidence.available_iff
#print axioms CnLaw.Semantics.AdminLitigationEvidence.no_written_request
#print axioms CnLaw.Semantics.AdminLitigationEvidence.application_cutoff
#print axioms CnLaw.Semantics.AdminLitigationEvidence.excluded
#print axioms CnLaw.Semantics.AdminLitigationEvidence.timely_iff
#print axioms CnLaw.Semantics.AdminLitigationEvidence.further_grounds
#print axioms CnLaw.Semantics.AdminLitigationEvidence.late_like_omitted
#print axioms CnLaw.Semantics.AdminLitigationEvidence.absent_iff
#print axioms CnLaw.Semantics.AdminLitigationEvidence.day15_day16
#print axioms CnLaw.Semantics.AdminLitigationEvidence.supplement_iff
#print axioms CnLaw.Semantics.AdminLitigationEvidence.extension_independent
#print axioms CnLaw.Semantics.AdminLitigationEvidence.separate_grants

-- 夫妻财产约定与法定归属
#print axioms CnLaw.Semantics.SpousalProperty.statutory_paths
#print axioms CnLaw.Semantics.SpousalProperty.joint_iff
#print axioms CnLaw.Semantics.SpousalProperty.designation_controls
#print axioms CnLaw.Semantics.SpousalProperty.fallback
#print axioms CnLaw.Semantics.SpousalProperty.written_controls
#print axioms CnLaw.Semantics.SpousalProperty.other_item
#print axioms CnLaw.Semantics.SpousalProperty.empty
#print axioms CnLaw.Semantics.SpousalProperty.zero_value
#print axioms CnLaw.Semantics.SpousalProperty.conservation
#print axioms CnLaw.Semantics.SpousalProperty.unaffected_totals
#print axioms CnLaw.Semantics.SpousalProperty.separate_credit
#print axioms CnLaw.Semantics.SpousalProperty.wages_example

-- 行政强制法第 50–52、69 条
#print axioms CnLaw.Semantics.SubstitutePerformance.sources_live
#print axioms CnLaw.Semantics.SubstitutePerformance.stop_iff
#print axioms CnLaw.Semantics.SubstitutePerformance.proceed_iff
#print axioms CnLaw.Semantics.SubstitutePerformance.holiday_invariant
#print axioms CnLaw.Semantics.SubstitutePerformance.third_workday
#print axioms CnLaw.Semantics.SubstitutePerformance.no_reminder
#print axioms CnLaw.Semantics.SubstitutePerformance.incomplete_decision
#print axioms CnLaw.Semantics.SubstitutePerformance.ordinary_witness
#print axioms CnLaw.Semantics.SubstitutePerformance.immediate_iff
#print axioms CnLaw.Semantics.SubstitutePerformance.refusal_insufficient
#print axioms CnLaw.Semantics.SubstitutePerformance.duties_discharged_iff
#print axioms CnLaw.Semantics.SubstitutePerformance.road_spill

-- National Social Security Fund domestic investment, Order No. 117.
#print axioms CnLaw.Semantics.NssfAdmission.outside_iff
#print axioms CnLaw.Semantics.NssfAdmission.pass_iff
#print axioms CnLaw.Semantics.NssfAdmission.fail_iff
#print axioms CnLaw.Semantics.NssfAdmission.pending_iff
#print axioms CnLaw.Semantics.NssfAdmission.compliance_veto
#print axioms CnLaw.Semantics.NssfAdmission.manager_shortfall
#print axioms CnLaw.Semantics.NssfAdmission.custodian_boundary
#print axioms CnLaw.Semantics.NssfAdmission.custodian_shortfall
#print axioms CnLaw.Semantics.NssfAdmission.manager_only_band
#print axioms CnLaw.Semantics.NssfAdmission.custodian_independent

-- Civil Code, Articles 303–304: partition of co-owned property.
#print axioms CnLaw.Semantics.CoOwnershipPartition.request_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.binding_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.unclear_eq_absent
#print axioms CnLaw.Semantics.CoOwnershipPartition.fixedTerm_request_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.blocked_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.pending_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.agreed_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.inKind_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.proceeds_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.fallback_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.fixedTerm_inKind_iff
#print axioms CnLaw.Semantics.CoOwnershipPartition.duringTerm_diminution

-- Lost bills: Civil Procedure Law arts. 229–233 and SPC interpretation arts. 447–450.
#print axioms CnLaw.Semantics.LostBillNotice.meets_both_iff
#print axioms CnLaw.Semantics.LostBillNotice.least_expiry
#print axioms CnLaw.Semantics.LostBillNotice.sixty_days_exact_iff
#print axioms CnLaw.Semantics.LostBillNotice.payment_controls_iff
#print axioms CnLaw.Semantics.LostBillNotice.outside_iff
#print axioms CnLaw.Semantics.LostBillNotice.before_notice
#print axioms CnLaw.Semantics.LostBillNotice.closed_cases
#print axioms CnLaw.Semantics.LostBillNotice.inspection_and_mismatch
#print axioms CnLaw.Semantics.LostBillNotice.valid_claim
#print axioms CnLaw.Semantics.LostBillNotice.late_claim_preempts_judgment
#print axioms CnLaw.Semantics.LostBillNotice.no_automatic_judgment
#print axioms CnLaw.Semantics.LostBillNotice.request_window
#print axioms CnLaw.Semantics.LostBillNotice.day71

-- 企业破产法第2、32条及破产法规定（二）第9、10、14至16条，个别清偿撤销。
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.invalid_iff
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.missing_facts
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.missing_window
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.insolvent_iff
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.support_iff
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.window_iff
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.security_threshold
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.one_fen
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.proceeding_iff
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.protected_purpose
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.partial_payment
#print axioms CnLaw.Semantics.Bankruptcy.PaymentAvoidance.overlapping_exceptions

-- Enterprise Bankruptcy Law, Arts. 59, 61(1)(7), 97–99.
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.total_eq_unsecured
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.passes_iff
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.half_fails
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.two_thirds_iff_majority
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.insufficient_attendance
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.secured_insert
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.recognition_iff
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.bankruptcy_iff
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.passage_alone
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.boundary_result
#print axioms CnLaw.Semantics.Bankruptcy.Compromise.absent_fen_tips_vote

-- Civil Procedure Law, Arts. 236 and 238.
#print axioms CnLaw.Semantics.EnforcementObjection.review_window
#print axioms CnLaw.Semantics.EnforcementObjection.review_late
#print axioms CnLaw.Semantics.EnforcementObjection.conduct_rulings
#print axioms CnLaw.Semantics.EnforcementObjection.suspension_iff
#print axioms CnLaw.Semantics.EnforcementObjection.asset_rejected_iff
#print axioms CnLaw.Semantics.EnforcementObjection.reconsideration_iff
#print axioms CnLaw.Semantics.EnforcementObjection.suit_iff
#print axioms CnLaw.Semantics.EnforcementObjection.no_exchange
#print axioms CnLaw.Semantics.EnforcementObjection.supervision_iff
#print axioms CnLaw.Semantics.EnforcementObjection.undecided_or_accepted
#print axioms CnLaw.Semantics.EnforcementObjection.late_refusal
#print axioms CnLaw.Semantics.EnforcementObjection.gap_iff
#print axioms CnLaw.Semantics.EnforcementObjection.day_twelve
#print axioms CnLaw.Semantics.EnforcementObjection.asset_forum
#print axioms CnLaw.Semantics.EnforcementObjection.conduct_forum

-- 保险法第十六条及保险法解释（二）第五至八条
#print axioms CnLaw.Semantics.InsuranceDisclosure.available_iff
#print axioms CnLaw.Semantics.InsuranceDisclosure.either_expired
#print axioms CnLaw.Semantics.InsuranceDisclosure.day30_31
#print axioms CnLaw.Semantics.InsuranceDisclosure.excluded
#print axioms CnLaw.Semantics.InsuranceDisclosure.keep_iff
#print axioms CnLaw.Semantics.InsuranceDisclosure.refund_iff
#print axioms CnLaw.Semantics.InsuranceDisclosure.no_serious_impact
#print axioms CnLaw.Semantics.InsuranceDisclosure.direct_denial
#print axioms CnLaw.Semantics.InsuranceDisclosure.payment
#print axioms CnLaw.Semantics.InsuranceDisclosure.year_one

-- Insurance Law, Articles 60–62
#print axioms CnLaw.Semantics.InsuranceSubrogation.waiver_iff
#print axioms CnLaw.Semantics.InsuranceSubrogation.limits
#print axioms CnLaw.Semantics.InsuranceSubrogation.ordinary_partition
#print axioms CnLaw.Semantics.InsuranceSubrogation.positive_iff
#print axioms CnLaw.Semantics.InsuranceSubrogation.insured_exhausted_iff
#print axioms CnLaw.Semantics.InsuranceSubrogation.protected_claims
#print axioms CnLaw.Semantics.InsuranceSubrogation.intentional_claims
#print axioms CnLaw.Semantics.InsuranceSubrogation.payment_shift
#print axioms CnLaw.Semantics.InsuranceSubrogation.examples

-- Anti-Monopoly Law, Article 24
#print axioms CnLaw.Semantics.MarketDominance.invalid_iff
#print axioms CnLaw.Semantics.MarketDominance.single
#print axioms CnLaw.Semantics.MarketDominance.pair
#print axioms CnLaw.Semantics.MarketDominance.triple
#print axioms CnLaw.Semantics.MarketDominance.pair_survivor
#print axioms CnLaw.Semantics.MarketDominance.triple_only
#print axioms CnLaw.Semantics.MarketDominance.tenth_included
#print axioms CnLaw.Semantics.MarketDominance.rebuttal_iff
#print axioms CnLaw.Semantics.MarketDominance.examples

-- 民事诉讼法第 109–111 条、民诉法解释第 169 条
#print axioms CnLaw.Semantics.CivilAdvanceExecution.prerequisites_iff
#print axioms CnLaw.Semantics.CivilAdvanceExecution.reject_iff
#print axioms CnLaw.Semantics.CivilAdvanceExecution.unavailable_iff
#print axioms CnLaw.Semantics.CivilAdvanceExecution.ceiling_iff
#print axioms CnLaw.Semantics.CivilAdvanceExecution.permits_iff
#print axioms CnLaw.Semantics.CivilAdvanceExecution.ceiling_is_greatest
#print axioms CnLaw.Semantics.CivilAdvanceExecution.no_capacity
#print axioms CnLaw.Semantics.CivilAdvanceExecution.other_requires_emergency
#print axioms CnLaw.Semantics.CivilAdvanceExecution.review_none_iff
#print axioms CnLaw.Semantics.CivilAdvanceExecution.review_once_no_stay
#print axioms CnLaw.Semantics.CivilAdvanceExecution.medical_boundary

-- Criminal Law, Arts. 76–77
#print axioms CnLaw.Semantics.CriminalProbation.new_iff
#print axioms CnLaw.Semantics.CriminalProbation.omitted_iff
#print axioms CnLaw.Semantics.CriminalProbation.crime_consequence
#print axioms CnLaw.Semantics.CriminalProbation.last_discovery
#print axioms CnLaw.Semantics.CriminalProbation.late_discovery
#print axioms CnLaw.Semantics.CriminalProbation.original_iff
#print axioms CnLaw.Semantics.CriminalProbation.breach_outside_iff
#print axioms CnLaw.Semantics.CriminalProbation.last_prohibition
#print axioms CnLaw.Semantics.CriminalProbation.minor_like_clear
#print axioms CnLaw.Semantics.CriminalProbation.plan_available_iff

#print axioms CnLaw.Semantics.ReconsiderationHearing.mandatory_iff
#print axioms CnLaw.Semantics.ReconsiderationHearing.discretionary_iff
#print axioms CnLaw.Semantics.ReconsiderationHearing.noGround_iff
#print axioms CnLaw.Semantics.ReconsiderationHearing.absence_effects
#print axioms CnLaw.Semantics.ReconsiderationHearing.refusal_preserves_mandate
#print axioms CnLaw.Semantics.ReconsiderationHearing.preparation_iff
#print axioms CnLaw.Semantics.ReconsiderationHearing.shortfall
#print axioms CnLaw.Semantics.ReconsiderationHearing.substitution_iff
#print axioms CnLaw.Semantics.ReconsiderationHearing.personal_attendance
#print axioms CnLaw.Semantics.ReconsiderationHearing.major_boundary

-- 著作权法第十八条、实施条例第十二条
#print axioms CnLaw.Semantics.EmploymentWork.outside_iff
#print axioms CnLaw.Semantics.EmploymentWork.split_iff
#print axioms CnLaw.Semantics.EmploymentWork.ordinary_iff
#print axioms CnLaw.Semantics.EmploymentWork.restriction_iff
#print axioms CnLaw.Semantics.EmploymentWork.sharing_iff
#print axioms CnLaw.Semantics.EmploymentWork.no_bar_iff
#print axioms CnLaw.Semantics.EmploymentWork.nonordinary
#print axioms CnLaw.Semantics.EmploymentWork.rights_invariant
#print axioms CnLaw.Semantics.EmploymentWork.delivery_to_expiry

-- Personal Information Protection Law, Article 24(2)–(3)
#print axioms CnLaw.Semantics.AutomatedDecision.source_locations
#print axioms CnLaw.Semantics.AutomatedDecision.outside_iff
#print axioms CnLaw.Semantics.AutomatedDecision.met_iff
#print axioms CnLaw.Semantics.AutomatedDecision.missing_iff
#print axioms CnLaw.Semantics.AutomatedDecision.rights_iff
#print axioms CnLaw.Semantics.AutomatedDecision.choice_independent
#print axioms CnLaw.Semantics.AutomatedDecision.rights_independent
#print axioms CnLaw.Semantics.AutomatedDecision.repair_preserves_rights
#print axioms CnLaw.Semantics.AutomatedDecision.major_decision_modes
#print axioms CnLaw.Semantics.LaborInspectionPeriod.oneOff_start
#print axioms CnLaw.Semantics.LaborInspectionPeriod.continuing_start
#print axioms CnLaw.Semantics.LaborInspectionPeriod.unresolved_start
#print axioms CnLaw.Semantics.LaborInspectionPeriod.barred_iff
#print axioms CnLaw.Semantics.LaborInspectionPeriod.notBarred_on_lastDay
#print axioms CnLaw.Semantics.LaborInspectionPeriod.inconsistent_history_needsReview
#print axioms CnLaw.Semantics.LaborInspectionPeriod.unresolved_after_lastDay_needsReview
#print axioms CnLaw.Semantics.LaborInspectionPeriod.notBarred_of_timelyEvent
#print axioms CnLaw.Semantics.LaborInspectionPeriod.future_start_needsReview

-- 京人社发〔2026〕7号第二项
#print axioms CnLaw.Generated.beijing_social_insurance_bases_2026_increasing_ok
#print axioms CnLaw.Generated.beijing_social_insurance_bases_2026_numbering_ok
#print axioms CnLaw.Semantics.BeijingFlexiblePension.scope_missing
#print axioms CnLaw.Semantics.BeijingFlexiblePension.scope_complete
#print axioms CnLaw.Semantics.BeijingFlexiblePension.pending_iff
#print axioms CnLaw.Semantics.BeijingFlexiblePension.outside_iff
#print axioms CnLaw.Semantics.BeijingFlexiblePension.invalid_iff
#print axioms CnLaw.Semantics.BeijingFlexiblePension.valid_iff
#print axioms CnLaw.Semantics.BeijingFlexiblePension.boundaries
#print axioms CnLaw.Semantics.BeijingFlexiblePension.july_examples

#print axioms CnLaw.Semantics.ChildLaborHiring.age_unknown
#print axioms CnLaw.Semantics.ChildLaborHiring.age_at_least_sixteen
#print axioms CnLaw.Semantics.ChildLaborHiring.special_craft_review
#print axioms CnLaw.Semantics.ChildLaborHiring.underage_prohibited_iff
#print axioms CnLaw.Semantics.ChildLaborHiring.compliant_iff
#print axioms CnLaw.Semantics.ChildLaborHiring.safeguards_breached_iff
#print axioms CnLaw.Semantics.ChildLaborHiring.underage_pending_iff
#print axioms CnLaw.Semantics.ChildLaborHiring.restaurant_and_athlete

#print axioms CnLaw.Generated.beijing_pension_adjustment_2025_numbering_ok
#print axioms CnLaw.Generated.beijing_pension_adjustment_2025_increasing_ok
#print axioms CnLaw.Semantics.BeijingPensionAdjustment2025.lower_band
#print axioms CnLaw.Semantics.BeijingPensionAdjustment2025.top_up_iff
#print axioms CnLaw.Semantics.BeijingPensionAdjustment2025.plateau_iff
#print axioms CnLaw.Semantics.BeijingPensionAdjustment2025.upper_tail
#print axioms CnLaw.Semantics.BeijingPensionAdjustment2025.adjusted_mono
#print axioms CnLaw.Semantics.BeijingPensionAdjustment2025.examples

-- 防暑降温措施管理办法第八条第（一）项、第二十四条
#print axioms CnLaw.Semantics.OutdoorHeat.pending_iff
#print axioms CnLaw.Semantics.OutdoorHeat.exception_iff
#print axioms CnLaw.Semantics.OutdoorHeat.below_iff
#print axioms CnLaw.Semantics.OutdoorHeat.shorten_iff
#print axioms CnLaw.Semantics.OutdoorHeat.limited_iff
#print axioms CnLaw.Semantics.OutdoorHeat.stop_iff
#print axioms CnLaw.Semantics.OutdoorHeat.rotation_requirements
#print axioms CnLaw.Semantics.OutdoorHeat.limited_requirements
#print axioms CnLaw.Semantics.OutdoorHeat.stop_requires_zero
#print axioms CnLaw.Semantics.OutdoorHeat.boundary_399_400

-- 人社部发〔2024〕76号第一、二、五部分及执行期
#print axioms CnLaw.Generated.older_unemployed_pension_notice_increasing_ok
#print axioms CnLaw.Generated.older_unemployed_pension_notice_numbering_ok
#print axioms CnLaw.Semantics.OlderUnemployedPension.pending_iff
#print axioms CnLaw.Semantics.OlderUnemployedPension.excluded_iff
#print axioms CnLaw.Semantics.OlderUnemployedPension.split_iff
#print axioms CnLaw.Semantics.OlderUnemployedPension.conserved
#print axioms CnLaw.Semantics.OlderUnemployedPension.at_or_above_minimum
#print axioms CnLaw.Semantics.OlderUnemployedPension.zero_payment
#print axioms CnLaw.Semantics.OlderUnemployedPension.cessation
#print axioms CnLaw.Semantics.OlderUnemployedPension.outside_window
#print axioms CnLaw.Semantics.OlderUnemployedPension.too_early
#print axioms CnLaw.Semantics.OlderUnemployedPension.extension_parity

-- Social Insurance Administration, Article 18.
#print axioms CnLaw.Generated.social_insurance_administration_article_18_numbering_ok
#print axioms CnLaw.Generated.social_insurance_administration_article_18_increasing_ok
#print axioms CnLaw.Semantics.PensionDeadline.source_exists
#print axioms CnLaw.Semantics.PensionDeadline.pending_iff
#print axioms CnLaw.Semantics.PensionDeadline.reversed_pending
#print axioms CnLaw.Semantics.PensionDeadline.same_day
#print axioms CnLaw.Semantics.PensionDeadline.receipt_rule
#print axioms CnLaw.Semantics.PensionDeadline.nonwork_ignored
#print axioms CnLaw.Semantics.PensionDeadline.deadline_iff
#print axioms CnLaw.Semantics.PensionDeadline.twentieth
#print axioms CnLaw.Semantics.PensionDeadline.twenty_first
#print axioms CnLaw.Semantics.PensionDeadline.examples

-- Foreign worker registration, Articles 3–4 and 9.
#print axioms CnLaw.Generated.foreign_worker_insurance_numbering_ok
#print axioms CnLaw.Generated.foreign_worker_insurance_increasing_ok
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.domestic_hire
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.dispatch
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.pending_iff
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.exemption
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.timely_iff
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.late_iff
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.same_day
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.deadline
#print axioms CnLaw.Semantics.ForeignWorkerRegistration.representative_office_boundary

-- 工伤保险条例第37条第（一）项、第64条第2款
#print axioms CnLaw.Generated.work_injury_regulation_article_37_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_37_increasing_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_64_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_64_increasing_ok
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.source_paths
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.pending_iff
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.assessed
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.floor_grant
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.middle_grant
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.capped_grant
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.wage_monotone
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.month_schedule
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.grade_strict
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.one_fen
#print axioms CnLaw.Semantics.WorkInjuryDisabilityGrant.acceptance

-- Interim Provisions on Wage Payment, Article 16.
#print axioms CnLaw.Generated.wage_payment_numbering_ok
#print axioms CnLaw.Generated.wage_payment_increasing_ok
#print axioms CnLaw.Semantics.WageLossDeduction.pending_iff
#print axioms CnLaw.Semantics.WageLossDeduction.assessed
#print axioms CnLaw.Semantics.WageLossDeduction.within_cap_iff
#print axioms CnLaw.Semantics.WageLossDeduction.one_fen_over
#print axioms CnLaw.Semantics.WageLossDeduction.zero_iff
#print axioms CnLaw.Semantics.WageLossDeduction.one_fen_room
#print axioms CnLaw.Semantics.WageLossDeduction.payment_spec
#print axioms CnLaw.Semantics.WageLossDeduction.wage_3000

-- 《集体合同规定》第 36 条第 2 款
#print axioms CnLaw.Semantics.CollectiveContractVote.review_iff
#print axioms CnLaw.Semantics.CollectiveContractVote.passes_iff
#print axioms CnLaw.Semantics.CollectiveContractVote.fails_iff
#print axioms CnLaw.Semantics.CollectiveContractVote.present_majority_insufficient
#print axioms CnLaw.Semantics.CollectiveContractVote.exact_thresholds
#print axioms CnLaw.Semantics.CollectiveContractVote.below_quorum
#print axioms CnLaw.Semantics.CollectiveContractVote.ninety_voters

-- 《社会保险经办条例》第26条
#print axioms CnLaw.Semantics.PensionVerification.delegation_iff
#print axioms CnLaw.Semantics.PensionVerification.delegation_pending_iff
#print axioms CnLaw.Semantics.PensionVerification.investigation_iff
#print axioms CnLaw.Semantics.PensionVerification.investigation_pending_iff
#print axioms CnLaw.Semantics.PensionVerification.stop_iff
#print axioms CnLaw.Semantics.PensionVerification.stop_pending_iff
#print axioms CnLaw.Semantics.PensionVerification.suspicion_pending
#print axioms CnLaw.Semantics.PensionVerification.failed_self_service

-- 财税〔2018〕164号第四部分第一段：退休年金定期领取。
#print axioms CnLaw.Generated.iit_transition_notice_increasing_ok
#print axioms CnLaw.Generated.iit_transition_notice_numbering_ok
#print axioms CnLaw.Semantics.RetirementAnnuity.pending_iff
#print axioms CnLaw.Semantics.RetirementAnnuity.outside
#print axioms CnLaw.Semantics.RetirementAnnuity.separate_full
#print axioms CnLaw.Semantics.RetirementAnnuity.annual_table
#print axioms CnLaw.Semantics.RetirementAnnuity.quarterly_exact
#print axioms CnLaw.Semantics.RetirementAnnuity.quarterly_months
#print axioms CnLaw.Semantics.RetirementAnnuity.quarterly_comparison
#print axioms CnLaw.Semantics.RetirementAnnuity.first_band
#print axioms CnLaw.Semantics.RetirementAnnuity.zero_and_one
#print axioms CnLaw.Semantics.RetirementAnnuity.quarter_boundary
#print axioms CnLaw.Semantics.RetirementAnnuity.enterprise_9000

-- Interim Provisions on Wage Payment, Article 7 (payment date).
#print axioms CnLaw.Semantics.WagePayday.due_iff
#print axioms CnLaw.Semantics.WagePayday.pending_iff
#print axioms CnLaw.Semantics.WagePayday.agreed_workday
#print axioms CnLaw.Semantics.WagePayday.advance
#print axioms CnLaw.Semantics.WagePayday.zero_date
#print axioms CnLaw.Semantics.WagePayday.missing_day
#print axioms CnLaw.Semantics.WagePayday.sunday_payday
#print axioms CnLaw.Semantics.MaternityDeadline.manual_limit
#print axioms CnLaw.Semantics.MaternityDeadline.allowance_limit
#print axioms CnLaw.Semantics.MaternityDeadline.direct_excluded
#print axioms CnLaw.Semantics.MaternityDeadline.manual_unknown
#print axioms CnLaw.Semantics.MaternityDeadline.allowance_unknown
#print axioms CnLaw.Semantics.MaternityDeadline.boundary
#print axioms CnLaw.Semantics.MaternityDeadline.zero
#print axioms CnLaw.Semantics.MaternityDeadline.intervals
#print axioms CnLaw.Semantics.MaternityDeadline.eleventh_workday

-- Shenzhen Regulations on Payment of Employee Wages, Article 14(2).
#print axioms CnLaw.Semantics.ShenzhenBonus.source_location
#print axioms CnLaw.Semantics.ShenzhenBonus.scope_iff
#print axioms CnLaw.Semantics.ShenzhenBonus.outside
#print axioms CnLaw.Semantics.ShenzhenBonus.individual_first
#print axioms CnLaw.Semantics.ShenzhenBonus.collective_next
#print axioms CnLaw.Semantics.ShenzhenBonus.lawful_rules_next
#print axioms CnLaw.Semantics.ShenzhenBonus.prorate_none_iff
#print axioms CnLaw.Semantics.ShenzhenBonus.missing_time
#print axioms CnLaw.Semantics.ShenzhenBonus.assess_none_iff
#print axioms CnLaw.Semantics.ShenzhenBonus.actual_time_iff
#print axioms CnLaw.Semantics.ShenzhenBonus.zero_work
#print axioms CnLaw.Semantics.ShenzhenBonus.zero_base
#print axioms CnLaw.Semantics.ShenzhenBonus.full_work
#print axioms CnLaw.Semantics.ShenzhenBonus.half_work
#print axioms CnLaw.Semantics.ShenzhenBonus.half_fen
#print axioms CnLaw.Semantics.ShenzhenBonus.annual_example
-- Social Insurance Administration, Article 55.
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.source_exists
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.no_result_iff
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.established_result
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.fine_iff
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.fine_boundaries
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.service_routes
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.suspension_iff
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.revocation_iff
#print axioms CnLaw.Semantics.SocialInsuranceFundFraud.other_provider_example

-- 深圳市员工工资支付条例第 23 条
#print axioms CnLaw.Semantics.ShenzhenSickPay.none_iff
#print axioms CnLaw.Semantics.ShenzhenSickPay.some_iff
#print axioms CnLaw.Semantics.ShenzhenSickPay.meets_iff
#print axioms CnLaw.Semantics.ShenzhenSickPay.one_fen_short
#print axioms CnLaw.Semantics.ShenzhenSickPay.minimum_controls
#print axioms CnLaw.Semantics.ShenzhenSickPay.normal_controls
#print axioms CnLaw.Semantics.ShenzhenSickPay.equal_bases
#print axioms CnLaw.Semantics.ShenzhenSickPay.tie
-- 《社会保险经办条例》第24条及第3款证书与期限
#print axioms CnLaw.Generated.social_insurance_administration_article_24_numbering_ok
#print axioms CnLaw.Generated.social_insurance_administration_article_24_increasing_ok
#print axioms CnLaw.Semantics.TrainingSubsidy.missing_iff
#print axioms CnLaw.Semantics.TrainingSubsidy.verified_iff
#print axioms CnLaw.Semantics.TrainingSubsidy.verified_implies_supplied
#print axioms CnLaw.Semantics.TrainingSubsidy.skill_suffices
#print axioms CnLaw.Semantics.TrainingSubsidy.qualification_suffices
#print axioms CnLaw.Semantics.TrainingSubsidy.interchangeable
#print axioms CnLaw.Semantics.TrainingSubsidy.not_started_iff
#print axioms CnLaw.Semantics.TrainingSubsidy.completed_iff
#print axioms CnLaw.Semantics.TrainingSubsidy.pending_iff
#print axioms CnLaw.Semantics.TrainingSubsidy.verifiedAndTimely_iff
#print axioms CnLaw.Semantics.TrainingSubsidy.boundary

#print axioms CnLaw.Generated.medical_security_fund_regulation_numbering_ok
#print axioms CnLaw.Generated.medical_security_fund_regulation_increasing_ok
#print axioms CnLaw.Semantics.MedicalFundConsent.requiresConsent_iff
#print axioms CnLaw.Semantics.MedicalFundConsent.itemSix_iff
#print axioms CnLaw.Semantics.MedicalFundConsent.anyConsent_excludes
#print axioms CnLaw.Semantics.MedicalFundConsent.special_excludes
#print axioms CnLaw.Semantics.MedicalFundConsent.paymentOutsideScope_iff
#print axioms CnLaw.Semantics.MedicalFundConsent.fee_irrelevant
#print axioms CnLaw.Semantics.MedicalFundConsent.outpatient_boundary
-- Medical security fund regulation, Article 17(1)–(2)
#print axioms CnLaw.Semantics.MedicalProxyPurchase.credentialDuties_iff
#print axioms CnLaw.Semantics.MedicalProxyPurchase.complete_iff
#print axioms CnLaw.Semantics.MedicalProxyPurchase.missing_iff
#print axioms CnLaw.Semantics.MedicalProxyPurchase.scope_iff
#print axioms CnLaw.Semantics.MedicalProxyPurchase.supply_agent

-- 《事业单位人事管理条例》第12、13条
#print axioms CnLaw.Generated.public_institution_personnel_numbering_ok
#print axioms CnLaw.Generated.public_institution_personnel_increasing_ok
#print axioms CnLaw.Semantics.InstitutionProbation.invalid_iff
#print axioms CnLaw.Semantics.InstitutionProbation.below_general_iff
#print axioms CnLaw.Semantics.InstitutionProbation.term_only_iff
#print axioms CnLaw.Semantics.InstitutionProbation.probation_iff
#print axioms CnLaw.Semantics.InstitutionProbation.prior_employment
#print axioms CnLaw.Semantics.InstitutionProbation.crossing_iff

-- 沪府规〔2023〕18号第十八条
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.application_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.noTransfer_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.outside_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.effect_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.noEffect_iff
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.receiving_blocks
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.zero_and_one_fen
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.migration_example
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.version_endpoints
#print axioms CnLaw.Semantics.ShanghaiResidentPensionTransfer.corpus_endpoints
#print axioms CnLaw.Generated.public_institution_personnel_article_14_numbering_ok
#print axioms CnLaw.Generated.public_institution_personnel_article_14_increasing_ok
#print axioms CnLaw.Semantics.PublicInstitutionRetirement.outside_iff
#print axioms CnLaw.Semantics.PublicInstitutionRetirement.required_iff
#print axioms CnLaw.Semantics.PublicInstitutionRetirement.not_triggered_iff
#print axioms CnLaw.Semantics.PublicInstitutionRetirement.ten_years_remaining
#print axioms CnLaw.Semantics.PublicInstitutionRetirement.short_service
#print axioms CnLaw.Semantics.PublicInstitutionRetirement.no_request
#print axioms CnLaw.Semantics.PublicInstitutionRetirement.ten_years_service
#print axioms CnLaw.Semantics.WageGuarantee.invalid_issue_iff
#print axioms CnLaw.Semantics.WageGuarantee.excluded_iff
#print axioms CnLaw.Semantics.WageGuarantee.cash_iff
#print axioms CnLaw.Semantics.WageGuarantee.cash_missing
#print axioms CnLaw.Semantics.WageGuarantee.bank_iff
#print axioms CnLaw.Semantics.WageGuarantee.bank_missing
#print axioms CnLaw.Semantics.WageGuarantee.opened_only
#print axioms CnLaw.Semantics.WageGuarantee.superseded_iff
#print axioms CnLaw.Semantics.WageGuarantee.no_opening
#print axioms CnLaw.Semantics.WageGuarantee.residual_fails

-- Construction wage deposits, Arts. 12–13
#print axioms CnLaw.Semantics.WageGuarantee.relief_none_iff
#print axioms CnLaw.Semantics.WageGuarantee.relief_limit_iff
#print axioms CnLaw.Semantics.WageGuarantee.exemption_iff
#print axioms CnLaw.Semantics.WageGuarantee.neither_no_relief
#print axioms CnLaw.Semantics.WageGuarantee.two_years
#print axioms CnLaw.Semantics.WageGuarantee.three_years
#print axioms CnLaw.Semantics.WageGuarantee.increase_none_iff
#print axioms CnLaw.Semantics.WageGuarantee.increase_half_iff
#print axioms CnLaw.Semantics.WageGuarantee.increase_double_iff
#print axioms CnLaw.Semantics.WageGuarantee.zero_rejected
#print axioms CnLaw.Semantics.WageGuarantee.reduction_iff
#print axioms CnLaw.Semantics.WageGuarantee.half_increase_iff
#print axioms CnLaw.Semantics.WageGuarantee.double_iff
#print axioms CnLaw.Semantics.WageGuarantee.doubled_implies_half_increase
#print axioms CnLaw.Semantics.WageGuarantee.sharp_limits

-- 事业单位人事管理条例第十六条
#print axioms CnLaw.Generated.public_institution_article_16_numbering_ok
#print axioms CnLaw.Generated.public_institution_article_16_increasing_ok
#print axioms CnLaw.Semantics.InstitutionAssessment.withheld_iff
#print axioms CnLaw.Semantics.InstitutionAssessment.satisfied_iff
#print axioms CnLaw.Semantics.InstitutionAssessment.no_current_failure
#print axioms CnLaw.Semantics.InstitutionAssessment.single_failure
#print axioms CnLaw.Semantics.InstitutionAssessment.repeated_failure
#print axioms CnLaw.Semantics.InstitutionAssessment.no_writing
#print axioms CnLaw.Semantics.InstitutionAssessment.short_notice
#print axioms CnLaw.Semantics.InstitutionAssessment.notice_boundary

-- 《劳动保障监察条例》第十七条
#print axioms CnLaw.Generated.labor_inspection_regulation_article_17_numbering_ok
#print axioms CnLaw.Generated.labor_inspection_regulation_article_17_increasing_ok
#print axioms CnLaw.Semantics.LaborInspectionInvestigation.limit_bounds
#print axioms CnLaw.Semantics.LaborInspectionInvestigation.within_sixty
#print axioms CnLaw.Semantics.LaborInspectionInvestigation.extension_window
#print axioms CnLaw.Semantics.LaborInspectionInvestigation.beyond_ninety
#print axioms CnLaw.Semantics.LaborInspectionInvestigation.endpoints

-- MOHRSS Order No. 9, disability compensation (Arts. 2, 3 and 5).
#print axioms CnLaw.Generated.illegal_employment_compensation_numbering_ok
#print axioms CnLaw.Generated.illegal_employment_compensation_increasing_ok
#print axioms CnLaw.Semantics.IllegalEmploymentCompensation.source_paths
#print axioms CnLaw.Semantics.IllegalEmploymentCompensation.scope_iff
#print axioms CnLaw.Semantics.IllegalEmploymentCompensation.no_award_iff
#print axioms CnLaw.Semantics.IllegalEmploymentCompensation.grade_table
#print axioms CnLaw.Semantics.IllegalEmploymentCompensation.strict_drop
#print axioms CnLaw.Semantics.IllegalEmploymentCompensation.grade_eight_example

-- 《社会保险经办条例》第31条
#print axioms CnLaw.Generated.social_insurance_administration_article_31_numbering_ok
#print axioms CnLaw.Generated.social_insurance_administration_article_31_increasing_ok
#print axioms CnLaw.Semantics.SocialInsuranceProof.qualifies_iff
#print axioms CnLaw.Semantics.SocialInsuranceProof.excluded_iff
#print axioms CnLaw.Semantics.SocialInsuranceProof.supported_iff
#print axioms CnLaw.Semantics.SocialInsuranceProof.pending_iff
#print axioms CnLaw.Semantics.SocialInsuranceProof.unsupported_iff
#print axioms CnLaw.Semantics.SocialInsuranceProof.no_sources
#print axioms CnLaw.Semantics.SocialInsuranceProof.mem_flagged
#print axioms CnLaw.Semantics.SocialInsuranceProof.flagged_nil
#print axioms CnLaw.Semantics.SocialInsuranceProof.flagged_append
#print axioms CnLaw.Semantics.SocialInsuranceProof.mixed_requests

-- 基本养老保险基金投资管理办法第 29、44 条
#print axioms CnLaw.Semantics.PensionFundReserves.sources_valid
#print axioms CnLaw.Semantics.PensionFundReserves.manager_rate
#print axioms CnLaw.Semantics.PensionFundReserves.manager_zero_iff
#print axioms CnLaw.Semantics.PensionFundReserves.accrue_always
#print axioms CnLaw.Semantics.PensionFundReserves.accrue_zero_iff
#print axioms CnLaw.Semantics.PensionFundReserves.stop_iff
#print axioms CnLaw.Semantics.PensionFundReserves.denied_iff
#print axioms CnLaw.Semantics.PensionFundReserves.empty_balance
#print axioms CnLaw.Semantics.PensionFundReserves.first_eligible_fen
#print axioms CnLaw.Semantics.PensionFundReserves.independent_at_threshold
#print axioms CnLaw.Semantics.PensionFundReserves.one_fen
#print axioms CnLaw.Semantics.PensionFundReserves.acceptance
-- 《工伤保险条例》第25条
#print axioms CnLaw.Generated.work_injury_regulation_article_25_numbering_ok
#print axioms CnLaw.Generated.work_injury_regulation_article_25_increasing_ok
#print axioms CnLaw.Semantics.WorkInjuryAssessment.source_paragraphs
#print axioms CnLaw.Semantics.WorkInjuryAssessment.panel_pass_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.panel_fail_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.panel_pending_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.extension_pass_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.extension_fail_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.missing_period
#print axioms CnLaw.Semantics.WorkInjuryAssessment.ordinary
#print axioms CnLaw.Semantics.WorkInjuryAssessment.extension_window
#print axioms CnLaw.Semantics.WorkInjuryAssessment.overdue
#print axioms CnLaw.Semantics.WorkInjuryAssessment.pending_iff
#print axioms CnLaw.Semantics.WorkInjuryAssessment.four_on_day_55

-- 社会保险法第63条第2、3款
#print axioms CnLaw.Semantics.SocialInsuranceArrears.sources_valid
#print axioms CnLaw.Semantics.SocialInsuranceArrears.security_iff
#print axioms CnLaw.Semantics.SocialInsuranceArrears.court_iff
#print axioms CnLaw.Semantics.SocialInsuranceArrears.unknown_balance_iff
#print axioms CnLaw.Semantics.SocialInsuranceArrears.unknown_security_iff
#print axioms CnLaw.Semantics.SocialInsuranceArrears.paid_in_full
#print axioms CnLaw.Semantics.SocialInsuranceArrears.secured_blocks_court
#print axioms CnLaw.Semantics.SocialInsuranceArrears.balance_boundary

-- 《民法典》违约损失赔偿的可预见性上限（额度参数化取低结构，第 584 条）
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_foreseeability_standard_iff
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_foreseeability_standard_concrete
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_award_amount_eq_min
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_cap_iff
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_award_le_actual
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_award_le_foreseeable
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_award_monotone_in_actual
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_award_monotone_in_cap
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_boundary_identity
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_cap_cliff_concrete
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_cap_none_no_award
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_lost_profit_included
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_lost_profit_none_base_direct
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_lost_profit_raises_base
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_base_includes_direct
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_total_award_none_iff_cap_none
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_total_award_some_iff
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_total_award_le_base
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_total_award_le_cap
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_total_award_concrete
#print axioms CnLaw.Semantics.UnforeseeableDamagesCap.art584_total_award_none_concrete

-- 《民法典》第 186 条责任竞合：受损害方择一请求违约责任或侵权责任、一择即定
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_concurrency_cliffs_concrete
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_concurrency_iff
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_any_element_missing_bars
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_elected_state_cliffs_concrete
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_election_partition
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_election_mutually_exclusive
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_undecided_open
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_none_not_false
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_no_concurrency_no_path
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_election_effect_on_iff
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_pending_election_open
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_election_arrival_cliffs_concrete
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_no_second_election
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_first_invalid_second_governs
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_post_election_change_blocked_concrete
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_remedy_single_path_concrete
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_no_double_recovery
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_total_chosen_le_one
#print axioms CnLaw.Semantics.VictimChoiceElection.art186_chosen_sum_invariant

-- 《民法典》合同编通则不可抗力免责（第 590 条）
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_gates_ok_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_impact_bps_ne_zero
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_exemption_bps_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_exemption_bps_le
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_exemption_bps_zero_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_delay_bars_exemption
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_exemption_pos_no_delay
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_notice_proof_gate
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_special_law_bars
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_has_force_majeure_day_some_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_no_force_majeure_day_bars
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_timely_notice_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_timely_proof_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_no_notice_day_not_timely
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_no_proof_deadline_not_timely
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_tier_full_iff_bps
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_tier_none_iff_bps
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_full_exemption_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_partial_tier_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_no_exemption_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_rate_conserved
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_amount_none_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_residual_none_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_liability_none_not_zero
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_residual_zero_key
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_amount_conserved
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_residual_zero_iff_full
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_full_exemption_amount_iff
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_tiers_concrete
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_partial_amount_concrete
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_delay_two_states_concrete
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_delay_cliff_concrete
#print axioms CnLaw.Semantics.ForceMajeureExemption.art590_notice_proof_cliff_concrete

-- 《民法典》总则编自愿紧急救助免责（第 184 条）
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_rescue_characterization_iff
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_immunity_iff
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_any_element_missing_bars
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_gross_negligence_irrelevant
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_gross_negligence_no_exception
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_exemption_full_iff
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_exemption_zero_iff
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_exemption_le_full
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_rate_conserved
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_liability_some_zero_iff
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_liability_zero_iff
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_no_immunity_liability_none
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_exempt_amount_some_iff
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_exempt_none_iff
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_damage_none_exempt_none
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_damage_none_not_zero
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_amount_conserved
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_residual_zero_iff_full
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_residual_full_iff_no_immunity
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_immunity_cliffs_concrete
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_emergency_two_states_concrete
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_gross_negligence_two_states_concrete
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_amount_cliff_concrete
#print axioms CnLaw.Semantics.GoodSamaritanImmunity.art184_damage_none_concrete

-- 《民法典》第 194 条诉讼时效中止门槛与满六个月宽限
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_within_last_six_months_iff
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_threshold_cliffs_concrete
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_grace_cliff_concrete
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_no_obstacle_no_suspension
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_obstacle_before_window_no_suspension
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_no_suspension_expiry_unchanged
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_expiry_after_clearing
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_not_cleared_expiry_none
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_suspension_window_conserved
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_extension_not_earlier
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_effective_expiry_consistency
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_suspension_active_iff
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_status_trichotomy
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_status_mutex
#print axioms CnLaw.Semantics.PrescriptionSuspensionWindow.art194_status_consistency

-- 《民法典》总则编不适用诉讼时效的四类请求权清单与时效期间约定无效（第 196、197 条）
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_category_sizes_conserved
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_injunction_like_always_exempt
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_support_always_exempt
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_property_return_iff
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_property_return_cliff_concrete
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_unregistered_movable_not_exempt
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_other_statutory_iff
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_other_statutory_no_basis_not_exempt
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_exemption_iff
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_exemption_decision_concrete
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_agreement_iff
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_extension_invalid
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_shortening_invalid
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_extension_shortening_cliff_concrete
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_effective_period_conserved
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_effective_period_invariant
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_agreement_exhaustive
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_advance_waiver_iff
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art197_advance_waiver_concrete
#print axioms CnLaw.Semantics.PrescriptionEnumLists.art196_exempt_independent_of_period_agreement

-- 《民法典》第190/191条诉讼时效特殊起算点：法定代理终止之日与年满十八周岁之日（第190条、第191条）
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_start_none_iff
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_start_some_iff
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_start_cliffs_concrete
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_deadline_determined_by_termination
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_correct_anchor_not_earlier_than_harm
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_termination_cliff_concrete
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_harm_anchor_wrong_concrete
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_unstarted_none_iff
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_unstarted_not_extinguished
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_status_consistency
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art190_window_length_conserved
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_start_iff
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_start_none_iff
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_start_cliffs_concrete
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_deadline_determined_by_birthday
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_correct_anchor_not_earlier_than_harm
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_birthday_cliff_concrete
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_harm_anchor_wrong_concrete
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_inapplicable_none_iff
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_status_consistency
#print axioms CnLaw.Semantics.PrescriptionSpecialStart.art191_window_length_conserved

-- 《民法典》总则编期间计算章第202条对应日/月末日规则与第203条法定休假日顺延、业务时间截止（语料 corpus/civil_code_general.md）
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_corresponding_day_cliff_concrete
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_leap_day_cliff_concrete
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art203_holiday_shift_cliff_concrete
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_203_pipeline_cliff_concrete
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_corresponding_day_iff
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_no_clamp_when_corresponding_exists
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_clamp_when_no_corresponding_day
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_month_arithmetic
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_years_months_combined
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art203_holiday_shift_iff
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art203_no_holiday_no_shift
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_203_consistency
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_203_pipeline_no_holiday
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art202_203_pipeline_holiday
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art203_cutoff_none_midnight
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art203_cutoff_some_business
#print axioms CnLaw.Semantics.PeriodEndDayAdjust.art203_cutoff_within_day

-- 《民法典》合同编房屋承租人优先购买权、拍卖五日前通知与侵害赔偿（第 726–728 条）
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_coowner_excludes_preemption
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_close_relative_excludes_preemption
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_non_house_excludes_preemption
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_preemption_iff
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_no_notice_never_waived
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_no_reply_after_notice_waived
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_reply_window_iff
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_notified_exercise_waiver_partition
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art726_fifteen_day_window_concrete
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art727_no_notice_untimely
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art727_timely_notice_iff
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art727_unattended_timely_waived
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art727_attended_never_waived
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art727_five_day_auction_concrete
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art728_damages_iff
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art728_third_party_sale_validity_invariant
#print axioms CnLaw.Semantics.FirstPurchaseRightLease.art728_infringement_concrete

-- 《民法典》合同编承租人欠租催告、合理期限与租赁合同解除权（第 722 条）
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_rent_payment_conserved
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_full_timely_payment_no_default
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_unpaid_none_is_default
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_just_cause_blocks_demand
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_just_cause_blocks_termination
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_no_demand_blocks_termination
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_no_grace_blocks_termination
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_zero_grace_blocks_termination
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_termination_implies_demand
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_grace_window_iff
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_cured_in_grace_blocks_termination
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_unpaid_after_demand_allows_termination
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_post_demand_partition
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_grace_window_concrete
#print axioms CnLaw.Semantics.RentArrearsTermination.art722_just_cause_and_no_demand_concrete

-- 《民法典》合同编借款合同成立时点、禁止高利放贷与利息三重结构（第 679、680 条）
#print axioms CnLaw.Semantics.LoanInterestStructure.art679_natural_unfunded_not_formed
#print axioms CnLaw.Semantics.LoanInterestStructure.art679_natural_formed_at_disbursement
#print axioms CnLaw.Semantics.LoanInterestStructure.art679_natural_no_agreement_not_formed
#print axioms CnLaw.Semantics.LoanInterestStructure.art679_non_natural_formed_at_agreement
#print axioms CnLaw.Semantics.LoanInterestStructure.art679_formation_concrete
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_none_agreed_always_zero
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_unclear_natural_zero
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_unclear_non_natural_external
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_supplement_overrides_unclear
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_cap_none_unknown
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_rate_compliant_iff
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_usury_rejected
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_rate_split_conserved
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_zero_interest_repayment_conserved
#print axioms CnLaw.Semantics.LoanInterestStructure.art680_interest_structure_concrete

-- 《民法典》合同编委托合同任意解除权与无偿/有偿损害赔偿范围（第 933 条）
#print axioms CnLaw.Semantics.MandateTermination.art933_both_parties_can_terminate_at_will
#print axioms CnLaw.Semantics.MandateTermination.art933_party_symmetry
#print axioms CnLaw.Semantics.MandateTermination.art933_non_attributable_exempts_all
#print axioms CnLaw.Semantics.MandateTermination.art933_gratuitous_proper_timing_no_damages
#print axioms CnLaw.Semantics.MandateTermination.art933_gratuitous_improper_timing_direct_only
#print axioms CnLaw.Semantics.MandateTermination.art933_gratuitous_never_pays_expectation
#print axioms CnLaw.Semantics.MandateTermination.art933_paid_compensates_direct_and_expectation
#print axioms CnLaw.Semantics.MandateTermination.art933_paid_independent_of_improper_timing
#print axioms CnLaw.Semantics.MandateTermination.art933_none_direct_loss_zero
#print axioms CnLaw.Semantics.MandateTermination.art933_none_expectation_paid_direct_only
#print axioms CnLaw.Semantics.MandateTermination.art933_both_none_zero_damages
#print axioms CnLaw.Semantics.MandateTermination.art933_loss_allocation_conserved
#print axioms CnLaw.Semantics.MandateTermination.art933_paid_ge_gratuitous
#print axioms CnLaw.Semantics.MandateTermination.art933_paid_vs_gratuitous_gap
#print axioms CnLaw.Semantics.MandateTermination.art933_gratuitous_timing_concrete
#print axioms CnLaw.Semantics.MandateTermination.art933_paid_vs_gratuitous_concrete

-- 《民法典》合同编业主共同决定解聘物业服务人提前六十日通知、赔偿与退出移交（第 946、949 条）
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_default_notice_days_none
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_contractual_notice_days_override
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_no_written_notice_fails
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_without_joint_decision_fails
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_termination_iff
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_non_attributable_exempts_owners
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_attributable_owners_compensate
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_none_provider_loss_zero
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art949_breach_bars_post_termination_fee
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art949_breach_triggers_owner_damages
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art949_compliant_handover_no_breach_damages
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_provider_loss_conserved
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art949_post_fee_conserved
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_sixty_day_notice_concrete
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_contractual_override_concrete
#print axioms CnLaw.Semantics.CoOwnerTerminatePropertyMgmt.art946_949_compensation_and_handover_concrete

-- 《民法典》合同编中介合同绕开中介人直接订立合同支付报酬（第 965 条）
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_trigger_iff
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_trading_opportunity_suffices
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_intermediary_service_suffices
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_no_accepted_service_not_triggered
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_neither_contribution_not_triggered
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_no_bypass_not_triggered
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_no_direct_contract_not_triggered
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_not_triggered_payable_none
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_agreed_fee_takes_precedence
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_fallback_to_reasonable_fee_when_agreed_none
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_both_fees_none_returns_none
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_remuneration_allocation_conserved
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_trigger_exhaustive
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_elements_concrete
#print axioms CnLaw.Semantics.BrokerJumpClause.art965_fee_resolution_concrete

-- 《民法典》婚姻家庭编隐瞒重大疾病可撤销婚姻与一年除斥期间（第 1053 条、第 201 条第 1 款）
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_ground_iff
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_no_illness_no_ground
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_disclosed_no_ground
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_knowDay_none_not_started
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_requestDay_none_not_requested
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_art201_know_day_excluded
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_art201_next_day_included
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_last_day_included
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_after_expiry_excluded
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_window_span_conserved
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_temporal_partition_conserved
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_status_valid_iff_can_annul
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_status_expired_iff
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_start_and_end_concrete
#print axioms CnLaw.Semantics.ConcealedIllnessMarriage.art1053_ground_and_none_concrete

-- 《民法典》婚姻家庭编离婚后子女抚养年龄分期原则与父母子女关系不变量（第 1084 条）
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_relation_invariant_under_divorce_and_custodian
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_age_tier_partition_conserved
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_under_two_iff
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_two_to_seven_iff
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_eight_or_older_iff
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_age_none_unknown
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_mother_principle_iff
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_court_best_interest_iff
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_respect_wish_iff
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_mother_principle_and_wish_disjoint
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_resolve_under_two
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_resolve_two_to_seven_no_agreement
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_resolve_eight_or_older_no_agreement
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_age_one_vs_two_concrete
#print axioms CnLaw.Semantics.CustodyAgePrinciples.art1084_age_seven_vs_eight_and_none_concrete

-- 《婚姻家庭编解释（一）》第 29 条父母为子女购房出资归属与份额守恒（衔接民法典第 1062、1063 条）
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_pre_marriage_default_personal
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_pre_marriage_explicit_both_joint
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_pre_marriage_ignores_post_agreement
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_post_marriage_clear_agreement_personal
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_post_marriage_clear_agreement_joint
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_post_marriage_clear_agreement_other
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_post_marriage_no_or_unclear_agreement_default_joint
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_post_marriage_no_or_unclear_agreement_art1063_3_personal
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_post_marriage_clear_agreement_overrides_default
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_attribution_exhaustive
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_allocated_shares_conserved
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_contribution_none_returns_none
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_personal_share_full_amount
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_joint_share_even_exact_half
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_pre_marriage_two_states_concrete
#print axioms CnLaw.Semantics.ParentalHomePurchase.art29_post_marriage_agreement_and_default_concrete

-- 《婚姻家庭编解释（一）》第 78 条婚前按揭婚后共同还贷补偿与分额守恒（衔接民法典第 1087 条第 1 款）
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_prerequisites_iff
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_missing_prerequisite_not_applicable
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_agreement_first
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_no_agreement_to_registered_party
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_outcome_exhaustive
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_compensation_retained_conserved
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_compensation_double_bounds
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_compensation_even_exact_double
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_compensation_monotone
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_option_conservation
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_joint_repay_none_no_comp
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_appreciation_none_no_comp
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_remaining_loan_none_no_debt
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_agreement_or_inapplicable_no_court_comp
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_compensation_and_debt_concrete
#print axioms CnLaw.Semantics.MortgageRepayCompensation.art78_prerequisites_and_none_concrete

-- 《婚姻家庭编解释（一）》第 49 条子女抚养费 20%–30% 及 50% 上限比例标准与月收入守恒
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_single_child_range_iff
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_multi_child_cap_iff
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_single_child_within_multi_cap
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_income_split_conserved
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_payer_retains_at_least_half
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_zero_children_not_applicable
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_income_none_undetermined
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_proposed_none_undetermined
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_special_circumstance_allows_adjustment
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_nonfixed_same_ratio_as_fixed
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_single_child_exact_endpoints
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_multi_child_exact_cap
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_single_child_above_30_exceeds
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_multi_child_above_50_exceeds
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_single_child_boundaries_concrete
#print axioms CnLaw.Semantics.ChildSupportRatio.art49_multi_child_nonfixed_and_none_concrete

-- 《民法典》婚姻家庭编离婚损害赔偿五项法定情形与无过错方要件（第 1091 条）
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_five_grounds_conserved
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_ground_item_injective
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_ground_partition_conserved
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_has_ground_iff_count_pos
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_no_ground_bars_claim
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_each_single_ground_sufficient
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_divorce_causation_required
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_claimant_fault_bars_claim
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_claim_right_iff
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_claim_exhaustive
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_unspecified_amount_preserved_none
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_barred_claim_yields_none
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_valid_claim_preserves_amount
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_five_grounds_and_none_concrete
#print axioms CnLaw.Semantics.DivorceDamagesList.art1091_causation_and_nofault_concrete

-- 《民法典》婚姻家庭编侵占夫妻共同财产分割惩罚与离婚后再次分割（第 1092 条）
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_six_misconducts_conserved
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_misconduct_index_injective
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_misconduct_partition_conserved
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_has_misconduct_iff_count_pos
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_division_fen_conserved
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_fault_share_le_half
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_no_misconduct_equal_baseline
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_zero_share_gives_all_to_innocent
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_reduced_share_strictly_less_than_half
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_redivision_none_discovery_bars_suit
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_redivision_not_after_divorce_bars_suit
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_redivision_no_misconduct_bars_suit
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_redivision_iff
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_division_penalty_concrete
#print axioms CnLaw.Semantics.HiddenCommonPropertyPenalty.art1092_post_divorce_redivision_concrete

-- 《民法典》继承编遗嘱必留份构成要件、份额守恒与合规核验（第 1141 条）
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_beneficiary_iff
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_non_heir_excluded
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_work_capacity_excludes
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_livelihood_source_excludes
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_beneficiary_exhaustive
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_estate_fen_conserved
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_reserved_le_net_estate
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_non_beneficiary_zero_reserve
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_beneficiary_within_estate_exact
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_non_beneficiary_not_required
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_omitted_reservation_none_branch
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_none_distinct_from_some_zero
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_sufficient_reservation_compliant
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_insufficient_reservation_supplement_conserved
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_dual_condition_concrete
#print axioms CnLaw.Semantics.ReservedShareHeirs.art1141_reserve_amount_boundary_concrete

-- 《民法典》继承编遗产分割前夫妻共同财产与家庭共有财产先行析产（第 1153 条）
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_marital_none_default_half
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_marital_even_exact_half
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_marital_agreed_valid
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_marital_agreed_exceeds_none
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_marital_domain_iff
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_marital_fen_conserved
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_family_valid_split
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_family_exceeds_none
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_family_domain_iff
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_family_fen_conserved
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_family_all_others_zero_estate
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_pre_partition_precedes_distribution
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_combined_pool_conserved
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_combined_no_agreement_estate
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_marital_default_vs_agreed_concrete
#print axioms CnLaw.Semantics.EstatePartitionFirst.art1153_family_and_combined_concrete

-- 《民法典》侵权责任编监护人责任、被监护人财产先行支付与委托监护（第 1188、1189 条）
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_no_harm_no_liability
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_guardian_liable_iff_harm
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_guardian_liable_even_if_duty_fulfilled
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_mitigation_iff_harm_and_duty
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_payment_conservation
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_ward_paid_le_damage
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_ward_none_property_guardian_pays_all
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_ward_sufficient_property_zero_gap
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_ward_insufficient_property_guardian_gap
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_mitigated_cap_none_preserved
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1189_delegation_does_not_exempt_guardian
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1189_entrustee_liable_iff
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1189_entrustee_no_fault_not_liable
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1188_payment_and_mitigation_concrete
#print axioms CnLaw.Semantics.GuardianLiabilityStructure.art1189_delegation_fault_concrete

-- 《民法典》侵权责任编用人单位、劳务派遣、个人劳务与承揽侵权责任（第 1191、1192、1193 条）
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1191_employer_liable_iff
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1191_employer_recovery_iff
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1191_slight_fault_bars_recovery
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1191_recovery_ceiling_none_preserved
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1191_dispatch_liability_allocation
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1191_dispatch_agency_no_fault_exempt
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1192_recipient_liable_and_recovery_iff
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1192_self_harm_split_conserved
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1192_third_party_dual_claim_and_recovery
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1192_third_party_recovery_none_preserved
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1193_ordering_party_default_exempt
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1193_ordering_party_liable_iff
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1193_fault_partition_conserved
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1193_each_fault_sufficient
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1191_1192_employer_and_service_concrete
#print axioms CnLaw.Semantics.EmployerLiabilityMatrix.art1193_contracting_fault_concrete

-- 《民法典》侵权责任编网络侵权通知、反通知期限闭环与连带责任（第 1195、1196、1197 条及第 201 条第 1 款）
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1195_valid_notice_iff
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1195_timely_measures_exempts_expansion_joint
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1195_untimely_measures_expansion_joint_iff
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1195_damage_conservation
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1195_expanded_none_preserved
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1195_wrongful_notice_liable_iff
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1197_full_joint_liability_iff
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1196_valid_counter_notice_iff
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1196_art201_window_excludes_forward_day
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1196_art201_window_start_and_end_in
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1196_window_length_conserved
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1196_none_complaint_after_window_terminates
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1196_timely_complaint_blocks_termination
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1196_within_window_not_yet_terminate
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1195_1197_damage_and_notice_concrete
#print axioms CnLaw.Semantics.OnlineInfringeNoticeLoop.art1196_fifteen_day_window_concrete

-- 《民法典》侵权责任编教育机构双轨归责、第三人侵权补充责任与追偿权（第 1199–1201 条）
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1199_no_capacity_proved_fulfilled_exempt
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1199_no_capacity_unproved_liable
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1199_no_capacity_breached_liable
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1200_limited_capacity_breached_liable
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1200_limited_capacity_unproved_exempt
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1199_art1200_unproved_dual_track_divergence
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1199_art1200_outside_period_not_governed
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1201_third_party_always_direct_liable
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1201_school_supplementary_iff_breach
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1201_recourse_iff_paid_supplementary
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1201_payment_waterfall_conserved
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1201_supplementary_bounded_by_gap_and_cap
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1201_recourse_equals_supplementary_paid
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1201_unspecified_total_or_cap_none
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1199_art1200_dual_track_concrete
#print axioms CnLaw.Semantics.SchoolLiabilityDualTrack.art1201_third_party_supplementary_recourse_concrete

-- 《民法典》侵权责任编医疗机构过错推定与三类法定免责事由（第 1222 条、第 1224 条）
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1222_three_grounds_conserved
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1222_ground_partition_conserved
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1222_each_single_ground_presumes_fault
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_three_grounds_conserved
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_ground_partition_conserved
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_item2_emergency_exempt
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_item3_medical_level_exempt
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_item1_no_fault_exempt
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_item1_with_fault_corresponding_liability
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_no_immunity_with_fault_full_liability
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_no_immunity_no_fault_exempt
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_outcome_exhaustive
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_loss_allocation_conserved
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1224_unspecified_loss_preserved_none
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1222_art1224_immunity_boundaries_concrete
#print axioms CnLaw.Semantics.MedicalThreeImmunities.art1222_presumed_fault_and_none_concrete

-- ProductDefect
#print axioms CnLaw.Semantics.ProductDefect.source_paragraphs_live
#print axioms CnLaw.Semantics.ProductDefect.compensation_iff
#print axioms CnLaw.Semantics.ProductDefect.both_targets
#print axioms CnLaw.Semantics.ProductDefect.danger_only
#print axioms CnLaw.Semantics.ProductDefect.coexist
#print axioms CnLaw.Semantics.ProductDefect.before_payment
#print axioms CnLaw.Semantics.ProductDefect.producer_iff
#print axioms CnLaw.Semantics.ProductDefect.seller_iff
#print axioms CnLaw.Semantics.ProductDefect.third_party_iff
#print axioms CnLaw.Semantics.ProductDefect.payment_review
#print axioms CnLaw.Semantics.ProductDefect.duty_iff
#print axioms CnLaw.Semantics.ProductDefect.expanded_iff
#print axioms CnLaw.Semantics.ProductDefect.necessary_cost_iff
#print axioms CnLaw.Semantics.ProductDefect.prompt_recall
#print axioms CnLaw.Semantics.ProductDefect.recall_boundaries
#print axioms CnLaw.Semantics.ProductDefect.carrier_fault

-- 《民法典》侵权责任编环境污染与生态破坏举证责任倒置及第三人过错追偿权（第 1230 条、第 1233 条）
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_three_defenses_conserved
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_defense_partition_conserved
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_no_proof_full_liability
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_proved_no_causation_exempt
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_proved_statutory_exemption_exempt
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_proved_mitigation_only_mitigated
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_outcome_exhaustive
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_loss_allocation_conserved
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_unspecified_loss_preserved_none
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1233_third_party_fault_both_targets_claimable
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1233_tortfeasor_paid_recourse_exists
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1233_no_payment_no_recourse
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1233_recourse_and_remaining_conserved
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1233_unspecified_damage_or_payment_none
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1230_burden_inversion_concrete
#print axioms CnLaw.Semantics.EnvironmentalThreeImmunities.art1233_third_party_election_and_recourse_concrete

-- 《民法典》侵权责任编饲养动物致害三层归责体系与严格单调性（第 1245–1247 条）
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1247_three_tiers_conserved
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_general_proven_intent_or_gross_exempt_or_mitigated
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_general_unproven_or_no_fault_strict
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1246_safety_violation_proven_intent_mitigated_only
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1246_safety_violation_gross_negligence_no_relief
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1247_prohibited_dangerous_unconditional_strict
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1247_tier_monotonicity
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1247_strict_three_tier_separation_on_proven_intent
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1246_strict_separation_on_proven_gross
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1247_unproven_collapses_to_strict
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1247_loss_conservation
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1247_unspecified_loss_preserved_none
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1246_mitigated_only_preserves_positive_liability
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1247_prohibited_full_loss_payable
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1247_three_tiers_intent_concrete
#print axioms CnLaw.Semantics.AnimalLiabilityLadder.art1245_to_1247_gross_and_none_concrete

-- 《民法典》侵权责任编高空抛物与坠物三层责任分担、追偿权与金额守恒（第 1254 条）
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_three_layers_conserved
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_user_proved_non_involvement_exempt
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_user_count_partition_conserved
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_identified_tortfeasor_bears_full_loss
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_unidentified_no_direct_collection
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_manager_fulfilled_duty_no_liability
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_manager_failed_duty_bounded_by_loss
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_unidentified_fen_conserved
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_unidentified_with_liable_users_zero_uncovered
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_per_user_division_conserved
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_recourse_after_compensation_equals_paid
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_no_recourse_when_initially_identified
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_unspecified_loss_preserved_none
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_unspecified_manager_share_preserved_none
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_identified_vs_unidentified_concrete
#print axioms CnLaw.Semantics.HighAltitudeThrowingLayers.art1254_manager_safety_and_none_concrete

-- 《劳动法》延长工作时间法定上限（第 41 条）
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_statutory_caps_exact
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_daily_allowance_conserved
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_daily_excess_conserved
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_monthly_allowance_conserved
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_monthly_excess_conserved
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_missing_daily_pending
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_missing_monthly_pending
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_consultation_required
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_special_reason_requires_health
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_general_daily_over_one_hour_unlawful
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_special_daily_over_three_hours_unlawful
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_monthly_over_36_hours_unlawful
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_lawful_iff
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_general_daily_boundary_concrete
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_special_daily_boundary_concrete
#print axioms CnLaw.Semantics.OvertimeHoursCap.art41_monthly_and_none_concrete

-- 《民法典》婚姻家庭编离婚经济帮助构成要件、协议优先与财产守恒（第 1090 条）
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_duty_iff
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_not_divorcing_no_duty
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_no_hardship_no_duty
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_no_capacity_no_duty
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_dual_prerequisites_sufficient
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_duty_exhaustive
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_no_duty_path
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_agreement_precedence_path
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_court_fallback_path
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_no_duty_yields_none
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_unfixed_judgment_preserved_none
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_agreement_fixes_amount
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_court_fixes_amount
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_aid_le_disposable
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_fen_conserved
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_prerequisites_concrete
#print axioms CnLaw.Semantics.DivorceEconomicAid.art1090_agreement_vs_court_concrete

-- 《民法典》继承编继承人以外受扶养人或扶养较多者酌情分得遗产与总额守恒（第 1131 条）
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_eligibility_iff
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_heir_excluded
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_neither_branch_excluded
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_dependent_branch_sufficient
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_supporter_branch_sufficient
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_eligibility_exhaustive
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_classify_ineligible_iff
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_ineligible_yields_none
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_unfixed_allotment_preserved_none
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_eligible_preserves_within_estate
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_allotment_capped_by_estate
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_fen_conserved
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_ineligible_leaves_estate_intact
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_two_branches_concrete
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_exclusions_and_none_concrete
#print axioms CnLaw.Semantics.TestamentaryBequestDiscretion.art1131_cap_concrete

-- 《社会保险法》基本养老金累计缴费满十五年条件与不足十五年衔接路径（第 16 条）
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_fifteen_years_eq_180_months
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_shortfall_conserved
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_makeup_reaches_180_months
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_met_shortfall_zero
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_not_enrolled_bars_entitlement
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_under_retirement_age_defers
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_unspecified_months_pending
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_full_180_months_monthly_pension
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_under_180_months_shortfall_options
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_monthly_pension_iff
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_continue_paying_yields_monthly_pension
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_transfer_to_resident_not_employee_monthly
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_shortfall_paths_exhaustive
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_179_vs_180_months_concrete
#print axioms CnLaw.Semantics.PensionFifteenYearThreshold.art16_age_enrollment_and_none_concrete

-- 《民法典》继承编遗产管理人顺位、职责、过错责任与报酬守恒（第 1145–1149 条）
#print axioms CnLaw.Semantics.EstateAdministrator.art1145_executor_first
#print axioms CnLaw.Semantics.EstateAdministrator.art1145_heirs_elected_second
#print axioms CnLaw.Semantics.EstateAdministrator.art1145_joint_heirs_third
#print axioms CnLaw.Semantics.EstateAdministrator.art1145_public_agency_fourth
#print axioms CnLaw.Semantics.EstateAdministrator.art1145_roles_exhaustive
#print axioms CnLaw.Semantics.EstateAdministrator.art1146_dispute_enables_court_application
#print axioms CnLaw.Semantics.EstateAdministrator.art1147_six_duties_conserved
#print axioms CnLaw.Semantics.EstateAdministrator.art1147_duty_item_injective
#print axioms CnLaw.Semantics.EstateAdministrator.art1148_intent_with_harm_liable
#print axioms CnLaw.Semantics.EstateAdministrator.art1148_gross_negligence_with_harm_liable
#print axioms CnLaw.Semantics.EstateAdministrator.art1148_ordinary_negligence_not_liable
#print axioms CnLaw.Semantics.EstateAdministrator.art1148_no_harm_not_liable
#print axioms CnLaw.Semantics.EstateAdministrator.art1148_liability_iff
#print axioms CnLaw.Semantics.EstateAdministrator.art1149_unspecified_fee_preserved_none
#print axioms CnLaw.Semantics.EstateAdministrator.art1149_fee_within_estate_preserved
#print axioms CnLaw.Semantics.EstateAdministrator.art1149_remuneration_fen_conserved
#print axioms CnLaw.Semantics.EstateAdministrator.art1145_art1146_cascade_concrete
#print axioms CnLaw.Semantics.EstateAdministrator.art1148_art1149_liability_and_fee_concrete

-- 《民法典》侵权责任编精神损害赔偿双轨构成要件与数额守恒（第 1183 条）
#print axioms CnLaw.Semantics.MoralDamages.art1183_tracks_mutually_exclusive
#print axioms CnLaw.Semantics.MoralDamages.art1183_p1_ordinary_negligence_sufficient
#print axioms CnLaw.Semantics.MoralDamages.art1183_p1_any_fault_sufficient
#print axioms CnLaw.Semantics.MoralDamages.art1183_p2_intent_or_gross_negligence_eligible
#print axioms CnLaw.Semantics.MoralDamages.art1183_p2_ordinary_negligence_barred
#print axioms CnLaw.Semantics.MoralDamages.art1183_legal_person_barred
#print axioms CnLaw.Semantics.MoralDamages.art1183_ordinary_property_barred
#print axioms CnLaw.Semantics.MoralDamages.art1183_serious_distress_required
#print axioms CnLaw.Semantics.MoralDamages.art1183_claim_right_iff
#print axioms CnLaw.Semantics.MoralDamages.art1183_classify_sound
#print axioms CnLaw.Semantics.MoralDamages.art1183_unspecified_amount_preserved_none
#print axioms CnLaw.Semantics.MoralDamages.art1183_barred_claim_yields_none
#print axioms CnLaw.Semantics.MoralDamages.art1183_valid_claim_preserves_ceiling
#print axioms CnLaw.Semantics.MoralDamages.art1183_fen_conservation
#print axioms CnLaw.Semantics.MoralDamages.art1183_track1_and_legal_person_concrete
#print axioms CnLaw.Semantics.MoralDamages.art1183_track2_fault_boundary_concrete

-- 《民法典》人格权编新闻报道与舆论监督名誉权免责抗辩及合理核实义务六项因素（第 1025、1026 条）
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_three_exceptions_conserved
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_exception_item_injective
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1026_six_factors_conserved
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1026_factor_item_injective
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_exception_partition_conserved
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1026_factor_partition_conserved
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1026_all_factors_iff_count_six
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_public_interest_required
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_news_or_supervision_required
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_item1_fabrication_strips_immunity
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_item2_unverified_untrue_strips_immunity
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_item3_insult_strips_immunity
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_immunity_iff
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_unspecified_damages_preserved_none
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_immune_bars_damages_exposure
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1025_art1026_immunity_and_exceptions_concrete
#print axioms CnLaw.Semantics.ReputationNewsDefense.art1026_six_factors_concrete

-- 《民法典》合同编逾期承诺与承诺内容变更效力（第 486–489 条）
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art488_eight_substantial_items_conserved
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art488_item_number_injective
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art488_change_partition_conserved
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art488_has_substantial_iff_count_pos
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art486_missing_dispatch_returns_none
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art486_missing_arrival_returns_none
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art486_late_dispatch_default_new_offer
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art486_late_dispatch_cured_by_notice
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art486_normally_untimely_default_new_offer
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art487_external_delay_default_effective
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art487_external_delay_rejected_by_notice
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art488_each_substantial_item_yields_new_offer
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art489_non_substantial_effective_as_accepted
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art489_objection_or_prohibition_bars_effectiveness
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art486_art487_timing_concrete
#print axioms CnLaw.Semantics.AcceptanceLateChangeRules.art488_art489_content_change_concrete

-- 《民法典》合同编买卖合同标的物风险负担与交付转移（第 604–607 条）
#print axioms CnLaw.Semantics.RiskTransferDelivery.risk_loss_conservation
#print axioms CnLaw.Semantics.RiskTransferDelivery.risk_bearer_exclusive
#print axioms CnLaw.Semantics.RiskTransferDelivery.risk_missing_loss_day_returns_none
#print axioms CnLaw.Semantics.RiskTransferDelivery.risk_missing_transfer_day_returns_none
#print axioms CnLaw.Semantics.RiskTransferDelivery.art604_before_delivery_seller_bears
#print axioms CnLaw.Semantics.RiskTransferDelivery.art604_on_or_after_delivery_buyer_bears
#print axioms CnLaw.Semantics.RiskTransferDelivery.art604_special_agreement_overrides
#print axioms CnLaw.Semantics.RiskTransferDelivery.art605_from_buyer_breach_buyer_bears
#print axioms CnLaw.Semantics.RiskTransferDelivery.art605_before_buyer_breach_seller_bears
#print axioms CnLaw.Semantics.RiskTransferDelivery.art606_in_transit_from_formation_buyer_bears
#print axioms CnLaw.Semantics.RiskTransferDelivery.art606_in_transit_special_agreement_overrides
#print axioms CnLaw.Semantics.RiskTransferDelivery.art607_agreed_carrier_handover_buyer_bears
#print axioms CnLaw.Semantics.RiskTransferDelivery.art607_first_carrier_handover_buyer_bears
#print axioms CnLaw.Semantics.RiskTransferDelivery.art607_before_carrier_handover_seller_bears
#print axioms CnLaw.Semantics.RiskTransferDelivery.art604_art605_delivery_and_breach_concrete
#print axioms CnLaw.Semantics.RiskTransferDelivery.art606_art607_transit_and_carrier_concrete

-- 《民法典》合同编试用买卖视为购买、使用费与试用期风险（第 638–640 条）
#print axioms CnLaw.Semantics.TrialSaleRules.art638_four_conducts_conserved
#print axioms CnLaw.Semantics.TrialSaleRules.art638_conduct_partition_conserved
#print axioms CnLaw.Semantics.TrialSaleRules.art638_missing_eval_day_returns_none
#print axioms CnLaw.Semantics.TrialSaleRules.art638_within_trial_express_purchase
#print axioms CnLaw.Semantics.TrialSaleRules.art638_within_trial_express_refusal
#print axioms CnLaw.Semantics.TrialSaleRules.art638_within_trial_silence_pending
#print axioms CnLaw.Semantics.TrialSaleRules.art638_after_expiry_silence_deemed_purchase
#print axioms CnLaw.Semantics.TrialSaleRules.art638_each_deemed_conduct_triggers_purchase
#print axioms CnLaw.Semantics.TrialSaleRules.art639_no_agreement_bars_usage_fee
#print axioms CnLaw.Semantics.TrialSaleRules.art639_unclear_agreement_bars_usage_fee
#print axioms CnLaw.Semantics.TrialSaleRules.art639_clear_agreement_preserves_usage_fee
#print axioms CnLaw.Semantics.TrialSaleRules.art640_missing_loss_day_returns_none
#print axioms CnLaw.Semantics.TrialSaleRules.art640_within_trial_risk_on_seller
#print axioms CnLaw.Semantics.TrialSaleRules.art640_trial_loss_conservation
#print axioms CnLaw.Semantics.TrialSaleRules.art638_expiry_and_conduct_concrete
#print axioms CnLaw.Semantics.TrialSaleRules.art639_art640_usage_fee_and_risk_concrete

-- 《女职工劳动保护特别规定》第 7 条第 2 款流产产假天数
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_tier_under_four_iff
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_under_four_months_fifteen
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_four_months_or_more_fortytwo
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_three_vs_four_months_exact
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_entitled_days_monotone
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_entitled_days_two_values
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_entitled_days_bounds
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_missing_scope_returns_none
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_missing_abortion_fact_returns_none
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_missing_months_returns_none
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_out_of_scope_not_applicable
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_no_abortion_not_applicable
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_confirmed_entitled_exact
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_taken_remaining_conserved
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_over_taken_returns_none
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_concrete_tiers_and_none
#print axioms CnLaw.Semantics.AbortionLeaveDays.art7_2_concrete_split_conservation

-- 《工伤保险条例》第 39 条第 1 款第（一）（三）项丧葬补助金与一次性工亡补助金
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_funeral_exact
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_one_time_exact
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_combined_total_conserved
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_no_double_counting
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_funeral_monotone
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_one_time_monotone
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_combined_monotone
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_funeral_linear_increment
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_one_time_linear_increment
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_positive_params_yield_positive_grants
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_missing_death_fact_returns_none
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_non_work_death_not_applicable
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_missing_wage_returns_none
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_missing_income_returns_none
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_concrete_lump_sum_example
#print axioms CnLaw.Semantics.WorkInjuryDeathLumpSum.art39_concrete_negative_none_and_increment

-- 《社会保险法》第 60 条用人单位缴费义务与外置上下限参数化基数核定
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_deferral_prohibited_without_statutory_ground
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_deferral_permitted_with_statutory_ground
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_deferral_none_returns_none
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_flexible_workers_direct_channel
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_missing_any_duty_fact_returns_none
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_full_performance_compliant
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_unpaid_without_ground_noncompliant
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_missing_withholding_or_disclosure_noncompliant
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.base_invalid_bounds_returns_none
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.base_missing_wage_returns_none
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.base_clamped_within_floor_and_ceiling
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.base_below_floor_lifts_to_floor
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.base_within_bounds_preserves_wage
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.base_above_ceiling_caps_at_ceiling
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.base_monotone_in_wage
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.base_concrete_60_300_boundaries
#print axioms CnLaw.Semantics.SocialInsuranceBaseBounds.art60_concrete_compliance_and_deferral

-- 《道路交通事故损害赔偿解释》第 12、14、15 条财产损失清单与交强险赔付追偿
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art12_four_categories_conserved
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art12_category_number_injective
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art12_total_conserved
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art12_commercial_excludes_substitute
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art12_noncommercial_excludes_downtime
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art12_missing_commercial_status_returns_none
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art12_total_monotone_in_repair
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art14_onboard_policyholder_excluded
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art14_unpermitted_driver_excluded
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art14_permitted_offboard_capped
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art14_missing_facts_returns_none
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art15_no_personal_injury_not_covered
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art15_missing_injury_or_misconduct_returns_none
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art15_subrogation_equals_payable_and_capped
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art15_subrogation_start_day_matches_actual_payout
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art12_art14_concrete_examples
#print axioms CnLaw.Semantics.TrafficPropertyCompulsory.art15_concrete_three_misconducts_and_subrogation

-- 《民法典》第 1232 条与《生态环境侵权惩罚性赔偿解释》构成要件、二倍上限与清偿顺位（第 3–4、8–11 条）
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art3_subsequent_suit_inadmissible
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art4_all_three_elements_required
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art4_missing_any_element_not_eligible
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art8_private_base_exact
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art8_private_missing_loss_pending
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art11_public_interest_base_exact
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art9_general_cap_is_double_base
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art9_fine_never_exempts_punitive
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art9_fine_recorded_for_consideration
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art10_waterfall_asset_conservation
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art10_other_civil_priority_over_punitive
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art10_civil_priority_over_admin_criminal
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art10_waterfall_no_overpayment
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art10_sufficient_assets_full_satisfaction
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art9_cap_and_fine_concrete
#print axioms CnLaw.Semantics.EcologicalPunitiveDamages.art10_waterfall_priority_concrete

-- 《生态环境侵权解释》数人侵权责任分担、总额上限、先行损害减免与内部追偿（第 5–11、23–24 条）
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.single_actor_not_concurrent
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art5_each_sufficient_joint
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art6_each_insufficient_proven_proportionate
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art6_unproven_insufficiency_joint
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art7_mixed_regime
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art7_overlap_exclusive_conservation
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art7_recovery_capped_by_total_harm
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art8_proven_prior_harm_conservation
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art8_unproven_no_reduction
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art8_proven_unspecified_prior_preserves_none
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art9_chemical_interaction_joint
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art10_11_assistance_fault_ladder
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art23_punitive_recourse_barred
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art23_compensatory_recourse_restores_shares
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art5_to_11_regime_and_art7_8_concrete
#print axioms CnLaw.Semantics.EcologicalTortConcurrent.art23_recourse_and_punitive_bar_concrete

-- 《企业破产法》重整与和解减免债务豁免、破产程序终结条件与十五日裁定期间（第 43、94、106、120 条）
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art94_reorg_completed_discharges_reduced
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art106_compromise_completed_discharges_reduced
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art94_art106_incomplete_no_discharge
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art94_art106_track_symmetry
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art94_art106_reduction_conservation
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art94_art106_total_debt_conservation
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art94_art106_unspecified_amount_preserves_none
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art43_insufficient_for_expenses_triggers_termination
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art43_exact_expenses_not_insufficient
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art120_no_distributable_assets_triggers_termination
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art120_final_distribution_requires_report
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art43_120_ruling_deadline_excludes_request_day
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art43_120_ruling_deadline_bounds
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art43_120_termination_requires_announcement
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art94_art106_discharge_concrete
#print axioms CnLaw.Semantics.BankruptcyDischargeRemainder.art43_120_termination_and_15day_concrete

-- 《企业破产法》第 33、34、128 条绝对无效行为、无追溯期限限制、管理人追回权与财产回填守恒
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art33_requires_debtor_property
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art33_item1_conceal_transfer_evasion_void
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art33_item1_without_evasion_not_void
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art33_item2_fabricated_debt_void
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art33_item2_untrue_debt_void
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art33_no_lookback_period_limit
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art34_void_act_triggers_recovery
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art34_non_void_no_art33_recovery
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art34_recovery_amount_exact
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art34_non_void_recovery_zero
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art34_unspecified_property_preserves_none
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art34_estate_restoration_conservation
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art128_responsible_personnel_liability
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art128_no_harm_no_personal_liability
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art33_34_evasion_and_no_lookback_concrete
#print axioms CnLaw.Semantics.BankruptcyVoidActs.art34_128_restoration_and_liability_concrete

-- 《企业破产法》涉外破产域外效力与外国破产裁判承认执行要件（第 5 条）
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para1_extraterritorial_iff
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para1_uncommenced_no_estate
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para1_unknown_foreign_preserves_none
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para1_total_estate_conserved
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_veto_partition_conserved
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_no_veto_iff_count_zero
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_procedural_missing_unrecognized
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_no_treaty_no_reciprocity_refused
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_treaty_satisfies_basis
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_reciprocity_satisfies_basis
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_each_veto_refuses
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_recognized_iff
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_unknown_domestic_property_preserves_none
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_domestic_property_conserved
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para1_concrete
#print axioms CnLaw.Semantics.BankruptcyCrossBorder.art5_para2_concrete

-- 《个人所得税法》综合所得与经营所得年度汇算清缴窗口及补退税守恒（第 11、12 条）
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art11_nonresident_no_reconciliation
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art12_business_always_requires_reconciliation
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art11_comprehensive_window_iff
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art11_comprehensive_missing_date_none
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art11_comprehensive_invalid_date_none
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art12_business_window_iff
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art12_business_missing_date_none
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art12_business_window_subsumes_march
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.reconciliation_tax_balance_conserved
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.reconciliation_supplement_refund_exclusive
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.reconciliation_underpaid_yields_supplement
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.reconciliation_overpaid_yields_refund
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.reconciliation_exact_prepaid_balanced
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.reconciliation_missing_due_or_prepaid_none
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art11_art12_window_concrete
#print axioms CnLaw.Semantics.ComprehensiveIncomeReconciliation.art11_art12_settlement_concrete

-- 《个人所得税法》十项免征清单与减征授权备案守恒（第 4、5 条）
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art4_ten_exempt_items_conserved
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art4_exempt_item_number_injective
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art4_only_tenth_item_requires_npc_filing
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_provincial_grounds_authorization
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_state_council_ground_authorization
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art4_exempt_overrides_reduction
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art4_exempt_zero_tax
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_missing_rate_pending
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_missing_term_pending
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_outside_term_standard_tax
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_invalid_rate_over_10000_pending
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_reduction_conserved
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_reduction_cross_mul_bound
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_zero_rate_no_reduction
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_full_rate_zero_payable
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art4_art5_exempt_and_filing_concrete
#print axioms CnLaw.Semantics.IndividualIncomeTaxExempt.art5_reduction_calculation_concrete

-- 《民法典》婚姻家庭编离婚家务劳动经济补偿要件、两段路径与资产守恒（第 1088 条）
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_enumerated_duty_partition_conserved
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_each_duty_establishes_right
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_right_iff
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_not_divorcing_no_right
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_no_extra_duty_no_right
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_unrequested_no_duty
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_no_duty_path_and_none
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_agreement_precedence_path
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_agreement_fixes_amount
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_court_fallback_path
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_unfixed_court_preserves_none
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_court_fixes_amount
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_paid_le_obligor_assets
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_both_parties_assets_conserved
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_transfer_symmetry
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_prerequisites_concrete
#print axioms CnLaw.Semantics.DivorceEconomicCompensation.art1088_agreement_court_conservation_concrete

-- 《民法典》第 1087 条离婚时夫妻共同财产协议优先、裁判照顾原则与总额守恒
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_total_none_undetermined
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_agreement_missing_shares_undetermined
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_judgment_missing_shares_undetermined
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_agreement_priority_over_care_tilt
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_agreement_conserved
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_judgment_conserved
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_any_approved_conserved
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_mismatch_sum_rejected
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_land_right_unprotected_rejected
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_care_tilt_favoring_A_requires_more
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_care_tilt_favoring_B_requires_more
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_care_score_bounded
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_care_tilt_antireflexive
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_single_care_factor_grants_advantage
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_agreement_and_conservation_concrete
#print axioms CnLaw.Semantics.DivorcePropertyDivision.art1087_court_tilt_and_land_right_concrete

-- 《婚姻家庭编解释（一）》第 58 条子女请求增加抚养费三类法定情形、负担能力前提与增额守恒
#print axioms CnLaw.Semantics.CustodySupportModification.art58_ability_none_undetermined
#print axioms CnLaw.Semantics.CustodySupportModification.art58_original_none_undetermined
#print axioms CnLaw.Semantics.CustodySupportModification.art58_requested_none_undetermined
#print axioms CnLaw.Semantics.CustodySupportModification.art58_lacks_ability_not_supported
#print axioms CnLaw.Semantics.CustodySupportModification.art58_non_increase_rejected
#print axioms CnLaw.Semantics.CustodySupportModification.art58_ground1_sufficient
#print axioms CnLaw.Semantics.CustodySupportModification.art58_ground2_sufficient
#print axioms CnLaw.Semantics.CustodySupportModification.art58_ground3_sufficient
#print axioms CnLaw.Semantics.CustodySupportModification.art58_no_ground_not_supported
#print axioms CnLaw.Semantics.CustodySupportModification.art58_supported_implies_ability_and_increase
#print axioms CnLaw.Semantics.CustodySupportModification.art58_increase_delta_conserved
#print axioms CnLaw.Semantics.CustodySupportModification.art58_living_shortfall_conserved
#print axioms CnLaw.Semantics.CustodySupportModification.art58_illness_flag_false_blocks_ground2
#print axioms CnLaw.Semantics.CustodySupportModification.art58_ground1_exact_equality_insufficient
#print axioms CnLaw.Semantics.CustodySupportModification.art58_ground1_and_ground2_concrete
#print axioms CnLaw.Semantics.CustodySupportModification.art58_ability_ground3_and_none_concrete

-- 《民法典》第 1086 条与《婚姻家庭编解释（一）》第 65–68 条探望权单独起诉、中止恢复与执行对象禁区
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art65_unaddressed_effective_admissible
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art65_addressed_not_reopened
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art65_unknown_addressed_undetermined
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art67_standing_iff
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art67_non_statutory_applicant_rejected
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art66_requires_consultation
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art1086_harmful_none_undetermined
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art1086_suspend_when_harmful
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art1086_keep_active_when_not_harmful
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art66_restore_requires_party_request
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art66_restore_cause_none_undetermined
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art1086_art66_restore_when_cause_ended
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art1086_art66_suspend_restore_roundtrip
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art68_never_enforce_child_or_act
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art65_art67_art1086_suspension_concrete
#print axioms CnLaw.Semantics.VisitationRightEnforcement.art66_art68_restoration_and_enforcement_concrete

-- 《民法典》第 1098、1102、1104 条收养人三十周岁要件、无配偶收养异性四十周岁年龄差与八周岁被收养人同意
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1098_adopter_age_none_undetermined
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1098_adoptee_age_none_undetermined
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1104_requires_mutual_voluntariness
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1098_under_30_rejected
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1102_gap_iff
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1102_gap_implies_adopter_ge_40_and_30
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1102_gap_conservation
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1102_single_opposite_under_40_rejected
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1102_married_not_subject_to_40_gap
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1102_same_sex_not_subject_to_40_gap
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1104_age8_consent_none_undetermined
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1104_age8_consent_false_rejected
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1104_age8_consent_true_compliant
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1104_under_8_no_consent_needed
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1098_art1102_age_boundaries_concrete
#print axioms CnLaw.Semantics.AdoptionAgeGap.art1104_consent_and_none_concrete

-- 《民法典》遗赠扶养协议主体适格、对价联动与遗嘱竞合（第 1158 条、继承编解释（一）第 3、40 条）
#print axioms CnLaw.Semantics.BequestSupportAgreement.art1158_eligible_iff_not_heir
#print axioms CnLaw.Semantics.BequestSupportAgreement.art1158_statutory_heir_invalid
#print axioms CnLaw.Semantics.BequestSupportAgreement.art1158_org_and_individual_eligible
#print axioms CnLaw.Semantics.BequestSupportAgreement.art1158_performed_missing_legacy_none
#print axioms CnLaw.Semantics.BequestSupportAgreement.art1158_performed_entitled_to_legacy
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp40_supporter_breach_forfeits_legacy_no_comp
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp40_testator_breach_missing_cost_none
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp40_testator_breach_reimburses_paid_cost
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp40_support_cost_partition_conserved
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp40_reimburse_and_forfeit_mutually_exclusive
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp3_no_conflict_separate_execution
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp3_conflict_agreement_prevails
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp3_missing_agreement_or_will_none
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp3_estate_allocation_conserved
#print axioms CnLaw.Semantics.BequestSupportAgreement.art1158_interp40_eligibility_and_breach_concrete
#print axioms CnLaw.Semantics.BequestSupportAgreement.interp3_will_coordination_concrete

-- 《公司法》股东请求解散公司之诉百分之十表决权与四要件联动（第 231 条）
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_ten_percent_iff
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_zero_total_votes_false
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_ten_percent_monotone
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_voting_partition_conserved
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_missing_total_votes_none
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_missing_held_votes_none
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_invalid_votes_rejected
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_below_ten_percent_barred
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_missing_difficulty_barred
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_missing_major_loss_barred
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_other_means_available_barred
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_all_conditions_met_standing
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_standing_iff_all_four
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_joint_votes_additive
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_ten_percent_boundary_concrete
#print axioms CnLaw.Semantics.CompanyDissolutionSuit.art231_substantive_and_joint_concrete

-- 《公司法》职工人数三百人以上董事会强制设职工代表及监事会豁免（第 68 条第 1 款、第 120 条）
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_exempt_iff_supervisory_board_with_rep
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_audit_committee_not_exempt
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_missing_employee_count_req_none
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_below_300_optional
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_300_or_more_exempt_optional
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_300_or_more_non_exempt_mandatory
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_mandatory_iff
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_missing_board_or_emp_compliance_none
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_board_below_three_noncompliant
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_mandatory_zero_emp_director_noncompliant
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_mandatory_with_emp_director_compliant
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_optional_board_at_least_three_compliant
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art120_joint_stock_same_as_llc
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_board_seat_partition_conserved
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_300_employee_boundary_concrete
#print axioms CnLaw.Semantics.EmployeeRepresentativeDirector.art68_art120_exemption_and_form_concrete

-- 《公司法》董事清算义务人、清算组七项职权与通知公告及债权申报期间（第 232、234、235 条）
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art232_requires_liquidation_iff_not_merger
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art232_default_committee_is_directors
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art232_formation_missing_date_none
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art232_formation_within_15_days_iff
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art232_formation_start_day_excluded
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art234_seven_powers_conserved
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art234_power_number_injective
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art234_power_partition_conserved
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art235_notice_within_10_days_iff
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art235_announcement_within_60_days_iff
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art235_notice_deadline_before_announcement
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art235_notified_creditor_30_days_iff
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art235_unnotified_creditor_45_days_iff
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art235_declaration_missing_date_none
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art235_no_payment_during_declaration_period
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art232_art235_committee_periods_concrete
#print axioms CnLaw.Semantics.LiquidationCommitteeDuties.art235_creditor_declaration_and_payment_bar_concrete

-- 《工伤保险条例（2010修订）》伤残津贴比例、支付主体与最低工资补差（第 35 条第 1 款第（二）项、第 36 条第 1 款第（二）项）
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_rates_strictly_decreasing
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art37_grade7to10_no_allowance
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_retired_stops_allowance
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_grades1to4_fund_pays
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art36_grades5to6_unable_employer_pays
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art36_grades5to6_arranged_no_allowance
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_missing_wage_returns_none
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_missing_min_wage_returns_none
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_allowance_supplement_conserved
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_payable_meets_both_floors
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_supplement_positive_iff
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_no_supplement_when_at_least_min_wage
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_topped_up_to_min_wage_when_below
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_payable_monotone_in_wage
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_rates_and_payer_concrete
#print axioms CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates.art35_36_min_wage_supplement_concrete
