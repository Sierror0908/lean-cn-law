import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国网络安全法》第61、62、64、65、66、68条、
# 第69条第2款、第3款 · 罚款档次与处罚触发

2016年11月7日通过，根据2025年10月28日
《关于修改〈中华人民共和国网络安全法〉的决定》
修正，2026-01-01施行（版本键2026-01-01，
与既有 Cybersecurity 模块一致），全法共81条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S048）。

本专题只核八条：第61条网络运营者与关键
信息基础设施运营者不履行保护义务的一般档、
加重档及严重、特别严重后果档罚款；第62条
产品服务三类行为加重罚款与造成第六十一条
第三款后果的转致处罚触发；第64条未要求
真实身份信息或者对不提供者提供服务的加重
罚款与暂停业务等附加措施触发；第65条
违反第二十八条两类行为的一般档、加重档
罚款、附加措施触发与转致处罚触发；第66条
危害网络安全三类行为的拘留与可以并处罚款
两档、单位罚款与责任人员转致、五年与终身
从业禁止触发；第68条设立违法犯罪网站群组
或者发布违法犯罪信息的拘留与可以并处罚款
两档、单位罚款与责任人员转致；第69条
第2款特别严重影响、特别严重后果罚款与
附加措施触发，第3款两类提供者不履行安全
管理义务的转致处罚触发。

既有登记第23、24、25、26、27、36、37、39、
40、63、67、70、73、79、80条不重证，故
本专题不含该十五条。第69条第1款镜像规范层
原文截断（止于「关」字），收窄不建模，
待镜像补齐后另行建模；第62条第1款镜像引文
止于冒号，列举三项原文未在规范层逐项给出，
三类行为由外部事实逐项给出。第59、60条
突发事件处置与临时措施，第71条转致处理、
第72条信用档案、第74、75条处分、第76条
民事与治安刑事责任、第77条境外制裁不在
本专题内。

金额约定：罚款区间界限以整数分计，档次
含本数；拘留以日数计，下限记零只表示
上限档。「可以处」「可以并处」只核区间，
是否处罚或者并处的裁量不在结论内。责令
改正、警告、通报、没收违法所得、关闭
网站或者通讯群组不在本专题结论内；暂停
相关业务、停业整顿、关闭网站或者应用
程序、吊销相关业务许可证或者吊销营业
执照、转致处罚与从业禁止只核触发结论，
择一裁量不在结论内。加重情形（拒不改正、
导致危害后果、情节严重或者较重、特别
严重）未定时，凡档次随之变化的区间无
结果，不把未定当作不加重；并列触发情形
各有独立三态入参，已确立分支不被其他
分支未定污染。区间无结果只表示本款罚款
触发未成立或者尚不能确定，不编码为零
罚款；一般档无责任人员罚款时责任人员
区间无结果，同样不编码为零。
-/

namespace CnLaw.Semantics.Cybersecurity.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数；拘留区间复用同一结构、以日数计。 -/
@[legal_model] structure FineRange where
  floor : Nat
  ceiling : Nat
  deriving DecidableEq, Repr

/-- 单位罚款区间与责任人员罚款区间。 -/
@[legal_model] structure UnitPersonnelResult where
  unitFine : Option FineRange
  personnelFine : Option FineRange
  deriving DecidableEq, Repr

/-- 单位与责任人员罚款区间及附加后果（暂停业务、吊销、转致等）触发结论。 -/
@[legal_model] structure FineAdditionalResult where
  unitFine : Option FineRange
  personnelFine : Option FineRange
  additionalConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 拘留日数区间与可以并处罚款区间。 -/
@[legal_model] structure DetentionResult where
  detentionDays : Option FineRange
  fine : Option FineRange
  deriving DecidableEq, Repr

/-- 第66条第3款五年与终身两项从业禁止触发结论。 -/
@[legal_model] structure BanResult where
  fiveYearBan : FactStatus
  lifetimeBan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def article61Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → UnitPersonnelResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 61 "1"
        "网络运营者不履行本法第二十三条、第二十七条规定的网络安全保护义务的，由有关主管部门责令改正，给予警告，可以处一万元以上五万元以下罚款；拒不改正或者导致危害网络安全等后果的，处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "网络运营者不履行第二十三条、第二十七条规定的网络安全保护义务时，可以处一万元以上五万元以下罚款；拒不改正或者导致危害网络安全等后果时，处五万元以上五十万元以下罚款，并对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     scopeNote := "只核第61条第1款单位与责任人员罚款区间；责令改正、给予警告不在本结论内，一般档「可以处」的裁量不在结论内；拒不改正与导致危害网络安全等后果逐项独立入参，任一确立即进入加重档，均被否定时为一般档且责任人员罚款无结果（不编码为零），加重情形未定且无一确立时两项区间均无结果，不把未定当作不加重。"
     externalFacts := ["网络运营者是否不履行本法第二十三条、第二十七条规定的网络安全保护义务",
       "是否拒不改正",
       "是否导致危害网络安全等后果"] },
   fun conduct refuse consequence =>
     ⟨match conduct, refuse, consequence with
      | .established, .negated, .negated => some ⟨1000000, 5000000⟩
      | .established, .established, _ => some ⟨5000000, 50000000⟩
      | .established, _, .established => some ⟨5000000, 50000000⟩
      | _, _, _ => none,
      match conduct, refuse, consequence with
      | .established, .established, _ => some ⟨1000000, 10000000⟩
      | .established, _, .established => some ⟨1000000, 10000000⟩
      | _, _, _ => none⟩⟩
theorem article61Paragraph1_tiers_adjoin :
    (article61Paragraph1.expected .established .negated .negated).unitFine =
        some ⟨1000000, 5000000⟩ ∧
      (article61Paragraph1.expected .established .negated .negated).personnelFine =
        none ∧
      (article61Paragraph1.expected .established .established .undetermined).unitFine =
        some ⟨5000000, 50000000⟩ ∧
      (article61Paragraph1.expected .established .undetermined .established).personnelFine =
        some ⟨1000000, 10000000⟩ ∧
      (5000000 : Nat) = 5000000 :=
  by
  decide
theorem article61Paragraph1_gates :
    (article61Paragraph1.expected .negated .established .established).unitFine = none ∧
      (article61Paragraph1.expected .undetermined .established .established).unitFine = none ∧
      (article61Paragraph1.expected .established .undetermined .negated).unitFine = none ∧
      (article61Paragraph1.expected .established .negated .undetermined).personnelFine = none :=
  by
  decide
theorem article61Paragraph1_unit_fine_characterization (conduct refuse consequence : FactStatus) (range : FineRange) :
    (article61Paragraph1.expected conduct refuse consequence).unitFine = some range ↔
      conduct = .established ∧
        ((refuse = .negated ∧ consequence = .negated ∧
            range = ⟨1000000, 5000000⟩) ∨
          ((refuse = .established ∨ consequence = .established) ∧
            range = ⟨5000000, 50000000⟩)) :=
  by
  cases conduct <;> cases refuse <;> cases consequence <;> simp [article61Paragraph1, eq_comm]
theorem article61Paragraph1_personnel_fine_characterization (conduct refuse consequence : FactStatus) (range : FineRange) :
    (article61Paragraph1.expected conduct refuse consequence).personnelFine = some range ↔
      conduct = .established ∧
        (refuse = .established ∨ consequence = .established) ∧
        range = ⟨1000000, 10000000⟩ :=
  by
  cases conduct <;> cases refuse <;> cases consequence <;> simp [article61Paragraph1, eq_comm]
@[legal_model] def article61Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → UnitPersonnelResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 61 "2"
        "关键信息基础设施的运营者不履行本法第三十五条、第三十六条、第三十八条、第四十条规定的网络安全保护义务的，由有关主管部门责令改正，给予警告，可以处五万元以上十万元以下罚款；拒不改正或者导致危害网络安全等后果的，处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "关键信息基础设施的运营者不履行第三十五条、第三十六条、第三十八条、第四十条规定的网络安全保护义务时，可以处五万元以上十万元以下罚款；拒不改正或者导致危害网络安全等后果时，处十万元以上一百万元以下罚款，并对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     scopeNote := "只核第61条第2款单位与责任人员罚款区间；责令改正、给予警告不在本结论内，一般档「可以处」的裁量不在结论内；拒不改正与导致危害网络安全等后果逐项独立入参，均被否定时为一般档且责任人员罚款无结果（不编码为零），加重情形未定且无一确立时两项区间均无结果。"
     externalFacts := ["关键信息基础设施的运营者是否不履行本法第三十五条、第三十六条、第三十八条、第四十条规定的网络安全保护义务",
       "是否拒不改正",
       "是否导致危害网络安全等后果"] },
   fun conduct refuse consequence =>
     ⟨match conduct, refuse, consequence with
      | .established, .negated, .negated => some ⟨5000000, 10000000⟩
      | .established, .established, _ => some ⟨10000000, 100000000⟩
      | .established, _, .established => some ⟨10000000, 100000000⟩
      | _, _, _ => none,
      match conduct, refuse, consequence with
      | .established, .established, _ => some ⟨1000000, 10000000⟩
      | .established, _, .established => some ⟨1000000, 10000000⟩
      | _, _, _ => none⟩⟩
theorem article61Paragraph2_tiers_adjoin :
    (article61Paragraph2.expected .established .negated .negated).unitFine =
        some ⟨5000000, 10000000⟩ ∧
      (article61Paragraph2.expected .established .negated .negated).personnelFine =
        none ∧
      (article61Paragraph2.expected .established .established .undetermined).unitFine =
        some ⟨10000000, 100000000⟩ ∧
      (article61Paragraph2.expected .established .undetermined .established).personnelFine =
        some ⟨1000000, 10000000⟩ ∧
      (10000000 : Nat) = 10000000 :=
  by
  decide
theorem article61Paragraph2_gates :
    (article61Paragraph2.expected .negated .established .established).unitFine = none ∧
      (article61Paragraph2.expected .undetermined .established .established).unitFine = none ∧
      (article61Paragraph2.expected .established .undetermined .negated).unitFine = none ∧
      (article61Paragraph2.expected .established .negated .undetermined).personnelFine = none :=
  by
  decide
theorem article61Paragraph2_unit_fine_characterization (conduct refuse consequence : FactStatus) (range : FineRange) :
    (article61Paragraph2.expected conduct refuse consequence).unitFine = some range ↔
      conduct = .established ∧
        ((refuse = .negated ∧ consequence = .negated ∧
            range = ⟨5000000, 10000000⟩) ∨
          ((refuse = .established ∨ consequence = .established) ∧
            range = ⟨10000000, 100000000⟩)) :=
  by
  cases conduct <;> cases refuse <;> cases consequence <;> simp [article61Paragraph2, eq_comm]
theorem article61Paragraph2_personnel_fine_characterization (conduct refuse consequence : FactStatus) (range : FineRange) :
    (article61Paragraph2.expected conduct refuse consequence).personnelFine = some range ↔
      conduct = .established ∧
        (refuse = .established ∨ consequence = .established) ∧
        range = ⟨1000000, 10000000⟩ :=
  by
  cases conduct <;> cases refuse <;> cases consequence <;> simp [article61Paragraph2, eq_comm]
@[legal_model] def article61Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → UnitPersonnelResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 61 "3"
        "有前两款行为，造成大量数据泄露、关键信息基础设施丧失局部功能等严重危害网络安全后果的，由有关主管部门处五十万元以上二百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上二十万元以下罚款；造成关键信息基础设施丧失主要功能等特别严重危害网络安全后果的，处二百万元以上一千万元以下罚款，对直接负责的主管人员和其他直接责任人员处二十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "有第61条前两款行为并造成严重危害网络安全后果时，处五十万元以上二百万元以下罚款、责任人员五万元以上二十万元以下；造成特别严重危害网络安全后果时，处二百万元以上一千万元以下罚款、责任人员二十万元以上一百万元以下。"
     scopeNote := "只核第61条第3款两档单位与责任人员罚款区间；严重与特别严重后果逐项独立入参，特别严重确立时按特别严重档（不因严重后果未定受污染），严重确立但特别严重未定时区间无结果，不把未定当作不特别严重；两类后果均被否定时本款区间无结果。"
     externalFacts := ["是否有第61条前两款行为",
       "是否造成大量数据泄露、关键信息基础设施丧失局部功能等严重危害网络安全后果",
       "是否造成关键信息基础设施丧失主要功能等特别严重危害网络安全后果"] },
   fun prior severe especially =>
     ⟨match prior, especially, severe with
      | .established, .established, _ => some ⟨200000000, 1000000000⟩
      | .established, .negated, .established => some ⟨50000000, 200000000⟩
      | _, _, _ => none,
      match prior, especially, severe with
      | .established, .established, _ => some ⟨20000000, 100000000⟩
      | .established, .negated, .established => some ⟨5000000, 20000000⟩
      | _, _, _ => none⟩⟩
theorem article61Paragraph3_tiers_adjoin :
    (article61Paragraph3.expected .established .established .negated).unitFine =
        some ⟨50000000, 200000000⟩ ∧
      (article61Paragraph3.expected .established .undetermined .established).unitFine =
        some ⟨200000000, 1000000000⟩ ∧
      (article61Paragraph3.expected .established .established .negated).personnelFine =
        some ⟨5000000, 20000000⟩ ∧
      (article61Paragraph3.expected .established .undetermined .established).personnelFine =
        some ⟨20000000, 100000000⟩ ∧
      (200000000 : Nat) = 200000000 ∧ (20000000 : Nat) = 20000000 :=
  by
  decide
theorem article61Paragraph3_gates :
    (article61Paragraph3.expected .negated .established .established).unitFine = none ∧
      (article61Paragraph3.expected .undetermined .established .established).unitFine = none ∧
      (article61Paragraph3.expected .established .established .undetermined).unitFine = none ∧
      (article61Paragraph3.expected .established .negated .negated).personnelFine = none :=
  by
  decide
theorem article61Paragraph3_unit_fine_characterization (prior severe especially : FactStatus) (range : FineRange) :
    (article61Paragraph3.expected prior severe especially).unitFine = some range ↔
      prior = .established ∧
        ((especially = .established ∧ range = ⟨200000000, 1000000000⟩) ∨
          (especially = .negated ∧ severe = .established ∧
            range = ⟨50000000, 200000000⟩)) :=
  by
  cases prior <;> cases severe <;> cases especially <;> simp [article61Paragraph3, eq_comm]
theorem article61Paragraph3_personnel_fine_characterization (prior severe especially : FactStatus) (range : FineRange) :
    (article61Paragraph3.expected prior severe especially).personnelFine = some range ↔
      prior = .established ∧
        ((especially = .established ∧ range = ⟨20000000, 100000000⟩) ∨
          (especially = .negated ∧ severe = .established ∧
            range = ⟨5000000, 20000000⟩)) :=
  by
  cases prior <;> cases severe <;> cases especially <;> simp [article61Paragraph3, eq_comm]
@[legal_model] def article62Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → UnitPersonnelResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 62 "1"
        "违反本法第二十四条第一款、第二款和第五十条第一款规定，有下列行为之一的，由有关主管部门责令改正，给予警告；拒不改正或者导致危害网络安全等后果的，处五万元以上五十万元以下罚款，对直接负责的主管人员处一万元以上十万元以下罚款："
     methods := [.literal]
     conclusion := "违反第二十四条第一款、第二款和第五十条第一款规定并有列举三类行为之一，拒不改正或者导致危害网络安全等后果时，处五万元以上五十万元以下罚款，并对直接负责的主管人员处一万元以上十万元以下罚款。"
     scopeNote := "只核第62条第1款罚款区间；镜像引文止于冒号，列举三项原文未在规范层逐项给出，三类行为由外部事实逐项给出并待法学复核补齐原文；责令改正、给予警告不在本结论内；三类行为与两类加重情形均逐项独立入参，加重情形均被否定时罚款无结果（只责令改正、警告），未定且无一确立时亦无结果；责任人员罚款只及直接负责的主管人员。"
     externalFacts := ["是否违反本法第二十四条第一款、第二款和第五十条第一款规定并设置恶意程序",
       "是否违反本法第二十四条第一款、第二款和第五十条第一款规定并对其产品、服务存在的安全缺陷、漏洞等风险未立即采取补救措施，或者未按照规定及时告知用户并向有关主管部门报告",
       "是否违反本法第二十四条第一款、第二款和第五十条第一款规定并擅自终止为其产品、服务提供安全维护",
       "是否拒不改正",
       "是否导致危害网络安全等后果"] },
   fun conduct1 conduct2 conduct3 refuse consequence =>
     let gate := (conduct1.or conduct2).or conduct3
     ⟨match gate, refuse, consequence with
      | .established, .established, _ => some ⟨5000000, 50000000⟩
      | .established, _, .established => some ⟨5000000, 50000000⟩
      | _, _, _ => none,
      match gate, refuse, consequence with
      | .established, .established, _ => some ⟨1000000, 10000000⟩
      | .established, _, .established => some ⟨1000000, 10000000⟩
      | _, _, _ => none⟩⟩
theorem article62Paragraph1_each_conduct_independent :
    (article62Paragraph1.expected .established .undetermined .undetermined .established .undetermined).unitFine =
        some ⟨5000000, 50000000⟩ ∧
      (article62Paragraph1.expected .undetermined .established .undetermined .undetermined .established).unitFine =
        some ⟨5000000, 50000000⟩ ∧
      (article62Paragraph1.expected .undetermined .undetermined .established .established .undetermined).personnelFine =
        some ⟨1000000, 10000000⟩ :=
  by
  decide
theorem article62Paragraph1_gates :
    (article62Paragraph1.expected .established .negated .negated .negated .negated).unitFine = none ∧
      (article62Paragraph1.expected .established .negated .negated .undetermined .negated).unitFine = none ∧
      (article62Paragraph1.expected .negated .negated .negated .established .established).unitFine = none ∧
      (article62Paragraph1.expected .undetermined .negated .negated .established .established).personnelFine = none :=
  by
  decide
theorem article62Paragraph1_unit_fine_characterization (conduct1 conduct2 conduct3 refuse consequence : FactStatus)
    (range : FineRange) :
    (article62Paragraph1.expected conduct1 conduct2 conduct3 refuse consequence).unitFine =
        some range ↔
      (conduct1 = .established ∨ conduct2 = .established ∨
          conduct3 = .established) ∧
        (refuse = .established ∨ consequence = .established) ∧
        range = ⟨5000000, 50000000⟩ :=
  by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases refuse <;> cases consequence <;> simp [article62Paragraph1, FactStatus.or, eq_comm]
theorem article62Paragraph1_personnel_fine_characterization (conduct1 conduct2 conduct3 refuse consequence : FactStatus)
    (range : FineRange) :
    (article62Paragraph1.expected conduct1 conduct2 conduct3 refuse consequence).personnelFine =
        some range ↔
      (conduct1 = .established ∨ conduct2 = .established ∨
          conduct3 = .established) ∧
        (refuse = .established ∨ consequence = .established) ∧
        range = ⟨1000000, 10000000⟩ :=
  by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases refuse <;> cases consequence <;> simp [article62Paragraph1, FactStatus.or, eq_comm]
@[legal_model] def article62Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 62 "2"
        "有前款第一项、第二项行为，造成本法第六十一条第三款规定的后果的，依照该款规定处罚。"
     methods := [.literal]
     conclusion := "有第62条第1款第一项、第二项行为并造成第六十一条第三款规定的后果时，触发依照第六十一条第三款规定处罚。"
     scopeNote := "只核第62条第2款转致处罚触发；第一项、第二项行为逐项独立入参，第三项行为不在本款转致范围内；具体罚款区间见第61条第3款模型，不在本结论内重复。"
     externalFacts := ["是否有第62条第1款第一项行为",
       "是否有第62条第1款第二项行为",
       "是否造成本法第六十一条第三款规定的后果"] },
   fun conduct1 conduct2 consequence => (conduct1.or conduct2).and consequence⟩
theorem article62Paragraph2_each_conduct_independent :
    article62Paragraph2.expected .established .undetermined .established = .established ∧
      article62Paragraph2.expected .undetermined .established .established = .established :=
  by
  decide
theorem article62Paragraph2_gates :
    article62Paragraph2.expected .negated .negated .established = .negated ∧
      article62Paragraph2.expected .established .negated .negated = .negated ∧
      article62Paragraph2.expected .undetermined .negated .established = .undetermined ∧
      article62Paragraph2.expected .established .negated .undetermined = .undetermined :=
  by
  decide
theorem article62Paragraph2_established_iff (conduct1 conduct2 consequence : FactStatus) :
    article62Paragraph2.expected conduct1 conduct2 consequence = .established ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        consequence = .established :=
  by
  cases conduct1 <;> cases conduct2 <;> cases consequence <;> simp [article62Paragraph2, FactStatus.and, FactStatus.or, eq_comm]
theorem article62Paragraph2_negated_iff (conduct1 conduct2 consequence : FactStatus) :
    article62Paragraph2.expected conduct1 conduct2 consequence = .negated ↔
      (conduct1 = .negated ∧ conduct2 = .negated) ∨ consequence = .negated :=
  by
  cases conduct1 <;> cases conduct2 <;> cases consequence <;> simp [article62Paragraph2, FactStatus.and, FactStatus.or, eq_comm]
theorem article62Paragraph2_undetermined_iff (conduct1 conduct2 consequence : FactStatus) :
    article62Paragraph2.expected conduct1 conduct2 consequence = .undetermined ↔
      ¬ ((conduct1 = .established ∨ conduct2 = .established) ∧
          consequence = .established) ∧
        ¬ ((conduct1 = .negated ∧ conduct2 = .negated) ∨
          consequence = .negated) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases consequence <;> simp [article62Paragraph2, FactStatus.and, FactStatus.or, eq_comm]
@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 64 "1"
        "网络运营者违反本法第二十六条第一款规定，未要求用户提供真实身份信息，或者对不提供真实身份信息的用户提供相关服务的，由有关主管部门责令改正；拒不改正或者情节严重的，处五万元以上五十万元以下罚款，并可以责令暂停相关业务、停业整顿、关闭网站或者应用程序、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "网络运营者违反第二十六条第一款规定，未要求用户提供真实身份信息或者对不提供真实身份信息的用户提供相关服务，拒不改正或者情节严重时，处五万元以上五十万元以下罚款、责任人员一万元以上十万元以下，并触发可以责令暂停相关业务、停业整顿、关闭网站或者应用程序、吊销相关业务许可证或者吊销营业执照。"
     scopeNote := "只核第64条罚款区间与附加措施触发；责令改正不在本结论内，附加措施的择一裁量不在结论内；两类行为与拒不改正、情节严重均逐项独立入参，加重情形均被否定时罚款无结果且附加触发不成立，未定且无一确立时罚款无结果、附加触发未定。"
     externalFacts := ["网络运营者是否违反本法第二十六条第一款规定，未要求用户提供真实身份信息",
       "网络运营者是否违反本法第二十六条第一款规定，对不提供真实身份信息的用户提供相关服务",
       "是否拒不改正",
       "是否情节严重"] },
   fun conduct1 conduct2 refuse serious =>
     let gate := conduct1.or conduct2
     ⟨match gate, refuse, serious with
      | .established, .established, _ => some ⟨5000000, 50000000⟩
      | .established, _, .established => some ⟨5000000, 50000000⟩
      | _, _, _ => none,
      match gate, refuse, serious with
      | .established, .established, _ => some ⟨1000000, 10000000⟩
      | .established, _, .established => some ⟨1000000, 10000000⟩
      | _, _, _ => none,
      gate.and (refuse.or serious)⟩⟩
theorem article64_each_conduct_independent :
    (article64.expected .established .undetermined .established .undetermined).unitFine =
        some ⟨5000000, 50000000⟩ ∧
      (article64.expected .undetermined .established .undetermined .established).personnelFine =
        some ⟨1000000, 10000000⟩ ∧
      (article64.expected .undetermined .established .undetermined .established).additionalConsequence =
        .established :=
  by
  decide
theorem article64_gates :
    (article64.expected .established .negated .negated .negated).unitFine = none ∧
      (article64.expected .established .negated .negated .negated).additionalConsequence = .negated ∧
      (article64.expected .established .negated .undetermined .negated).unitFine = none ∧
      (article64.expected .established .negated .undetermined .negated).additionalConsequence = .undetermined ∧
      (article64.expected .negated .negated .established .established).unitFine = none :=
  by
  decide
theorem article64_unit_fine_characterization (conduct1 conduct2 refuse serious : FactStatus) (range : FineRange) :
    (article64.expected conduct1 conduct2 refuse serious).unitFine = some range ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        (refuse = .established ∨ serious = .established) ∧
        range = ⟨5000000, 50000000⟩ :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article64, FactStatus.and, FactStatus.or, eq_comm]
theorem article64_additional_iff (conduct1 conduct2 refuse serious : FactStatus) :
    (article64.expected conduct1 conduct2 refuse serious).additionalConsequence =
        .established ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        (refuse = .established ∨ serious = .established) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article64, FactStatus.and, FactStatus.or, eq_comm]
theorem article64_personnel_fine_characterization (conduct1 conduct2 refuse serious : FactStatus) (range : FineRange) :
    (article64.expected conduct1 conduct2 refuse serious).personnelFine = some range ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        (refuse = .established ∨ serious = .established) ∧
        range = ⟨1000000, 10000000⟩ :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article64, FactStatus.and, FactStatus.or, eq_comm]
theorem article64_additional_negated_iff (conduct1 conduct2 refuse serious : FactStatus) :
    (article64.expected conduct1 conduct2 refuse serious).additionalConsequence =
        .negated ↔
      (conduct1 = .negated ∧ conduct2 = .negated) ∨
        (refuse = .negated ∧ serious = .negated) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article64, FactStatus.and, FactStatus.or, eq_comm]
theorem article64_additional_undetermined_iff (conduct1 conduct2 refuse serious : FactStatus) :
    (article64.expected conduct1 conduct2 refuse serious).additionalConsequence =
        .undetermined ↔
      ¬ ((conduct1 = .established ∨ conduct2 = .established) ∧
          (refuse = .established ∨ serious = .established)) ∧
        ¬ ((conduct1 = .negated ∧ conduct2 = .negated) ∨
          (refuse = .negated ∧ serious = .negated)) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article64, FactStatus.and, FactStatus.or, eq_comm]
theorem article64_review_counterexamples :
    article64.expected .established .negated .established .negated =
        ⟨some ⟨5000000, 50000000⟩, some ⟨1000000, 10000000⟩, .established⟩ ∧
      (article64.expected .negated .established .negated .undetermined).additionalConsequence =
        .undetermined ∧
      (article64.expected .negated .negated .established .established).personnelFine =
        none ∧
      (article64.expected .negated .negated .established .established).additionalConsequence =
        .negated :=
  by
  decide
@[legal_model] def article65Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 65 "1"
        "违反本法第二十八条规定，开展网络安全认证、检测、风险评估等活动，或者向社会发布系统漏洞、计算机病毒、网络攻击、网络侵入等网络安全信息的，由有关主管部门责令改正，给予警告，可以处一万元以上十万元以下罚款；拒不改正或者情节严重的，处十万元以上一百万元以下罚款，并可以责令暂停相关业务、停业整顿、关闭网站或者应用程序、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "违反第二十八条规定开展网络安全认证、检测、风险评估等活动，或者向社会发布网络安全信息时，可以处一万元以上十万元以下罚款；拒不改正或者情节严重时，处十万元以上一百万元以下罚款、责任人员一万元以上十万元以下，并触发可以责令暂停相关业务、停业整顿、关闭网站或者应用程序、吊销相关业务许可证或者吊销营业执照。"
     scopeNote := "只核第65条第1款罚款区间与附加措施触发；责令改正、给予警告不在本结论内，一般档「可以处」与附加措施择一裁量不在结论内；两类行为与拒不改正、情节严重均逐项独立入参，均被否定时为一般档、责任人员罚款无结果且附加触发不成立，加重情形未定且无一确立时区间无结果、附加触发未定。"
     externalFacts := ["是否违反本法第二十八条规定，开展网络安全认证、检测、风险评估等活动",
       "是否违反本法第二十八条规定，向社会发布系统漏洞、计算机病毒、网络攻击、网络侵入等网络安全信息",
       "是否拒不改正",
       "是否情节严重"] },
   fun conduct1 conduct2 refuse serious =>
     let gate := conduct1.or conduct2
     ⟨match gate, refuse, serious with
      | .established, .negated, .negated => some ⟨1000000, 10000000⟩
      | .established, .established, _ => some ⟨10000000, 100000000⟩
      | .established, _, .established => some ⟨10000000, 100000000⟩
      | _, _, _ => none,
      match gate, refuse, serious with
      | .established, .established, _ => some ⟨1000000, 10000000⟩
      | .established, _, .established => some ⟨1000000, 10000000⟩
      | _, _, _ => none,
      gate.and (refuse.or serious)⟩⟩
theorem article65Paragraph1_tiers_adjoin :
    (article65Paragraph1.expected .established .undetermined .negated .negated).unitFine =
        some ⟨1000000, 10000000⟩ ∧
      (article65Paragraph1.expected .established .undetermined .negated .negated).personnelFine =
        none ∧
      (article65Paragraph1.expected .undetermined .established .established .undetermined).unitFine =
        some ⟨10000000, 100000000⟩ ∧
      (article65Paragraph1.expected .undetermined .established .undetermined .established).additionalConsequence =
        .established ∧
      (10000000 : Nat) = 10000000 :=
  by
  decide
theorem article65Paragraph1_gates :
    (article65Paragraph1.expected .negated .negated .established .established).unitFine = none ∧
      (article65Paragraph1.expected .undetermined .negated .established .established).unitFine = none ∧
      (article65Paragraph1.expected .established .negated .undetermined .negated).unitFine = none ∧
      (article65Paragraph1.expected .established .negated .undetermined .negated).additionalConsequence = .undetermined ∧
      (article65Paragraph1.expected .established .negated .negated .negated).additionalConsequence = .negated :=
  by
  decide
theorem article65Paragraph1_unit_fine_characterization (conduct1 conduct2 refuse serious : FactStatus) (range : FineRange) :
    (article65Paragraph1.expected conduct1 conduct2 refuse serious).unitFine = some range ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        ((refuse = .negated ∧ serious = .negated ∧
            range = ⟨1000000, 10000000⟩) ∨
          ((refuse = .established ∨ serious = .established) ∧
            range = ⟨10000000, 100000000⟩)) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article65Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
theorem article65Paragraph1_additional_iff (conduct1 conduct2 refuse serious : FactStatus) :
    (article65Paragraph1.expected conduct1 conduct2 refuse serious).additionalConsequence =
        .established ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        (refuse = .established ∨ serious = .established) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article65Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
theorem article65Paragraph1_personnel_fine_characterization (conduct1 conduct2 refuse serious : FactStatus) (range : FineRange) :
    (article65Paragraph1.expected conduct1 conduct2 refuse serious).personnelFine = some range ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        (refuse = .established ∨ serious = .established) ∧
        range = ⟨1000000, 10000000⟩ :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article65Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
theorem article65Paragraph1_additional_negated_iff (conduct1 conduct2 refuse serious : FactStatus) :
    (article65Paragraph1.expected conduct1 conduct2 refuse serious).additionalConsequence =
        .negated ↔
      (conduct1 = .negated ∧ conduct2 = .negated) ∨
        (refuse = .negated ∧ serious = .negated) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article65Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
theorem article65Paragraph1_additional_undetermined_iff (conduct1 conduct2 refuse serious : FactStatus) :
    (article65Paragraph1.expected conduct1 conduct2 refuse serious).additionalConsequence =
        .undetermined ↔
      ¬ ((conduct1 = .established ∨ conduct2 = .established) ∧
          (refuse = .established ∨ serious = .established)) ∧
        ¬ ((conduct1 = .negated ∧ conduct2 = .negated) ∨
          (refuse = .negated ∧ serious = .negated)) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases refuse <;> cases serious <;> simp [article65Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
theorem article65Paragraph1_review_counterexamples :
    article65Paragraph1.expected .negated .established .negated .established =
        ⟨some ⟨10000000, 100000000⟩, some ⟨1000000, 10000000⟩, .established⟩ ∧
      (article65Paragraph1.expected .established .negated .negated .undetermined).additionalConsequence =
        .undetermined ∧
      (article65Paragraph1.expected .established .negated .negated .undetermined).personnelFine =
        none ∧
      (article65Paragraph1.expected .negated .negated .established .established).personnelFine =
        none :=
  by
  decide
@[legal_model] def article65Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 65 "2"
        "有前款行为，造成本法第六十一条第三款规定的后果的，依照该款规定处罚。"
     methods := [.literal]
     conclusion := "有第65条第1款行为并造成第六十一条第三款规定的后果时，触发依照第六十一条第三款规定处罚。"
     scopeNote := "只核第65条第2款转致处罚触发；具体罚款区间见第61条第3款模型，不在本结论内重复。"
     externalFacts := ["是否有第65条第1款行为",
       "是否造成本法第六十一条第三款规定的后果"] },
   fun prior consequence => prior.and consequence⟩
theorem article65Paragraph2_established :
    article65Paragraph2.expected .established .established = .established :=
  by
  decide
theorem article65Paragraph2_gates :
    article65Paragraph2.expected .negated .established = .negated ∧
      article65Paragraph2.expected .established .negated = .negated ∧
      article65Paragraph2.expected .undetermined .established = .undetermined ∧
      article65Paragraph2.expected .established .undetermined = .undetermined :=
  by
  decide
theorem article65Paragraph2_established_iff (prior consequence : FactStatus) :
    article65Paragraph2.expected prior consequence = .established ↔
      prior = .established ∧ consequence = .established :=
  by
  cases prior <;> cases consequence <;> simp [article65Paragraph2, FactStatus.and, eq_comm]
theorem article65Paragraph2_negated_iff (prior consequence : FactStatus) :
    article65Paragraph2.expected prior consequence = .negated ↔
      prior = .negated ∨ consequence = .negated :=
  by
  cases prior <;> cases consequence <;> simp [article65Paragraph2, FactStatus.and, eq_comm]
theorem article65Paragraph2_undetermined_iff (prior consequence : FactStatus) :
    article65Paragraph2.expected prior consequence = .undetermined ↔
      ¬ (prior = .established ∧ consequence = .established) ∧
        ¬ (prior = .negated ∨ consequence = .negated) :=
  by
  cases prior <;> cases consequence <;> simp [article65Paragraph2, FactStatus.and, eq_comm]
@[legal_model] def article66Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → DetentionResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 66 "1"
        "违反本法第二十九条规定，从事危害网络安全的活动，或者提供专门用于从事危害网络安全活动的程序、工具，或者为他人从事危害网络安全的活动提供技术支持、广告推广、支付结算等帮助，尚不构成犯罪的，由公安机关没收违法所得，处五日以下拘留，可以并处五万元以上五十万元以下罚款；情节较重的，处五日以上十五日以下拘留，可以并处十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "违反第二十九条规定从事危害网络安全活动、提供专门程序工具或者提供帮助，尚不构成犯罪时，处五日以下拘留并可以并处五万元以上五十万元以下罚款；情节较重时，处五日以上十五日以下拘留并可以并处十万元以上一百万元以下罚款。"
     scopeNote := "只核第66条第1款拘留日数区间与可以并处罚款区间；没收违法所得不在本结论内，是否并处罚款的裁量不在结论内，拘留下限记零只表示上限档；三类行为逐项独立入参，尚不构成犯罪为门控，情节较重未定时两项区间均无结果，不把未定当作不较重。"
     externalFacts := ["是否违反本法第二十九条规定，从事危害网络安全的活动",
       "是否违反本法第二十九条规定，提供专门用于从事危害网络安全活动的程序、工具",
       "是否违反本法第二十九条规定，为他人从事危害网络安全的活动提供技术支持、广告推广、支付结算等帮助",
       "是否尚不构成犯罪",
       "是否情节较重"] },
   fun conduct1 conduct2 conduct3 notCrime heavier =>
     let gate := ((conduct1.or conduct2).or conduct3).and notCrime
     ⟨match gate, heavier with
      | .established, .negated => some ⟨0, 5⟩
      | .established, .established => some ⟨5, 15⟩
      | _, _ => none,
      match gate, heavier with
      | .established, .negated => some ⟨5000000, 50000000⟩
      | .established, .established => some ⟨10000000, 100000000⟩
      | _, _ => none⟩⟩
theorem article66Paragraph1_tiers_adjoin :
    (article66Paragraph1.expected .established .undetermined .undetermined .established .negated).detentionDays =
        some ⟨0, 5⟩ ∧
      (article66Paragraph1.expected .undetermined .established .undetermined .established .negated).fine =
        some ⟨5000000, 50000000⟩ ∧
      (article66Paragraph1.expected .undetermined .undetermined .established .established .established).detentionDays =
        some ⟨5, 15⟩ ∧
      (article66Paragraph1.expected .undetermined .undetermined .established .established .established).fine =
        some ⟨10000000, 100000000⟩ ∧
      (5 : Nat) = 5 :=
  by
  decide
theorem article66Paragraph1_gates :
    (article66Paragraph1.expected .established .negated .negated .negated .established).detentionDays = none ∧
      (article66Paragraph1.expected .established .negated .negated .undetermined .established).fine = none ∧
      (article66Paragraph1.expected .established .negated .negated .established .undetermined).detentionDays = none ∧
      (article66Paragraph1.expected .negated .negated .negated .established .established).fine = none :=
  by
  decide
theorem article66Paragraph1_detention_characterization (conduct1 conduct2 conduct3 notCrime heavier : FactStatus)
    (range : FineRange) :
    (article66Paragraph1.expected conduct1 conduct2 conduct3 notCrime heavier).detentionDays =
        some range ↔
      (conduct1 = .established ∨ conduct2 = .established ∨
          conduct3 = .established) ∧
        notCrime = .established ∧
        ((heavier = .negated ∧ range = ⟨0, 5⟩) ∨
          (heavier = .established ∧ range = ⟨5, 15⟩)) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases notCrime <;> cases heavier <;> simp [article66Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
theorem article66Paragraph1_fine_characterization (conduct1 conduct2 conduct3 notCrime heavier : FactStatus)
    (range : FineRange) :
    (article66Paragraph1.expected conduct1 conduct2 conduct3 notCrime heavier).fine =
        some range ↔
      (conduct1 = .established ∨ conduct2 = .established ∨
          conduct3 = .established) ∧
        notCrime = .established ∧
        ((heavier = .negated ∧ range = ⟨5000000, 50000000⟩) ∨
          (heavier = .established ∧ range = ⟨10000000, 100000000⟩)) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases notCrime <;> cases heavier <;> simp [article66Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
@[legal_model] def article66Paragraph2 :
    LegalModel (FactStatus → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 66 "2"
        "单位有前款行为的，由公安机关没收违法所得，处十万元以上一百万元以下罚款，并对直接负责的主管人员和其他直接责任人员依照前款规定处罚。"
     methods := [.literal]
     conclusion := "单位有第66条第1款行为时，处十万元以上一百万元以下罚款，并触发对直接负责的主管人员和其他直接责任人员依照前款规定处罚。"
     scopeNote := "只核第66条第2款单位罚款区间与责任人员转致处罚触发；没收违法所得不在本结论内，责任人员具体拘留与罚款见第66条第1款模型。"
     externalFacts := ["单位是否有第66条第1款行为"] },
   fun conduct =>
     ⟨match conduct with
      | .established => some ⟨10000000, 100000000⟩
      | _ => none,
      none,
      conduct⟩⟩
theorem article66Paragraph2_established :
    (article66Paragraph2.expected .established).unitFine =
        some ⟨10000000, 100000000⟩ ∧
      (article66Paragraph2.expected .established).personnelFine = none ∧
      (article66Paragraph2.expected .established).additionalConsequence = .established :=
  by
  decide
theorem article66Paragraph2_gates :
    (article66Paragraph2.expected .negated).unitFine = none ∧
      (article66Paragraph2.expected .negated).additionalConsequence = .negated ∧
      (article66Paragraph2.expected .undetermined).unitFine = none ∧
      (article66Paragraph2.expected .undetermined).additionalConsequence = .undetermined :=
  by
  decide
theorem article66Paragraph2_unit_fine_characterization (conduct : FactStatus) (range : FineRange) :
    (article66Paragraph2.expected conduct).unitFine = some range ↔
      conduct = .established ∧ range = ⟨10000000, 100000000⟩ :=
  by
  cases conduct <;> simp [article66Paragraph2, eq_comm]
theorem article66Paragraph2_additional_iff (conduct : FactStatus) :
    (article66Paragraph2.expected conduct).additionalConsequence = .established ↔
      conduct = .established :=
  by
  cases conduct <;> simp [article66Paragraph2, eq_comm]
theorem article66Paragraph2_personnel_fine_none (conduct : FactStatus) :
    (article66Paragraph2.expected conduct).personnelFine = none :=
  by
  cases conduct <;> simp [article66Paragraph2]
theorem article66Paragraph2_additional_negated_iff (conduct : FactStatus) :
    (article66Paragraph2.expected conduct).additionalConsequence = .negated ↔
      conduct = .negated :=
  by
  cases conduct <;> simp [article66Paragraph2, eq_comm]
theorem article66Paragraph2_additional_undetermined_iff (conduct : FactStatus) :
    (article66Paragraph2.expected conduct).additionalConsequence = .undetermined ↔
      conduct = .undetermined :=
  by
  cases conduct <;> simp [article66Paragraph2]
@[legal_model] def article66Paragraph3 :
    LegalModel (FactStatus → FactStatus → BanResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 66 "3"
        "违反本法第二十九条规定，受到治安管理处罚的人员，五年内不得从事网络安全管理和网络运营关键岗位的工作；受到刑事处罚的人员，终身不得从事网络安全管理和网络运营关键岗位的工作。"
     methods := [.literal]
     conclusion := "违反第二十九条规定受到治安管理处罚的人员，五年内不得从事网络安全管理和网络运营关键岗位的工作；受到刑事处罚的人员，终身不得从事网络安全管理和网络运营关键岗位的工作。"
     scopeNote := "只核第66条第3款五年与终身两项从业禁止触发；两类受处罚情形逐项独立入参，五年期间起算不在本结论内。"
     externalFacts := ["是否违反本法第二十九条规定并受到治安管理处罚",
       "是否违反本法第二十九条规定并受到刑事处罚"] },
   fun adminPenalty criminalPenalty => ⟨adminPenalty, criminalPenalty⟩⟩
theorem article66Paragraph3_each_independent :
    article66Paragraph3.expected .established .undetermined =
        ⟨.established, .undetermined⟩ ∧
      article66Paragraph3.expected .undetermined .established =
        ⟨.undetermined, .established⟩ :=
  by
  decide
theorem article66Paragraph3_gates :
    article66Paragraph3.expected .negated .negated = ⟨.negated, .negated⟩ ∧
      (article66Paragraph3.expected .undetermined .negated).fiveYearBan = .undetermined ∧
      (article66Paragraph3.expected .negated .undetermined).lifetimeBan = .undetermined :=
  by
  decide
theorem article66Paragraph3_five_year_ban_iff (adminPenalty criminalPenalty : FactStatus) :
    (article66Paragraph3.expected adminPenalty criminalPenalty).fiveYearBan =
        .established ↔ adminPenalty = .established :=
  by
  cases adminPenalty <;> cases criminalPenalty <;> simp [article66Paragraph3, eq_comm]
theorem article66Paragraph3_lifetime_ban_iff (adminPenalty criminalPenalty : FactStatus) :
    (article66Paragraph3.expected adminPenalty criminalPenalty).lifetimeBan =
        .established ↔ criminalPenalty = .established :=
  by
  cases adminPenalty <;> cases criminalPenalty <;> simp [article66Paragraph3, eq_comm]
theorem article66Paragraph3_five_year_ban_negated_iff (adminPenalty criminalPenalty : FactStatus) :
    (article66Paragraph3.expected adminPenalty criminalPenalty).fiveYearBan =
        .negated ↔ adminPenalty = .negated :=
  by
  cases adminPenalty <;> cases criminalPenalty <;> simp [article66Paragraph3, eq_comm]
theorem article66Paragraph3_five_year_ban_undetermined_iff (adminPenalty criminalPenalty : FactStatus) :
    (article66Paragraph3.expected adminPenalty criminalPenalty).fiveYearBan =
        .undetermined ↔ adminPenalty = .undetermined :=
  by
  cases adminPenalty <;> cases criminalPenalty <;> simp [article66Paragraph3]
theorem article66Paragraph3_lifetime_ban_negated_iff (adminPenalty criminalPenalty : FactStatus) :
    (article66Paragraph3.expected adminPenalty criminalPenalty).lifetimeBan =
        .negated ↔ criminalPenalty = .negated :=
  by
  cases adminPenalty <;> cases criminalPenalty <;> simp [article66Paragraph3, eq_comm]
theorem article66Paragraph3_lifetime_ban_undetermined_iff (adminPenalty criminalPenalty : FactStatus) :
    (article66Paragraph3.expected adminPenalty criminalPenalty).lifetimeBan =
        .undetermined ↔ criminalPenalty = .undetermined :=
  by
  cases adminPenalty <;> cases criminalPenalty <;> simp [article66Paragraph3]
@[legal_model] def article68Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → DetentionResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 68 "1"
        "违反本法第四十八条规定，设立用于实施违法犯罪活动的网站、通讯群组，或者利用网络发布涉及实施违法犯罪活动的信息，尚不构成犯罪的，由公安机关处五日以下拘留，可以并处一万元以上十万元以下罚款；情节较重的，处五日以上十五日以下拘留，可以并处五万元以上五十万元以下罚款。关闭用于实施违法犯罪活动的网站、通讯群组。"
     methods := [.literal]
     conclusion := "违反第四十八条规定设立用于实施违法犯罪活动的网站、通讯群组，或者利用网络发布涉及实施违法犯罪活动的信息，尚不构成犯罪时，处五日以下拘留并可以并处一万元以上十万元以下罚款；情节较重时，处五日以上十五日以下拘留并可以并处五万元以上五十万元以下罚款。"
     scopeNote := "只核第68条第1款拘留日数区间与可以并处罚款区间；关闭网站、通讯群组不在本结论内，是否并处罚款的裁量不在结论内，拘留下限记零只表示上限档；两类行为逐项独立入参，尚不构成犯罪为门控，情节较重未定时两项区间均无结果。"
     externalFacts := ["是否违反本法第四十八条规定，设立用于实施违法犯罪活动的网站、通讯群组",
       "是否违反本法第四十八条规定，利用网络发布涉及实施违法犯罪活动的信息",
       "是否尚不构成犯罪",
       "是否情节较重"] },
   fun conduct1 conduct2 notCrime heavier =>
     let gate := (conduct1.or conduct2).and notCrime
     ⟨match gate, heavier with
      | .established, .negated => some ⟨0, 5⟩
      | .established, .established => some ⟨5, 15⟩
      | _, _ => none,
      match gate, heavier with
      | .established, .negated => some ⟨1000000, 10000000⟩
      | .established, .established => some ⟨5000000, 50000000⟩
      | _, _ => none⟩⟩
theorem article68Paragraph1_tiers_adjoin :
    (article68Paragraph1.expected .established .undetermined .established .negated).detentionDays =
        some ⟨0, 5⟩ ∧
      (article68Paragraph1.expected .undetermined .established .established .negated).fine =
        some ⟨1000000, 10000000⟩ ∧
      (article68Paragraph1.expected .established .undetermined .established .established).detentionDays =
        some ⟨5, 15⟩ ∧
      (article68Paragraph1.expected .undetermined .established .established .established).fine =
        some ⟨5000000, 50000000⟩ ∧
      (5 : Nat) = 5 :=
  by
  decide
theorem article68Paragraph1_gates :
    (article68Paragraph1.expected .established .negated .negated .established).detentionDays = none ∧
      (article68Paragraph1.expected .established .negated .undetermined .established).fine = none ∧
      (article68Paragraph1.expected .established .negated .established .undetermined).detentionDays = none ∧
      (article68Paragraph1.expected .negated .negated .established .established).fine = none :=
  by
  decide
theorem article68Paragraph1_detention_characterization (conduct1 conduct2 notCrime heavier : FactStatus)
    (range : FineRange) :
    (article68Paragraph1.expected conduct1 conduct2 notCrime heavier).detentionDays =
        some range ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        notCrime = .established ∧
        ((heavier = .negated ∧ range = ⟨0, 5⟩) ∨
          (heavier = .established ∧ range = ⟨5, 15⟩)) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases notCrime <;> cases heavier <;> simp [article68Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
theorem article68Paragraph1_fine_characterization (conduct1 conduct2 notCrime heavier : FactStatus)
    (range : FineRange) :
    (article68Paragraph1.expected conduct1 conduct2 notCrime heavier).fine =
        some range ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        notCrime = .established ∧
        ((heavier = .negated ∧ range = ⟨1000000, 10000000⟩) ∨
          (heavier = .established ∧ range = ⟨5000000, 50000000⟩)) :=
  by
  cases conduct1 <;> cases conduct2 <;> cases notCrime <;> cases heavier <;> simp [article68Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
@[legal_model] def article68Paragraph2 :
    LegalModel (FactStatus → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 68 "2"
        "单位有前款行为的，由公安机关处十万元以上五十万元以下罚款，并对直接负责的主管人员和其他直接责任人员依照前款规定处罚。"
     methods := [.literal]
     conclusion := "单位有第68条第1款行为时，处十万元以上五十万元以下罚款，并触发对直接负责的主管人员和其他直接责任人员依照前款规定处罚。"
     scopeNote := "只核第68条第2款单位罚款区间与责任人员转致处罚触发；责任人员具体拘留与罚款见第68条第1款模型。"
     externalFacts := ["单位是否有第68条第1款行为"] },
   fun conduct =>
     ⟨match conduct with
      | .established => some ⟨10000000, 50000000⟩
      | _ => none,
      none,
      conduct⟩⟩
theorem article68Paragraph2_established :
    (article68Paragraph2.expected .established).unitFine =
        some ⟨10000000, 50000000⟩ ∧
      (article68Paragraph2.expected .established).personnelFine = none ∧
      (article68Paragraph2.expected .established).additionalConsequence = .established :=
  by
  decide
theorem article68Paragraph2_gates :
    (article68Paragraph2.expected .negated).unitFine = none ∧
      (article68Paragraph2.expected .negated).additionalConsequence = .negated ∧
      (article68Paragraph2.expected .undetermined).unitFine = none ∧
      (article68Paragraph2.expected .undetermined).additionalConsequence = .undetermined :=
  by
  decide
theorem article68Paragraph2_unit_fine_characterization (conduct : FactStatus) (range : FineRange) :
    (article68Paragraph2.expected conduct).unitFine = some range ↔
      conduct = .established ∧ range = ⟨10000000, 50000000⟩ :=
  by
  cases conduct <;> simp [article68Paragraph2, eq_comm]
theorem article68Paragraph2_additional_iff (conduct : FactStatus) :
    (article68Paragraph2.expected conduct).additionalConsequence = .established ↔
      conduct = .established :=
  by
  cases conduct <;> simp [article68Paragraph2, eq_comm]
theorem article68Paragraph2_personnel_fine_none (conduct : FactStatus) :
    (article68Paragraph2.expected conduct).personnelFine = none :=
  by
  cases conduct <;> simp [article68Paragraph2]
theorem article68Paragraph2_additional_negated_iff (conduct : FactStatus) :
    (article68Paragraph2.expected conduct).additionalConsequence = .negated ↔
      conduct = .negated :=
  by
  cases conduct <;> simp [article68Paragraph2, eq_comm]
theorem article68Paragraph2_additional_undetermined_iff (conduct : FactStatus) :
    (article68Paragraph2.expected conduct).additionalConsequence = .undetermined ↔
      conduct = .undetermined :=
  by
  cases conduct <;> simp [article68Paragraph2]
@[legal_model] def article69Paragraph2 :
    LegalModel (FactStatus → FactStatus → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 69 "2"
        "有前款行为，造成特别严重影响、特别严重后果的，由有关主管部门处二百万元以上一千万元以下罚款，责令暂停相关业务、停业整顿、关闭网站或者应用程序、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处二十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "有第69条第1款行为并造成特别严重影响、特别严重后果时，处二百万元以上一千万元以下罚款、责任人员二十万元以上一百万元以下，并触发责令暂停相关业务、停业整顿、关闭网站或者应用程序、吊销相关业务许可证或者吊销营业执照。"
     scopeNote := "只核第69条第2款罚款区间与附加措施触发；第69条第1款镜像规范层原文截断（止于「关」字），本专题不建模第1款，前款行为由外部事实给出并待镜像补齐后另行建模；附加措施择一裁量不在结论内。"
     externalFacts := ["是否有第69条第1款行为",
       "是否造成特别严重影响、特别严重后果"] },
   fun prior especially =>
     ⟨match prior.and especially with
      | .established => some ⟨200000000, 1000000000⟩
      | _ => none,
      match prior.and especially with
      | .established => some ⟨20000000, 100000000⟩
      | _ => none,
      prior.and especially⟩⟩
theorem article69Paragraph2_established :
    (article69Paragraph2.expected .established .established).unitFine =
        some ⟨200000000, 1000000000⟩ ∧
      (article69Paragraph2.expected .established .established).personnelFine =
        some ⟨20000000, 100000000⟩ ∧
      (article69Paragraph2.expected .established .established).additionalConsequence =
        .established :=
  by
  decide
theorem article69Paragraph2_gates :
    (article69Paragraph2.expected .negated .established).unitFine = none ∧
      (article69Paragraph2.expected .established .negated).unitFine = none ∧
      (article69Paragraph2.expected .undetermined .established).additionalConsequence = .undetermined ∧
      (article69Paragraph2.expected .established .undetermined).personnelFine = none :=
  by
  decide
theorem article69Paragraph2_unit_fine_characterization (prior especially : FactStatus) (range : FineRange) :
    (article69Paragraph2.expected prior especially).unitFine = some range ↔
      prior = .established ∧ especially = .established ∧
        range = ⟨200000000, 1000000000⟩ :=
  by
  cases prior <;> cases especially <;> simp [article69Paragraph2, FactStatus.and, eq_comm]
theorem article69Paragraph2_additional_iff (prior especially : FactStatus) :
    (article69Paragraph2.expected prior especially).additionalConsequence =
        .established ↔
      prior = .established ∧ especially = .established :=
  by
  cases prior <;> cases especially <;> simp [article69Paragraph2, FactStatus.and, eq_comm]
theorem article69Paragraph2_personnel_fine_characterization (prior especially : FactStatus) (range : FineRange) :
    (article69Paragraph2.expected prior especially).personnelFine = some range ↔
      prior = .established ∧ especially = .established ∧
        range = ⟨20000000, 100000000⟩ :=
  by
  cases prior <;> cases especially <;> simp [article69Paragraph2, FactStatus.and, eq_comm]
theorem article69Paragraph2_additional_negated_iff (prior especially : FactStatus) :
    (article69Paragraph2.expected prior especially).additionalConsequence =
        .negated ↔
      prior = .negated ∨ especially = .negated :=
  by
  cases prior <;> cases especially <;> simp [article69Paragraph2, FactStatus.and, eq_comm]
theorem article69Paragraph2_additional_undetermined_iff (prior especially : FactStatus) :
    (article69Paragraph2.expected prior especially).additionalConsequence =
        .undetermined ↔
      ¬ (prior = .established ∧ especially = .established) ∧
        ¬ (prior = .negated ∨ especially = .negated) :=
  by
  cases prior <;> cases especially <;> simp [article69Paragraph2, FactStatus.and, eq_comm]
theorem article69Paragraph2_review_counterexamples :
    article69Paragraph2.expected .negated .established =
        ⟨none, none, .negated⟩ ∧
      (article69Paragraph2.expected .undetermined .established).additionalConsequence =
        .undetermined ∧
      (article69Paragraph2.expected .undetermined .established).personnelFine = none ∧
      (article69Paragraph2.expected .established .undetermined).additionalConsequence =
        .undetermined :=
  by
  decide
@[legal_model] def article69Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 69 "3"
        "电子信息发送服务提供者、应用软件下载服务提供者，不履行本法第五十条第二款规定的安全管理义务的，依照前两款规定处罚。"
     methods := [.literal]
     conclusion := "电子信息发送服务提供者、应用软件下载服务提供者不履行第五十条第二款规定的安全管理义务时，触发依照第69条前两款规定处罚。"
     scopeNote := "只核第69条第3款转致处罚触发；两类提供者逐项独立入参，具体处罚见第69条第1款（镜像截断未建模）与第2款模型。"
     externalFacts := ["是否为电子信息发送服务提供者",
       "是否为应用软件下载服务提供者",
       "是否不履行本法第五十条第二款规定的安全管理义务"] },
   fun provider1 provider2 nonperformance => (provider1.or provider2).and nonperformance⟩
theorem article69Paragraph3_each_provider_independent :
    article69Paragraph3.expected .established .undetermined .established = .established ∧
      article69Paragraph3.expected .undetermined .established .established = .established :=
  by
  decide
theorem article69Paragraph3_gates :
    article69Paragraph3.expected .negated .negated .established = .negated ∧
      article69Paragraph3.expected .established .negated .negated = .negated ∧
      article69Paragraph3.expected .undetermined .negated .established = .undetermined ∧
      article69Paragraph3.expected .established .negated .undetermined = .undetermined :=
  by
  decide
theorem article69Paragraph3_established_iff (provider1 provider2 nonperformance : FactStatus) :
    article69Paragraph3.expected provider1 provider2 nonperformance = .established ↔
      (provider1 = .established ∨ provider2 = .established) ∧
        nonperformance = .established :=
  by
  cases provider1 <;> cases provider2 <;> cases nonperformance <;> simp [article69Paragraph3, FactStatus.and, FactStatus.or, eq_comm]
theorem article69Paragraph3_negated_iff (provider1 provider2 nonperformance : FactStatus) :
    article69Paragraph3.expected provider1 provider2 nonperformance = .negated ↔
      (provider1 = .negated ∧ provider2 = .negated) ∨ nonperformance = .negated :=
  by
  cases provider1 <;> cases provider2 <;> cases nonperformance <;> simp [article69Paragraph3, FactStatus.and, FactStatus.or, eq_comm]
theorem article69Paragraph3_undetermined_iff (provider1 provider2 nonperformance : FactStatus) :
    article69Paragraph3.expected provider1 provider2 nonperformance = .undetermined ↔
      ¬ ((provider1 = .established ∨ provider2 = .established) ∧
          nonperformance = .established) ∧
        ¬ ((provider1 = .negated ∧ provider2 = .negated) ∨
          nonperformance = .negated) :=
  by
  cases provider1 <;> cases provider2 <;> cases nonperformance <;> simp [article69Paragraph3, FactStatus.and, FactStatus.or, eq_comm]
end CnLaw.Semantics.Cybersecurity.PenaltyTiers
