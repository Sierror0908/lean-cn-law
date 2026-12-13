import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国消防救援衔条例》消防员衔级与批准权限
2018年10月26日通过，第28条规定自2018年10月27日起施行，版别键取施行日。
应急管理部转载中国人大网 https://www.mem.gov.cn/fw/flfgbz/201810/t20181026_231786.shtml
第9条分等，第17、21条分别查首次授予和晋升目标衔，第25条按原衔处理处分。
仅涉及消防员序列，不判定个人授衔资格、年限或实际批准行为。
-/

namespace CnLaw.Semantics.FireRescueRank
open CnLaw

/-! ## 第九条 -/

@[legal_model] inductive Rank where
  | chief1 | chief2 | chief3  -- 一级至三级消防长
  | grade1 | grade2 | grade3 | grade4 | probationary  -- 一级至四级消防士、预备消防士
  deriving DecidableEq, Repr

@[legal_model] inductive Tier where
  | senior | intermediate | junior
  deriving DecidableEq, Repr

@[legal_model] def tier : Rank → Tier
  | .chief1 | .chief2 | .chief3 => .senior
  | .grade1 | .grade2 => .intermediate
  | .grade3 | .grade4 | .probationary => .junior

@[legal_source] def art9 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-27", ⟨9, 0⟩, "1"⟩
  quotation := "消防员消防救援衔设下列三等八级：\n（一）高级消防员：一级消防长、二级消防长、三级消防长；\n（二）中级消防员：一级消防士、二级消防士；\n（三）初级消防员：三级消防士、四级消防士、预备消防士。"

@[legal_model] def tierBinding : LegalModel (Rank → Tier) :=
  ⟨{ source := art9, methods := [.literal]
     conclusion := "依三项列举，三种消防长列高级，一、二级消防士列中级，其余三衔列初级。"
     scopeNote := "仅消防员，分等不决定个人应授衔级。"
     assumptions := ["八个构造子分别表示八个法定衔级。"] }, tier⟩

theorem tier_partition (r : Rank) :
    (tier r = .senior ↔ r = .chief1 ∨ r = .chief2 ∨ r = .chief3) ∧
    (tier r = .intermediate ↔ r = .grade1 ∨ r = .grade2) ∧
    (tier r = .junior ↔ r = .grade3 ∨ r = .grade4 ∨ r = .probationary) := by
  cases r <;> decide

/-! ## 第十七条、第二十一条 -/

/-- 表示法条列出的正职领导类别。第一类保留两机构并列原文，不推定会签。 -/
@[legal_model] inductive Authority where
  | commandHead  -- 国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导
  | corpsHead    -- 总队级单位正职领导
  | detachmentHead  -- 支队级单位正职领导
  deriving DecidableEq, Repr

@[legal_model] def initial (r : Rank) : Authority :=
  match tier r with
  | .senior => .commandHead
  | .intermediate | .junior => .corpsHead

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-27", ⟨17, 0⟩, "1"⟩
  quotation := "首次授予消防员消防救援衔，按照下列规定的权限予以批准：\n（一）授予一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；\n（二）授予一级消防士、二级消防士、三级消防士、四级消防士、预备消防士，由总队级单位正职领导批准。"

@[legal_model] def initialBinding : LegalModel (Rank → Authority) :=
  ⟨{ source := art17, methods := [.literal, .systematic]
     conclusion := "首次授予高级消防员衔由第一项所列正职领导批准，其余五衔均由总队级单位正职领导批准。"
     scopeNote := "只查首次授予，不据此确定晋升权限。"
     supporting := [⟨art9, .relatedProvision, "同版第九条确定三等八级的对应关系。"⟩]
     externalFacts := ["拟授衔级、队伍归属及具体正职领导身份。"] }, initial⟩

theorem initial_partition (r : Rank) :
    (initial r = .commandHead ↔ r = .chief1 ∨ r = .chief2 ∨ r = .chief3) ∧
    (initial r = .corpsHead ↔ r = .grade1 ∨ r = .grade2 ∨ r = .grade3 ∨
      r = .grade4 ∨ r = .probationary) ∧ initial r ≠ .detachmentHead := by
  cases r <;> decide

/-- none 只表示第二十一条未列此目标衔。 -/
@[legal_model] def promotion (target : Rank) : Option Authority :=
  match tier target with
  | .senior => some .commandHead
  | .intermediate => some .corpsHead
  | .junior => if target = .probationary then none else some .detachmentHead

@[legal_source] def art21 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-27", ⟨21, 0⟩, "1"⟩
  quotation := "消防员消防救援衔晋升，按照下列规定的权限予以批准：\n（一）晋升为一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；\n（二）晋升为一级消防士、二级消防士，由总队级单位正职领导批准；\n（三）晋升为三级消防士、四级消防士，由支队级单位正职领导批准。"

@[legal_model] def promotionBinding : LegalModel (Rank → Option Authority) :=
  ⟨{ source := art21, methods := [.literal, .systematic]
     conclusion := "按晋升目标查权限，消防长、一二级消防士、三四级消防士分属三项，预备消防士未列。"
     scopeNote := "不以首次授予权限填补未列目标，不判断是否符合晋升条件。"
     supporting := [⟨art9, .relatedProvision, "同版第九条第三项还列有预备消防士。"⟩]
     externalFacts := ["拟晋升目标、队伍归属及具体正职领导身份。"] }, promotion⟩

theorem promotion_partition (r : Rank) :
    (promotion r = some .commandHead ↔ r = .chief1 ∨ r = .chief2 ∨ r = .chief3) ∧
    (promotion r = some .corpsHead ↔ r = .grade1 ∨ r = .grade2) ∧
    (promotion r = some .detachmentHead ↔ r = .grade3 ∨ r = .grade4) ∧
    (promotion r = none ↔ r = .probationary) := by
  cases r <;> decide

/-- 同一目标确有两种不同的明列权限，恰限于三、四级消防士。 -/
theorem distinct_authorities_iff (r : Rank) (a : Authority) :
    (promotion r = some a ∧ a ≠ initial r) ↔
    (r = .grade3 ∨ r = .grade4) ∧ a = .detachmentHead := by
  cases r <;> cases a <;> decide

theorem junior_boundary :
    initial .probationary = .corpsHead ∧ promotion .probationary = none ∧
    promotion .grade4 = some .detachmentHead ∧ promotion .grade3 ≠ some .corpsHead ∧
    promotion .grade2 = some .corpsHead := by decide

/-! ## 第二十五条 -/

@[legal_model] inductive Sanction where
  | demotion | removal | other
  deriving DecidableEq, Repr

@[legal_model] inductive Reduction where
  | outsideTrigger
  | exempt
  | required (original : Option Authority)
  deriving DecidableEq, Repr

/-- 原衔级批准权限未核定时仍保留降衔义务，不自行选用首次授予或晋升表。 -/
@[legal_model] def reduction (s : Sanction) (r : Rank) (original : Option Authority) : Reduction :=
  match s with
  | .other => .outsideTrigger
  | .demotion | .removal =>
    if r = .probationary then .exempt else .required original

@[legal_source] def art25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-27", ⟨25, 0⟩, "1"⟩
  quotation := "消防救援人员受到降级、撤职处分的，应当相应降低消防救援衔，降级的批准权限与原衔级的批准权限相同。"

@[legal_source] def art25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-27", ⟨25, 0⟩, "2"⟩
  quotation := "消防救援衔降级不适用于四级指挥员和预备消防士。"

@[legal_model] def reductionBinding : LegalModel (Sanction → Rank → Option Authority → Reduction) :=
  ⟨{ source := art25p1, methods := [.literal, .systematic]
     conclusion := "降级或撤职处分触发相应降衔，沿用原衔级批准权限。消防员序列中预备消防士除外。"
     scopeNote := "其他处分仅表示本款未触发。不推算降幅，四级指挥员不属消防员序列。"
     supporting := [⟨art25p2, .relatedProvision, "同条第二款排除两个最低衔。"⟩,
       ⟨art9, .relatedProvision, "同版消防员序列内只有预备消防士在例外中。"⟩,
       ⟨art17, .relatedProvision, "首次授予权限按原衔核对。"⟩,
       ⟨art21, .relatedProvision, "晋升权限对部分衔级与首次授予不同。"⟩]
     assumptions := ["原权限缺证以 none 表示，与不触发、豁免分开。"]
     externalFacts := ["已核定的处分种类、处分前衔级及原衔级法定批准权限。"] }, reduction⟩

theorem reduction_partition (s : Sanction) (r : Rank) (a b : Option Authority) :
    (reduction s r a = .required b ↔
      (s = .demotion ∨ s = .removal) ∧ r ≠ .probationary ∧ a = b) ∧
    (reduction s r a = .exempt ↔ s ≠ .other ∧ r = .probationary) ∧
    (reduction s r a = .outsideTrigger ↔ s = .other) := by
  cases s <;> cases r <;> simp [reduction]

theorem reduction_boundary :
    reduction .removal .probationary none = .exempt ∧
    reduction .removal .grade4 none = .required none ∧
    reduction .demotion .grade4 (promotion .grade4) = .required (some .detachmentHead) ∧
    reduction .demotion .grade4 (some (initial .grade4)) = .required (some .corpsHead) := by
  decide

end CnLaw.Semantics.FireRescueRank
