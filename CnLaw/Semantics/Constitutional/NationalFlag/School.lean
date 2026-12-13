import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国旗法》学校升挂与升旗仪式
2020-10-17 第二次修正，修正决定自 2021-01-01 施行。官方链接见双语 national-flag 分片。
先分算第六条第二款学校日常义务、第七条第一款节日义务，再依第十三条第二款
区分仍须升挂与可以不升挂。最后独立检查第十四条第四款一周结束时是否缺次。
只判断这些依据；未触发不表示禁止。事实均用三值，未查明不按否定处理。
-/

namespace CnLaw.Semantics.NationalFlag
open CnLaw CnLaw.Organization

/-- 学校身份及三种例外独立核定，同日可有多项例外。 -/
@[legal_model] def daily (school winter summer rest : FactStatus) : FactStatus :=
  school.and ((winter.or summer).or rest).not

@[legal_source] def art6p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_018", "2021-01-01", ⟨6, 0⟩, "2"⟩
  quotation := "学校除寒假、暑假和休息日外，应当每日升挂国旗。"

@[legal_model] def dailyRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art6p2, methods := [.literal]
     conclusion := "任一列明的例外即排除学校当日的常规升挂义务。"
     scopeNote := "限首句，不处理幼儿园参照适用或其他独立依据。"
     externalFacts := ["学校身份、当日是否寒假、暑假、休息日。"] }, daily⟩

theorem daily_iff (s w u r : FactStatus) :
    daily s w u r = .established ↔
      s = .established ∧ w = .negated ∧ u = .negated ∧ r = .negated := by
  rw [daily, FactStatus.and_eq_established_iff]
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [hn, FactStatus.or_eq_negated_iff, and_assoc]

/-- 重要节日、纪念日的两组主体。direct 指前组，conditional 指分号后组；
有条件只限定后组，学校身份本身不决定分组。 -/
@[legal_model] def festive (occasion direct conditional capable : FactStatus) : FactStatus :=
  occasion.and (direct.or (conditional.and capable))

@[legal_source] def art7p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_018", "2021-01-01", ⟨7, 0⟩, "1"⟩
  quotation := "国庆节、国际劳动节、元旦、春节和国家宪法日等重要节日、纪念日，各级国家机关、各人民团体以及大型广场、公园等公共活动场所应当升挂国旗；企业事业组织，村民委员会、居民委员会，居民院（楼、小区）有条件的应当升挂国旗。"

@[legal_model] def festiveRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art7p1, methods := [.literal]
     conclusion := "两组独立触发，后组须另具备升挂条件；不把重要节日、纪念日限定为五个。"
     scopeNote := "仅第一款，不推定学校当然属于事业组织。"
     externalFacts := ["日期是否属于本款、两组主体或场所归属、升挂条件。"] }, festive⟩

theorem festive_iff (o d c a : FactStatus) :
    festive o d c a = .established ↔
      o = .established ∧ (d = .established ∨ c = .established ∧ a = .established) := by
  have ho (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp only [festive, FactStatus.and_eq_established_iff, ho]

/-- 输入两项基础义务与恶劣天气。依次输出仍须升挂、可依天气例外不升挂。 -/
@[legal_model] def weather (regular special severe : FactStatus) : FactStatus × FactStatus :=
  let duty := regular.or special
  (duty.and severe.not, duty.and severe)

@[legal_source] def art13p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_018", "2021-01-01", ⟨13, 0⟩, "2"⟩
  quotation := "依照本法规定应当升挂国旗的，遇有恶劣天气，可以不升挂。"

@[legal_model] def weatherRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art13p2, methods := [.literal, .systematic]
     conclusion := "任一基础义务成立时，恶劣天气允许不升挂，仍可选择升挂。"
     scopeNote := "仅合并本专题两项依据，不推导仪式免除、具体时刻或责任。"
     supporting := [⟨art6p2, .relatedProvision, "学校常规日。"⟩, ⟨art7p1, .relatedProvision, "独立的节日依据。"⟩]
     externalFacts := ["当天是否遇有恶劣天气。"] }, weather⟩

/-- 覆盖两项义务及天气的全部三值组合，包括无基础义务和缺证。 -/
theorem weather_cases (r f b : FactStatus) :
    weather r f b = match b with
      | .established => (.negated, r.or f)
      | .negated => (r.or f, .negated)
      | .undetermined => if r = .negated ∧ f = .negated then (.negated, .negated)
                         else (.undetermined, .undetermined) := by
  cases r <;> cases f <;> cases b <;> decide

/-- 休息日即使与寒暑假重合，另具事业组织等后组资格且有条件时仍须核查节日义务。 -/
theorem rest_and_festival (w u b : FactStatus) :
    weather (daily .established w u .established)
      (festive .established .negated .established .established) b = (b.not, b) := by
  cases w <;> cases u <;> cases b <;> decide

/-- 仅判断学校一周结束时是否少于一次；none 是次数缺证。假期适用性独立核定。 -/
@[legal_model] def weeklyShortfall (school vacation : FactStatus) (count : Option Nat) : FactStatus :=
  (school.and vacation.not).and (match count with
    | none => .undetermined
    | some n => .ofBool (n == 0))

@[legal_source] def art14p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_018", "2021-01-01", ⟨14, 0⟩, "4"⟩
  quotation := "学校除假期外，每周举行一次升旗仪式。"

@[legal_model] def weeklyRule : LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := art14p4, methods := [.literal]
     conclusion := "学校非假期周零次可认定次数不足；单日休息或天气不直接决定整周结论。"
     scopeNote := "不判多次是否适当、仪式质量、责任或跨假期周如何划分。"
     assumptions := ["按已结束的一周计数，只检验不足一次。"]
     externalFacts := ["学校身份、该周是否适用假期例外、实际举行次数。"] }, weeklyShortfall⟩

theorem weekly_iff (s v : FactStatus) (n : Option Nat) :
    weeklyShortfall s v n = .established ↔
      s = .established ∧ v = .negated ∧ n = some 0 := by
  cases n with
  | none => cases s <;> cases v <;> decide
  | some k => cases k <;> cases s <;> cases v <;> simp [weeklyShortfall, FactStatus.and,
      FactStatus.not, FactStatus.ofBool]

theorem missing_count (s v : FactStatus) :
    weeklyShortfall s v none = if s = .negated ∨ v = .established then .negated
      else .undetermined := by
  cases s <;> cases v <;> decide

-- 同一学校在非假期周，日常升挂、节日条件、天气和周次数分别改变。
example : daily .established .negated .negated .negated = .established ∧
    daily .established .negated .negated .undetermined = .undetermined ∧
    festive .established .negated .established .negated = .negated ∧
    festive .established .established .negated .negated = .established ∧
    weather .established .negated .established = (.negated, .established) ∧
    weeklyShortfall .established .negated (some 0) = .established ∧
    weeklyShortfall .established .negated (some 1) = .negated ∧
    weeklyShortfall .established .established (some 0) = .negated := by decide

end CnLaw.Semantics.NationalFlag
