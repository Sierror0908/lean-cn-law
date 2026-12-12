/-!
# CnLaw.Semantics.Succession — 《中华人民共和国民法典》第六编（继承）及司法解释（一）形式化建模

本模块依据《中华人民共和国民法典》第六编（第1119条—第1163条）及
《最高人民法院关于适用〈中华人民共和国民法典〉继承编的解释（一）》（2020）构建严格可验证的继承推理引擎：

1. **正分母有理数份额代数 `Frac`**：完全自包含，无需外部数学库，内核级验证份额相加与均分；
2. **核心制度形式化与全称不变量证明**：
   - 第1123条继承优先级（遗赠扶养协议 > 遗嘱/遗赠 > 法定继承）；
   - 第1125条丧失继承权（2项绝对丧失 vs 3项宽恕恢复）；
   - 第1127/1128/1129/1130/1155/1160条法定继承全分配引擎（含直系代位继承树、第1129条丧偶儿媳/女婿、胎儿保留份、无人继承归国家/集体）；
   - **遗产守恒全称定理**（`statutory_shares_conserved`）：对**任意**家庭结构，全部继承人、胎儿预留份与收归国有/集体份额之和恒等于 `1`；
   - **顺序排斥定理**（`second_order_zero_when_first_order_present`）：存在有效第一顺序继承分支时，第二顺序继承人份额恒为 `0`；
   - **代位继承守恒定理**（`subrogation_per_stirpes_conserved`）：先死亡子女的所有直系代位继承人实得份额之和，恒等于被代位人原本应得的一份；
3. **条文模型、历史复核与候选规则**：
   - **第1121条第2款成对死亡推定**：`art1121_literal_none_iff` 刻画双方均无其他继承人的分支；`art1121_three_person_heir_scope_divergence` 比较两种“其他继承人”范围。
   - **第1142条第3款：只比较落款日期时，同日抵触遗嘱的先后未定**（`art1142_same_day_wills_no_unique_latest`）及补丁定理（`art1142_patched_strict_later_wins`、`art1142_patched_same_day_conflict_symmetric`）；
   - **第1124条沉默推定不对称**（`art1124_silence_asymmetry`）；
   - **第1128条代位继承递归深度不对称**（`art1128_subrogation_depth_asymmetry`）。
-/

namespace CnLaw.Semantics.Succession

/-- 自包含正分母有理数（表示遗产份额，避免浮点数舍入误差）。 -/
structure Frac where
  num : Nat
  den : Nat
  hden : 0 < den
  deriving Repr

namespace Frac

def zero : Frac := ⟨0, 1, by omega⟩
def one : Frac := ⟨1, 1, by omega⟩

def eqv (a b : Frac) : Prop :=
  a.num * b.den = b.num * a.den

instance : DecidableRel eqv := fun a b => inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def divNat (a : Frac) (n : Nat) (hn : 0 < n) : Frac :=
  ⟨a.num, a.den * n, Nat.mul_pos a.hden hn⟩

def mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def sum : List Frac → Frac
  | [] => zero
  | x :: xs => x.add (sum xs)

def ofNat (n : Nat) : Frac := ⟨n, 1, by omega⟩

theorem eqv_refl (a : Frac) : eqv a a := rfl

theorem eqv_symm {a b : Frac} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Frac} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : 0 < b.den := b.hden
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right hb hmul

theorem zero_add_eqv (a : Frac) : eqv (zero.add a) a := by
  unfold eqv add zero
  simp

theorem add_zero_right (a : Frac) : eqv (a.add zero) a := by
  unfold eqv add zero
  simp

theorem add_assoc_eqv (a b c : Frac) : eqv ((a.add b).add c) (a.add (b.add c)) := by
  unfold eqv add
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]

theorem add_eqv_add {a₁ a₂ b₁ b₂ : Frac} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (a₁.add b₁) (a₂.add b₂) := by
  unfold eqv add at *
  calc
    (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * b₁.den * b₂.den + (b₁.num * b₂.den) * a₁.den * a₂.den := by
            rw [Nat.add_mul]; congr 1 <;> ac_rfl
    _ = (a₂.num * a₁.den) * b₁.den * b₂.den + (b₂.num * b₁.den) * a₁.den * a₂.den := by
            rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
            rw [Nat.add_mul]; congr 1 <;> ac_rfl

theorem mul_eqv_mul {a₁ a₂ b₁ b₂ : Frac} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (a₁.mul b₁) (a₂.mul b₂) := by
  unfold eqv mul at *
  calc
    (a₁.num * b₁.num) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl

theorem mul_one_right (a : Frac) : eqv (a.mul one) a := by
  unfold eqv mul one; simp

theorem mul_comm (a b : Frac) : eqv (a.mul b) (b.mul a) := by
  unfold eqv mul; ac_rfl

theorem mul_add_left (a b c : Frac) :
    eqv (a.mul (b.add c)) ((a.mul b).add (a.mul c)) := by
  unfold eqv mul add
  simp only [Nat.mul_add, Nat.add_mul]
  congr 1 <;> ac_rfl

theorem mul_add_right (a b c : Frac) :
    eqv ((a.add b).mul c) ((a.mul c).add (b.mul c)) := by
  unfold eqv mul add
  simp only [Nat.add_mul]
  congr 1 <;> ac_rfl

theorem mul_sum (f : Frac) (xs : List Frac) :
    eqv (f.mul (sum xs)) (sum (xs.map (fun x => f.mul x))) := by
  induction xs with
  | nil => simp [sum, mul, zero, eqv]
  | cons y ys ih =>
    simp only [sum, List.map_cons]
    exact eqv_trans (mul_add_left f y (sum ys)) (add_eqv_add (eqv_refl _) ih)

theorem divNat_eq_mul (a : Frac) (n : Nat) (hn : 0 < n) :
    eqv (a.divNat n hn) (a.mul (one.divNat n hn)) := by
  unfold eqv divNat mul one
  simp only [Nat.mul_one, Nat.one_mul]

theorem sum_replicate_one (k : Nat) :
    eqv (sum (List.replicate k one)) (ofNat k) := by
  induction k with
  | zero => simp [sum, zero, ofNat, eqv]
  | succ k ih =>
    simp only [List.replicate_succ, sum]
    have h1 := add_eqv_add (eqv_refl one) ih
    have h2 : eqv (one.add (ofNat k)) (ofNat (k + 1)) := by
      unfold eqv add one ofNat
      simp; omega
    exact eqv_trans h1 h2

theorem ofNat_mul_divNat (n : Nat) (hn : 0 < n) :
    eqv ((ofNat n).mul (one.divNat n hn)) one := by
  unfold eqv ofNat mul one divNat
  simp [Nat.mul_comm]

theorem sum_append (xs ys : List Frac) :
    eqv (sum (xs ++ ys)) ((sum xs).add (sum ys)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sum]
    exact eqv_symm (zero_add_eqv (sum ys))
  | cons x xs' ih =>
    simp only [List.cons_append, sum]
    exact eqv_trans (add_eqv_add (eqv_refl x) ih) (eqv_symm (add_assoc_eqv x (sum xs') (sum ys)))

private theorem sum_replicate_aux (k : Nat) (f : Frac) (n : Nat) (hn : 0 < n) :
    (sum (List.replicate k (f.divNat n hn))).num * f.den * n =
    k * f.num * (sum (List.replicate k (f.divNat n hn))).den := by
  induction k with
  | zero =>
    simp [sum, zero]
  | succ k ih =>
    simp only [List.replicate_succ, sum, add, divNat]
    let s := sum (List.replicate k (f.divNat n hn))
    have hs : s.num * f.den * n = k * f.num * s.den := ih
    change (f.num * s.den + s.num * (f.den * n)) * f.den * n =
      (k + 1) * f.num * (f.den * n * s.den)
    calc
      (f.num * s.den + s.num * (f.den * n)) * f.den * n
          = f.num * s.den * (f.den * n) + (s.num * f.den * n) * (f.den * n) := by
              rw [Nat.add_mul, Nat.add_mul]; congr 1 <;> ac_rfl
      _ = f.num * s.den * (f.den * n) + (k * f.num * s.den) * (f.den * n) := by
              rw [hs]
      _ = (k + 1) * f.num * (f.den * n * s.den) := by
              rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
              congr 1 <;> ac_rfl

theorem sum_replicate_divNat (f : Frac) (n : Nat) (hn : 0 < n) :
    eqv (sum (List.replicate n (f.divNat n hn))) f := by
  unfold eqv
  have h := sum_replicate_aux n f n hn
  have hmul : (sum (List.replicate n (f.divNat n hn))).num * f.den * n =
      (f.num * (sum (List.replicate n (f.divNat n hn))).den) * n := by
    calc
      (sum (List.replicate n (f.divNat n hn))).num * f.den * n
          = n * f.num * (sum (List.replicate n (f.divNat n hn))).den := h
      _ = (f.num * (sum (List.replicate n (f.divNat n hn))).den) * n := by
          ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hn hmul

end Frac

/-! ### 1. 继承方式优先级（《民法典》第1123条） -/

inductive SuccessionMode where
  | legacySupportAgreement  -- 遗赠扶养协议（最高优先级）
  | willOrLegacy            -- 遗嘱继承或遗赠
  | statutory               -- 法定继承
  deriving DecidableEq, Repr

def resolveSuccessionMode (hasAgreement hasValidWill : Bool) : SuccessionMode :=
  if hasAgreement then .legacySupportAgreement
  else if hasValidWill then .willOrLegacy
  else .statutory

theorem mode_priority_agreement (w : Bool) :
    resolveSuccessionMode true w = .legacySupportAgreement := rfl

/-! ### 2. 继承权丧失与宽恕（《民法典》第1125条） -/

inductive DisqualifyReason where
  | murderDeceased         -- (一) 故意杀害被继承人（绝对丧失）
  | murderCoHeirForEstate  -- (二) 为争夺遗产杀害其他继承人（绝对丧失）
  | abandonOrSevereAbuse   -- (三) 遗弃被继承人，或者虐待被继承人情节严重（可宽恕）
  | forgeOrDestroyWill     -- (四) 伪造、篡改、隐匿或者销毁遗嘱情节严重（可宽恕）
  | coerceOrPreventWill    -- (五) 以欺诈、胁迫迫使或妨碍立改撤遗嘱情节严重（可宽恕）
  deriving DecidableEq, Repr

def isForgivable : DisqualifyReason → Bool
  | .murderDeceased | .murderCoHeirForEstate => false
  | .abandonOrSevereAbuse | .forgeOrDestroyWill | .coerceOrPreventWill => true

def retainsRight (reason : Option DisqualifyReason) (repentedAndForgiven : Bool) : Bool :=
  match reason with
  | none => true
  | some r => isForgivable r && repentedAndForgiven

/-- 定理：犯第1125条第(一)(二)项杀害行为者，即使被宽恕也绝对丧失继承权。 -/
theorem absolute_cannot_be_forgiven (b : Bool) :
    retainsRight (some .murderDeceased) b = false ∧
    retainsRight (some .murderCoHeirForEstate) b = false := by
  cases b <;> decide

/-- 定理：犯第(三)至(五)项行为且确有悔改并获宽恕者，不丧失继承权。 -/
theorem relative_forgiven_restores :
    retainsRight (some .abandonOrSevereAbuse) true = true ∧
    retainsRight (some .forgeOrDestroyWill) true = true ∧
    retainsRight (some .coerceOrPreventWill) true = true := by
  decide

/-! ### 3. 法定继承与代位继承引擎（第1127–1130、1155、1160条） -/

/--
直系卑亲属节点（支持《民法典》第1128条第1款及《继承编解释（一）》第14条任意代际深度的直系代位继承）：
- `aliveAndEligible = true`：本人未先亡且有继承权，直接继受本支份额；
- `false`：仅用于建模**先于被继承人死亡**（且未丧失继承权）的子女，由其直系晚辈血亲递归代位继承。
  注：依据《继承编解释（一）》第17条，继承人丧失继承权的，其晚辈直系血亲**不得代位继承**；
  放弃继承权亦因继承人未先亡而不适用代位。上述情形应在构建 `FamilyCase.children` 时直接剔除（或令 `children := []`）。
-/
inductive LinealDescendant where
  | mk (personId : String) (aliveAndEligible : Bool) (children : List LinealDescendant)
  deriving Repr

/-- 判断一个直系后代分支下是否存在至少一个有效继受人。 -/
def LinealDescendant.hasEffectiveLeaf : LinealDescendant → Bool
  | .mk _ true _ => true
  | .mk _ false cs => cs.any LinealDescendant.hasEffectiveLeaf

def countEffective : List LinealDescendant → Nat
  | [] => 0
  | d :: ds => (if d.hasEffectiveLeaf then 1 else 0) + countEffective ds

private theorem countEffective_pos_of_any (cs : List LinealDescendant)
    (h : cs.any LinealDescendant.hasEffectiveLeaf = true) :
    0 < countEffective cs := by
  induction cs with
  | nil => simp at h
  | cons d ds ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [countEffective]
    cases hd : d.hasEffectiveLeaf with
    | true => simp; omega
    | false =>
      simp only [hd] at h
      rcases h with h1 | h2
      · simp at h1
      · have := ih h2; omega

mutual
  /-- 计算直系卑亲属各自应占该长辈支脉的比例（纯结构递归，支持 `decide` 直接归约）。 -/
  def distributeLinealWeights : LinealDescendant → List (String × Frac)
    | .mk pid true _ => [(pid, Frac.one)]
    | .mk _ false cs =>
        let n := countEffective cs
        if hn : 0 < n then
          (distributeLinealListWeights cs).map (fun (k, w) => (k, w.divNat n hn))
        else []

  def distributeLinealListWeights : List LinealDescendant → List (String × Frac)
    | [] => []
    | d :: ds =>
        (if d.hasEffectiveLeaf then distributeLinealWeights d else []) ++
        distributeLinealListWeights ds
end

def distributeLineal (branchShare : Frac) (d : LinealDescendant) : List (String × Frac) :=
  (distributeLinealWeights d).map (fun (k, w) => (k, branchShare.mul w))

def distributeLinealList (branchShare : Frac) (cs : List LinealDescendant) : List (String × Frac) :=
  (distributeLinealListWeights cs).map (fun (k, w) => (k, branchShare.mul w))

private theorem sum_map_divNat (xs : List (String × Frac)) (n : Nat) (hn : 0 < n) :
    Frac.eqv (Frac.sum ((xs.map (fun (k, w) => (k, w.divNat n hn))).map Prod.snd))
             ((Frac.sum (xs.map Prod.snd)).mul (Frac.one.divNat n hn)) := by
  induction xs with
  | nil => simp [Frac.sum, Frac.zero, Frac.mul, Frac.eqv]
  | cons p ps ih =>
    simp only [List.map_cons, Frac.sum]
    have h1 := Frac.divNat_eq_mul p.2 n hn
    have h2 := Frac.add_eqv_add h1 ih
    exact Frac.eqv_trans h2 (Frac.eqv_symm (Frac.mul_add_right _ _ _))

mutual
  theorem distributeLinealWeights_conserved (d : LinealDescendant) (hd : d.hasEffectiveLeaf = true) :
      Frac.eqv (Frac.sum ((distributeLinealWeights d).map Prod.snd)) Frac.one := by
    cases d with
    | mk pid alive cs =>
      cases alive with
      | true =>
        simp only [distributeLinealWeights, List.map_cons, List.map_nil, Frac.sum]
        exact Frac.add_zero_right Frac.one
      | false =>
        simp only [LinealDescendant.hasEffectiveLeaf] at hd
        have hn : 0 < countEffective cs := countEffective_pos_of_any cs hd
        unfold distributeLinealWeights
        dsimp only
        split
        · next hn' =>
          have h1 := sum_map_divNat (distributeLinealListWeights cs) (countEffective cs) hn'
          have h2 := distributeLinealListWeights_conserved cs
          have h3 := Frac.mul_eqv_mul h2 (Frac.eqv_refl (Frac.one.divNat (countEffective cs) hn'))
          exact Frac.eqv_trans (Frac.eqv_trans h1 h3) (Frac.ofNat_mul_divNat (countEffective cs) hn')
        · next hn' => exact absurd hn hn'

  theorem distributeLinealListWeights_conserved (cs : List LinealDescendant) :
      Frac.eqv (Frac.sum ((distributeLinealListWeights cs).map Prod.snd))
               (Frac.ofNat (countEffective cs)) := by
    cases cs with
    | nil =>
      simp only [distributeLinealListWeights, countEffective, List.map_nil, Frac.sum, Frac.zero, Frac.ofNat, Frac.eqv]
    | cons y ys =>
      simp only [distributeLinealListWeights, countEffective, List.map_append]
      have hys := distributeLinealListWeights_conserved ys
      cases hy : y.hasEffectiveLeaf with
      | true =>
        simp only [↓reduceIte]
        have hy1 := distributeLinealWeights_conserved y hy
        have happ := Frac.sum_append ((distributeLinealWeights y).map Prod.snd) ((distributeLinealListWeights ys).map Prod.snd)
        have hadd := Frac.add_eqv_add hy1 hys
        have hsucc : Frac.eqv (Frac.one.add (Frac.ofNat (countEffective ys)))
                              (Frac.ofNat (1 + countEffective ys)) := by
          unfold Frac.eqv Frac.add Frac.one Frac.ofNat
          simp
        exact Frac.eqv_trans happ (Frac.eqv_trans hadd hsucc)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append, Nat.zero_add]
        exact hys
end

theorem distributeLinealList_conserved (cs : List LinealDescendant) (f : Frac) :
    Frac.eqv (Frac.sum ((distributeLinealList f cs).map Prod.snd))
             (Frac.sum (List.replicate (countEffective cs) f)) := by
  unfold distributeLinealList
  have hmap : ((distributeLinealListWeights cs).map (fun (k, w) => (k, f.mul w))).map Prod.snd =
      ((distributeLinealListWeights cs).map Prod.snd).map (fun w => f.mul w) := by
    induction (distributeLinealListWeights cs) with
    | nil => rfl
    | cons p ps ih => simp [ih]
  rw [hmap]
  have h1 := Frac.eqv_symm (Frac.mul_sum f ((distributeLinealListWeights cs).map Prod.snd))
  have h2 := Frac.mul_eqv_mul (Frac.eqv_refl f) (distributeLinealListWeights_conserved cs)
  have h3 := Frac.eqv_symm (Frac.mul_eqv_mul (Frac.eqv_refl f) (Frac.sum_replicate_one (countEffective cs)))
  have h4 := Frac.mul_sum f (List.replicate (countEffective cs) Frac.one)
  have hrep : (List.replicate (countEffective cs) Frac.one).map (fun x => f.mul x) =
      List.replicate (countEffective cs) (f.mul Frac.one) := by
    induction (countEffective cs) with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hrep] at h4
  have hmul1 : Frac.eqv (Frac.sum (List.replicate (countEffective cs) (f.mul Frac.one)))
                        (Frac.sum (List.replicate (countEffective cs) f)) := by
    induction (countEffective cs) with
    | zero => simp [Frac.sum, Frac.eqv]
    | succ k ih =>
      simp only [List.replicate_succ, Frac.sum]
      exact Frac.add_eqv_add (Frac.mul_one_right f) ih
  exact Frac.eqv_trans h1 (Frac.eqv_trans h2 (Frac.eqv_trans h3 (Frac.eqv_trans h4 hmul1)))

private theorem map_snd_replicate (xs : List String) (f : Frac) :
    (xs.map (fun p => (p, f))).map Prod.snd = List.replicate xs.length f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.replicate_succ, ih]

/-- 兄弟姐妹及其第一代子女（第1128条第2款：仅支持深度 1 的代位继承）。 -/
structure SiblingBranch where
  personId : String
  aliveAndEligible : Bool
  nephewNieceIds : List String  -- 仅限子女，不含再下一代
  deriving Repr

def SiblingBranch.hasEffective : SiblingBranch → Bool
  | b => b.aliveAndEligible || !b.nephewNieceIds.isEmpty

def distributeSibling (branchShare : Frac) (b : SiblingBranch) : List (String × Frac) :=
  if b.aliveAndEligible then [(b.personId, branchShare)]
  else match b.nephewNieceIds with
    | [] => []
    | x :: rest =>
        let sub := branchShare.divNat (x :: rest).length (by simp)
        (x :: rest).map (fun nid => (nid, sub))

theorem distributeSibling_conserved (b : SiblingBranch) (hb : b.hasEffective = true) (f : Frac) :
    Frac.eqv (Frac.sum ((distributeSibling f b).map Prod.snd)) f := by
  unfold SiblingBranch.hasEffective at hb
  unfold distributeSibling
  cases hal : b.aliveAndEligible with
  | true =>
    simp only [↓reduceIte, List.map_cons, List.map_nil, Frac.sum]
    exact Frac.add_zero_right f
  | false =>
    simp only [hal, Bool.false_or, Bool.not_eq_true'] at hb
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hnn : b.nephewNieceIds with
    | nil => simp [hnn] at hb
    | cons x rest =>
      rw [map_snd_replicate (x :: rest)]
      exact Frac.sum_replicate_divNat f (x :: rest).length (by simp)

/-- 法定继承完整家庭结构输入。 -/
structure FamilyCase where
  spouseId : Option String
  children : List LinealDescendant
  livingParentIds : List String
  widowedInLawIds : List String          -- 第1129条丧偶儿媳/女婿尽主要赡养义务者
  hasFetus : Bool                        -- 第1155条应为胎儿保留遗产份额
  siblings : List SiblingBranch          -- 第二顺序：兄弟姐妹（含第1128(2)代位）
  grandparentIds : List String           -- 第二顺序：祖父母、外祖父母
  escheatLabel : String := "国家或集体所有制组织（第1160条）"
  deriving Repr

/-- 法定继承结果账本（分别记录第一顺序、第二顺序、胎儿保留份与国有/集体归属）。 -/
structure StatutoryOutcome where
  firstOrderShares : List (String × Frac)
  secondOrderShares : List (String × Frac)
  fetusReserve : Frac
  escheatShare : Frac
  deriving Repr

def StatutoryOutcome.allShares (o : StatutoryOutcome) : List Frac :=
  o.firstOrderShares.map Prod.snd ++
  o.secondOrderShares.map Prod.snd ++
  [o.fetusReserve, o.escheatShare]

def directBranchPersons (fam : FamilyCase) : List String :=
  (match fam.spouseId with | some s => [s] | none => []) ++
  fam.livingParentIds ++
  fam.widowedInLawIds

def fetusSlot : Bool → Nat
  | true => 1
  | false => 0

def fetusReserveShare (hasFetus : Bool) (share : Frac) : Frac :=
  match hasFetus with
  | true => share
  | false => Frac.zero

/-- 法定继承全量分配函数（体现一般均等原则、代位继承、第1129条、第1155条与第1160条）。 -/
def statutoryDistribute (fam : FamilyCase) : StatutoryOutcome :=
  let directPersons := directBranchPersons fam
  let childCount := countEffective fam.children
  let fetusCount := fetusSlot fam.hasFetus
  let n1 := directPersons.length + childCount + fetusCount
  if h1 : 0 < n1 then
    let branchShare := Frac.one.divNat n1 h1
    let directShares := directPersons.map (fun p => (p, branchShare))
    let childShares := distributeLinealList branchShare fam.children
    { firstOrderShares := directShares ++ childShares
      secondOrderShares := []
      fetusReserve := fetusReserveShare fam.hasFetus branchShare
      escheatShare := Frac.zero }
  else
    let activeSibs := fam.siblings.filter SiblingBranch.hasEffective
    let n2 := fam.grandparentIds.length + activeSibs.length
    if h2 : 0 < n2 then
      let branchShare := Frac.one.divNat n2 h2
      let gpShares := fam.grandparentIds.map (fun p => (p, branchShare))
      let sibShares := activeSibs.flatMap (distributeSibling branchShare)
      { firstOrderShares := []
        secondOrderShares := gpShares ++ sibShares
        fetusReserve := Frac.zero
        escheatShare := Frac.zero }
    else
      { firstOrderShares := []
        secondOrderShares := []
        fetusReserve := Frac.zero
        escheatShare := Frac.one }

private theorem sum_sibs_conserved (ss : List SiblingBranch)
    (hss : ∀ b ∈ ss, b.hasEffective = true) (f : Frac) :
    Frac.eqv (Frac.sum ((ss.flatMap (distributeSibling f)).map Prod.snd))
             (Frac.sum (List.replicate ss.length f)) := by
  induction ss with
  | nil => simp [Frac.sum, Frac.eqv]
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_append, List.length_cons, List.replicate_succ, Frac.sum]
    have hb := distributeSibling_conserved b (hss b List.mem_cons_self) f
    have hbs := ih (fun x hx => hss x (List.mem_cons_of_mem _ hx))
    exact Frac.eqv_trans
      (Frac.sum_append ((distributeSibling f b).map Prod.snd) ((bs.flatMap (distributeSibling f)).map Prod.snd))
      (Frac.add_eqv_add hb hbs)

private theorem sum_replicate_add (a b : Nat) (f : Frac) :
    Frac.eqv ((Frac.sum (List.replicate a f)).add (Frac.sum (List.replicate b f)))
             (Frac.sum (List.replicate (a + b) f)) := by
  have h1 : List.replicate (a + b) f = List.replicate a f ++ List.replicate b f := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
  rw [h1]
  exact Frac.eqv_symm (Frac.sum_append (List.replicate a f) (List.replicate b f))

/--
**核心不变量定理（遗产份额守恒）**：
对**任意**家庭结构 `fam : FamilyCase`，第一顺序继承人、第二顺序继承人、
胎儿保留份以及无人继承归国家/集体份额的**总和恒等于 `1/1`**。
-/
theorem statutory_shares_conserved (fam : FamilyCase) :
    Frac.eqv (Frac.sum (statutoryDistribute fam).allShares) Frac.one := by
  unfold statutoryDistribute StatutoryOutcome.allShares
  dsimp only
  split
  · next h1 =>
    let directPersons := directBranchPersons fam
    let childCount := countEffective fam.children
    let fetusCount := fetusSlot fam.hasFetus
    let n1 := directPersons.length + childCount + fetusCount
    let branchShare := Frac.one.divNat n1 h1
    simp only [List.map_append, List.map_nil, List.append_nil]
    have hdir : (directPersons.map (fun p => (p, branchShare))).map Prod.snd =
        List.replicate directPersons.length branchShare := map_snd_replicate _ _
    have hch := distributeLinealList_conserved fam.children branchShare
    have ha := Frac.sum_append
      ((directPersons.map (fun p => (p, branchShare))).map Prod.snd)
      (((distributeLinealList branchShare fam.children).map Prod.snd) ++
        [fetusReserveShare fam.hasFetus branchShare, Frac.zero])
    have hb := Frac.sum_append
      ((distributeLinealList branchShare fam.children).map Prod.snd)
      [fetusReserveShare fam.hasFetus branchShare, Frac.zero]
    have hf : Frac.eqv
        (Frac.sum [fetusReserveShare fam.hasFetus branchShare, Frac.zero])
        (Frac.sum (List.replicate fetusCount branchShare)) := by
      dsimp [fetusCount]
      cases hfet : fam.hasFetus
      · simp [fetusSlot, fetusReserveShare, Frac.sum, Frac.add, Frac.zero, Frac.eqv]
      · simp only [fetusSlot, fetusReserveShare, List.replicate_succ, List.replicate_zero, Frac.sum]
        exact Frac.add_eqv_add (Frac.eqv_refl branchShare) (Frac.zero_add_eqv Frac.zero)
    have hbc := Frac.add_eqv_add hch hf
    have hbc2 := Frac.eqv_trans hb (Frac.eqv_trans hbc
      (sum_replicate_add childCount fetusCount branchShare))
    rw [hdir] at ha
    have habc := Frac.eqv_trans ha (Frac.add_eqv_add (Frac.eqv_refl _) hbc2)
    have htot := sum_replicate_add directPersons.length (childCount + fetusCount) branchShare
    have hn1 : directPersons.length + (childCount + fetusCount) = n1 := by
      dsimp [n1]; omega
    rw [hn1] at htot
    have hsum1 := Frac.eqv_trans (by simpa [List.append_assoc] using habc) htot
    rw [hdir]
    simpa [List.append_assoc] using Frac.eqv_trans hsum1 (Frac.sum_replicate_divNat Frac.one n1 h1)
  · next h1 =>
    split
    · next h2 =>
      let activeSibs := fam.siblings.filter SiblingBranch.hasEffective
      let n2 := fam.grandparentIds.length + activeSibs.length
      let branchShare := Frac.one.divNat n2 h2
      simp only [List.map_nil, List.nil_append, List.map_append]
      have hgp : (fam.grandparentIds.map (fun p => (p, branchShare))).map Prod.snd =
          List.replicate fam.grandparentIds.length branchShare := map_snd_replicate _ _
      have hsib : Frac.eqv (Frac.sum ((activeSibs.flatMap (distributeSibling branchShare)).map Prod.snd))
          (Frac.sum (List.replicate activeSibs.length branchShare)) :=
        sum_sibs_conserved activeSibs (fun b hb => (List.mem_filter.mp hb).2) branchShare
      have ha := Frac.sum_append
        ((fam.grandparentIds.map (fun p => (p, branchShare))).map Prod.snd)
        (((activeSibs.flatMap (distributeSibling branchShare)).map Prod.snd) ++ [Frac.zero, Frac.zero])
      have hb := Frac.sum_append
        ((activeSibs.flatMap (distributeSibling branchShare)).map Prod.snd)
        [Frac.zero, Frac.zero]
      have hz : Frac.eqv (Frac.sum [Frac.zero, Frac.zero]) Frac.zero := by
        simp [Frac.sum, Frac.add, Frac.zero, Frac.eqv]
      have hsibz := Frac.eqv_trans hb (Frac.eqv_trans (Frac.add_eqv_add hsib hz) (Frac.add_zero_right _))
      rw [hgp] at ha
      have htot := Frac.eqv_trans (by simpa [List.append_assoc] using ha)
        (Frac.eqv_trans (Frac.add_eqv_add (Frac.eqv_refl _) hsibz)
          (sum_replicate_add fam.grandparentIds.length activeSibs.length branchShare))
      rw [hgp]
      simpa [List.append_assoc] using Frac.eqv_trans htot (Frac.sum_replicate_divNat Frac.one n2 h2)
    · next h2 =>
      simp only [List.map_nil, List.nil_append, Frac.sum, Frac.add, Frac.zero, Frac.one, Frac.eqv]

/-- **顺序排斥定理**（第1127条第2款）：只要存在第一顺序继承人，第二顺序继承人列表必为空（份额为零）。 -/
theorem second_order_zero_when_first_order_present (fam : FamilyCase)
    (h1 : 0 < (match fam.spouseId with | some s => [s] | none => []).length +
              fam.livingParentIds.length + fam.widowedInLawIds.length +
              countEffective fam.children +
              fetusSlot fam.hasFetus) :
    (statutoryDistribute fam).secondOrderShares = [] := by
  unfold statutoryDistribute
  dsimp only
  split
  · rfl
  · next hn =>
    exfalso
    unfold directBranchPersons at hn
    simp only [List.length_append] at hn
    omega

/-- **全称代位守恒推论**（第1128条第1款）：任意先亡子女分支的全体直系代位继承人实得份额之和，恒等于该分支应得份额 `branchShare`。 -/
theorem subrogation_branch_sum_eq_share (branchShare : Frac) (d : LinealDescendant)
    (hd : d.hasEffectiveLeaf = true) :
    Frac.eqv (Frac.sum ((distributeLineal branchShare d).map Prod.snd)) branchShare := by
  unfold distributeLineal
  have hmap : ((distributeLinealWeights d).map (fun (k, w) => (k, branchShare.mul w))).map Prod.snd =
      ((distributeLinealWeights d).map Prod.snd).map (fun w => branchShare.mul w) := by
    induction (distributeLinealWeights d) with
    | nil => rfl
    | cons p ps ih => simp [ih]
  rw [hmap]
  have h1 := Frac.eqv_symm (Frac.mul_sum branchShare ((distributeLinealWeights d).map Prod.snd))
  have h2 := Frac.mul_eqv_mul (Frac.eqv_refl branchShare) (distributeLinealWeights_conserved d hd)
  exact Frac.eqv_trans h1 (Frac.eqv_trans h2 (Frac.mul_one_right branchShare))

/-- **代位继承守恒定理**（第1128条第1款）：被继承人甲（配偶+两子），其中次子先亡但留下两个孙辈代位，配偶得 1/3、长子得 1/3、孙辈各得 1/6（共分 1/3）。 -/
theorem subrogation_per_stirpes_conserved :
    let fam : FamilyCase :=
      { spouseId := some "配偶"
        children :=
          [ LinealDescendant.mk "长子" true []
          , LinealDescendant.mk "先亡次子" false
              [ LinealDescendant.mk "孙甲" true []
              , LinealDescendant.mk "孙乙" true [] ] ]
        livingParentIds := []
        widowedInLawIds := []
        hasFetus := false
        siblings := []
        grandparentIds := [] }
    let out := statutoryDistribute fam
    let oneThird : Frac := ⟨1, 3, by decide⟩
    let oneSixth : Frac := ⟨1, 6, by decide⟩
    out.firstOrderShares.length = 4 ∧
    (match out.firstOrderShares with
     | [("配偶", s0), ("长子", s1), ("孙甲", s2), ("孙乙", s3)] =>
         Frac.eqv s0 oneThird ∧ Frac.eqv s1 oneThird ∧
         Frac.eqv s2 oneSixth ∧ Frac.eqv s3 oneSixth ∧
         Frac.eqv (s2.add s3) oneThird
     | _ => False) ∧
    Frac.eqv (Frac.sum (out.firstOrderShares.map Prod.snd)) Frac.one := by
  simp [statutoryDistribute, directBranchPersons, countEffective, fetusSlot, fetusReserveShare,
        LinealDescendant.hasEffectiveLeaf, distributeLinealList,
        distributeLinealListWeights, distributeLinealWeights,
        Frac.divNat, Frac.mul, Frac.add, Frac.one, Frac.zero, Frac.eqv]
  decide

/-! ### 4. 继承编语义、历史模型复核与候选规则 -/

/--
《民法典》第1121条第2款的成对推定。
原文：“相互有继承关系的数人在同一事件中死亡，难以确定死亡时间的，推定没有其他继承人的人先死亡。
都有其他继承人，辈份不同的，推定长辈先死亡；辈份相同的，推定同时死亡，相互不发生继承。”
同一事件、相互有继承关系、死亡时间难以确定是适用前提。本模型的两方各自提供其他继承人与辈份信息。
-/
structure DisasterPerson where
  id : String
  hasOtherHeirs : Bool
  generation : Nat  -- 辈份数值越大表示越晚辈（如 1=父辈, 2=子辈）
  deriving DecidableEq, Repr

/-- 一期编码，仅检查第一方；保留以重现误报。现行成对核验见 resolveDeathOrderLiteral。 -/
def diesBeforeLiteral (a _b : DisasterPerson) : Bool :=
  !a.hasOtherHeirs

def coveredByClause2 (a b : DisasterPerson) : Bool :=
  a.hasOtherHeirs && b.hasOtherHeirs

/--
一期旧编码的反例：忽略比较对方会使两个方向都返回 true。新成对模型的全称性质见 art1121_literal_never_mutual_predecease。
-/
theorem art1121_both_no_other_heirs_contradiction :
    let a : DisasterPerson := { id := "甲", hasOtherHeirs := false, generation := 1 }
    let b : DisasterPerson := { id := "乙", hasOtherHeirs := false, generation := 1 }
    coveredByClause2 a b = false ∧
    diesBeforeLiteral a b = true ∧
    diesBeforeLiteral b a = true := by
  decide

/--
假定以下亲属及继承资格时，“相互有继承关系”不传递：
例如：丈夫 `H` 与妻子 `W` 互为第一顺序继承人，妻子 `W` 与其母（岳母）`M` 互为第一顺序继承人，
但丈夫 `H` 与岳母 `M` 之间没有直接法定继承关系。该定理只比较三组亲属关系。
-/
def mutuallyEligible (p1 p2 : String) : Bool :=
  (p1 == "H" && p2 == "W") || (p1 == "W" && p2 == "H") ||
  (p1 == "W" && p2 == "M") || (p1 == "M" && p2 == "W")

theorem art1121_kinship_not_transitive :
    mutuallyEligible "H" "W" = true ∧
    mutuallyEligible "W" "M" = true ∧
    mutuallyEligible "H" "M" = false := by
  decide

/--
一期验证的一种候选补全：
明确前句仅适用于“**一方没有其他继承人、另一方有其他继承人**”情形；
对“都有其他继承人”**以及“均没有其他继承人”**情形统一适用辈份与同时死亡推定。
-/
inductive DeathOrder where
  | firstDiesEarlier
  | secondDiesEarlier
  | simultaneous
  deriving DecidableEq, Repr

def resolveDeathOrderPatched (a b : DisasterPerson) : DeathOrder :=
  if !a.hasOtherHeirs && b.hasOtherHeirs then .firstDiesEarlier
  else if a.hasOtherHeirs && !b.hasOtherHeirs then .secondDiesEarlier
  else if a.generation < b.generation then .firstDiesEarlier
  else if b.generation < a.generation then .secondDiesEarlier
  else .simultaneous

/-- **补丁定理**：完善后的第1121条第2款成对裁决函数对任意两人均严格满足非对称性（不可互推先死），且对全部 4 种布尔组合均给出确定性全覆盖裁决。 -/
theorem art1121_patched_asymmetric (a b : DisasterPerson) :
    ¬ (resolveDeathOrderPatched a b = .firstDiesEarlier ∧
       resolveDeathOrderPatched b a = .firstDiesEarlier) := by
  unfold resolveDeathOrderPatched
  cases a.hasOtherHeirs <;> cases b.hasOtherHeirs <;>
    simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, ↓reduceIte]
  · intro ⟨h1, h2⟩
    by_cases g1 : a.generation < b.generation <;> by_cases g2 : b.generation < a.generation
    · omega
    · simp [g1, g2] at h1 h2
    · simp [g1, g2] at h1 h2
    · simp [g1, g2] at h1 h2
  · simp
  · simp
  · intro ⟨h1, h2⟩
    by_cases g1 : a.generation < b.generation <;> by_cases g2 : b.generation < a.generation
    · omega
    · simp [g1, g2] at h1 h2
    · simp [g1, g2] at h1 h2
    · simp [g1, g2] at h1 h2

/-! #### v0.2 勘误：第1121条第2款文本枚举的成对枚举与三人事故算例

第一期模型把“没有其他继承人”写成单参谓词 `diesBeforeLiteral a _b = !a.hasOtherHeirs`，
忽略对方是否“有其他继承人”，从而对双方均无其他继承人的情形推出互推先死。
本小节保留该历史定理作为归档记录，另建忠实于法条文本的成对枚举模型：

- 前句只在“一方没有其他继承人、另一方有其他继承人”时给出先死推定；
- 后句只在“都有其他继承人”时按辈份或同时死亡处理；
- “均没有其他继承人”在文本中未被枚举，返回 `none`，定位为**条文枚举不完备 / 有待解释明确**，
  而不是相互矛盾的死亡顺序。

三人算例进一步显示：“其他继承人”的排除范围（排除事故中全部同亡者，或仅排除当前配对的对方）
可改变夫妻这一对的推定结果。适用前提是二人相互有继承关系、同一事件死亡且死亡时间难以确定。
-/

/-- 第一期机械模型忽略配对对方：同一人的判定与对方无关。 -/
theorem diesBeforeLiteral_ignores_counterparty (a : DisasterPerson) (b c : DisasterPerson) :
    diesBeforeLiteral a b = diesBeforeLiteral a c := by
  rfl

/--
严格按第1121条第2款两句各自适用条件枚举的成对裁决：
前句仅覆盖“一方无、另一方有”；后句仅覆盖“都有”；“均无”未被文本枚举，返回 `none`。
-/
def resolveDeathOrderLiteral (a b : DisasterPerson) : Option DeathOrder :=
  if !a.hasOtherHeirs && b.hasOtherHeirs then some .firstDiesEarlier
  else if a.hasOtherHeirs && !b.hasOtherHeirs then some .secondDiesEarlier
  else if a.hasOtherHeirs && b.hasOtherHeirs then
    if a.generation < b.generation then some .firstDiesEarlier
    else if b.generation < a.generation then some .secondDiesEarlier
    else some .simultaneous
  else none

/-- 文本未枚举的分支恰为“双方均没有其他继承人”，而非任何互推先死。 -/
theorem art1121_literal_none_iff (a b : DisasterPerson) :
    resolveDeathOrderLiteral a b = none ↔
      a.hasOtherHeirs = false ∧ b.hasOtherHeirs = false := by
  cases ha : a.hasOtherHeirs <;> cases hb : b.hasOtherHeirs
  · simp [resolveDeathOrderLiteral, ha, hb]
  · simp [resolveDeathOrderLiteral, ha, hb]
  · simp [resolveDeathOrderLiteral, ha, hb]
  · by_cases h1 : a.generation < b.generation <;>
      by_cases h2 : b.generation < a.generation <;>
      simp [resolveDeathOrderLiteral, ha, hb, h1, h2]

/-- 除“均无其他继承人”外，文本对任意成对情形均给出确定裁决。 -/
theorem art1121_literal_covered_is_some (a b : DisasterPerson)
    (h : a.hasOtherHeirs = true ∨ b.hasOtherHeirs = true) :
    (resolveDeathOrderLiteral a b).isSome = true := by
  cases ha : a.hasOtherHeirs <;> cases hb : b.hasOtherHeirs
  · simp [ha, hb] at h
  · simp [resolveDeathOrderLiteral, ha, hb]
  · simp [resolveDeathOrderLiteral, ha, hb]
  · by_cases h1 : a.generation < b.generation <;>
      by_cases h2 : b.generation < a.generation <;>
      simp [resolveDeathOrderLiteral, ha, hb, h1, h2]

/-- 忠实文本模型下，任何二人均不会被互推为“自己先于对方且对方先于自己”。 -/
theorem art1121_literal_never_mutual_predecease (a b : DisasterPerson) :
    ¬ (resolveDeathOrderLiteral a b = some .firstDiesEarlier ∧
       resolveDeathOrderLiteral b a = some .firstDiesEarlier) := by
  cases ha : a.hasOtherHeirs <;> cases hb : b.hasOtherHeirs
  · simp [resolveDeathOrderLiteral, ha, hb]
  · simp [resolveDeathOrderLiteral, ha, hb]
  · simp [resolveDeathOrderLiteral, ha, hb]
  · by_cases h1 : a.generation < b.generation <;>
      by_cases h2 : b.generation < a.generation
    · omega
    · simp [resolveDeathOrderLiteral, ha, hb, h1, h2]
    · simp [resolveDeathOrderLiteral, ha, hb, h1, h2]
    · simp [resolveDeathOrderLiteral, ha, hb, h1, h2]

/-- 在有文本覆盖的分支上，补丁裁决与忠实文本裁决完全一致；补丁只填补遗漏分支。 -/
theorem art1121_literal_eq_patched_when_text_covers (a b : DisasterPerson)
    (h : resolveDeathOrderLiteral a b ≠ none) :
    resolveDeathOrderLiteral a b = some (resolveDeathOrderPatched a b) := by
  cases ha : a.hasOtherHeirs <;> cases hb : b.hasOtherHeirs
  · simp [resolveDeathOrderLiteral, ha, hb] at h
  · simp [resolveDeathOrderLiteral, resolveDeathOrderPatched, ha, hb]
  · simp [resolveDeathOrderLiteral, resolveDeathOrderPatched, ha, hb]
  · by_cases h1 : a.generation < b.generation <;>
      by_cases h2 : b.generation < a.generation <;>
      simp [resolveDeathOrderLiteral, resolveDeathOrderPatched, ha, hb, h1, h2]

/-- 两种假设分别排除事故中的全部死者、或仅排除正在比较的对方。 -/
inductive OtherHeirScope where
  | excludeAllCoDecedents
  | excludeCounterpartOnly
  deriving DecidableEq, BEq

private inductive FamilyMember where
  | husband | wife | motherOfWife | survivingChildOfHusband
  deriving DecidableEq, BEq

/-- 夫妻与妻母在同一事故中死亡，先后难以确定。只比较相互有继承关系的夫妻。
丈夫的其他继承人是其存活子女，妻子的其他继承人是其母；亲属及资格均为给定事实。 -/
def art1121SpousesExample (scope : OtherHeirScope) : Option DeathOrder :=
  let hasOther (partner : FamilyMember) (heirs : List FamilyMember) :=
    heirs.any fun h => h != partner &&
      (scope == .excludeCounterpartOnly || h == .survivingChildOfHusband)
  let h : DisasterPerson := ⟨"H", hasOther .wife [.wife, .survivingChildOfHusband], 1⟩
  let w : DisasterPerson := ⟨"W", hasOther .husband [.husband, .motherOfWife], 1⟩
  resolveDeathOrderLiteral h w

theorem art1121_three_person_heir_scope_divergence :
    art1121SpousesExample .excludeAllCoDecedents = some .secondDiesEarlier ∧
    art1121SpousesExample .excludeCounterpartOnly = some .simultaneous := by decide

/--
《民法典》第1142条第3款规定，数份遗嘱内容抵触时以最后的遗嘱为准。
本模型只比较落款的年、月、日。两份有效遗嘱同日处分同一财产，受益人不同时，
仅凭日期无法区分哪份在后。见证、录音录像等证据能够确定先后的，依查明的顺序处理。
-/
structure YMDDate where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

structure FormalWill where
  willId : String
  date : YMDDate
  beneficiary : String
  deriving DecidableEq, Repr

def dateLater (d1 d2 : YMDDate) : Bool :=
  (d1.year > d2.year) ||
  (d1.year == d2.year && d1.month > d2.month) ||
  (d1.year == d2.year && d1.month == d2.month && d1.day > d2.day)

theorem art1142_same_day_wills_no_unique_latest :
    let d : YMDDate := { year := 2025, month := 5, day := 20 }
    let w₁ : FormalWill := { willId := "遗嘱甲", date := d, beneficiary := "大女儿" }
    let w₂ : FormalWill := { willId := "遗嘱乙", date := d, beneficiary := "二儿子" }
    dateLater w₁.date w₂.date = false ∧
    dateLater w₂.date w₁.date = false ∧
    w₁.beneficiary ≠ w₂.beneficiary := by
  decide

/-- 一期候选方案：穷尽证据仍无法查明先后时，尝试将抵触部分转按法定继承处理。
同日分支验证这一建议的性质。个案须先完成举证和事实认定。 -/
inductive WillResolution where
  | singleWinner (w : FormalWill)
  | conflictFallbackStatutory
  deriving DecidableEq, Repr

def resolveConflictingWillsPatched (w₁ w₂ : FormalWill) : WillResolution :=
  if dateLater w₁.date w₂.date then .singleWinner w₁
  else if dateLater w₂.date w₁.date then .singleWinner w₂
  else if w₁.beneficiary == w₂.beneficiary then .singleWinner w₁
  else .conflictFallbackStatutory

theorem art1142_patched_strict_later_wins (w₁ w₂ : FormalWill)
    (h : dateLater w₁.date w₂.date = true) :
    resolveConflictingWillsPatched w₁ w₂ = .singleWinner w₁ := by
  simp [resolveConflictingWillsPatched, h]

theorem art1142_patched_same_day_conflict_symmetric (w₁ w₂ : FormalWill)
    (hdate : w₁.date = w₂.date) (hdiff : w₁.beneficiary ≠ w₂.beneficiary) :
    resolveConflictingWillsPatched w₁ w₂ = .conflictFallbackStatutory ∧
    resolveConflictingWillsPatched w₂ w₁ = .conflictFallbackStatutory := by
  have hnot : dateLater w₁.date w₂.date = false := by
    rw [hdate]
    simp [dateLater]
  have hnot2 : dateLater w₂.date w₁.date = false := by
    rw [hdate]
    simp [dateLater]
  have hne1 : (w₁.beneficiary == w₂.beneficiary) = false := beq_false_of_ne hdiff
  have hne2 : (w₂.beneficiary == w₁.beneficiary) = false := beq_false_of_ne hdiff.symm
  simp [resolveConflictingWillsPatched, hnot, hnot2, hne1, hne2]

/--
**制度特征三（《民法典》第1124条第1款 vs 第2款“沉默推定不对称”）**：
- 第1124条第1款（及《继承编解释（一）》第35条）：继承人在遗产处理（分割）前未以书面形式作出放弃表示的，视为**接受继承**（无60日限制）；
- 第1124条第2款：受遗赠人在知道受遗赠后**六十日内**未作出接受或者放弃受遗赠表示的，视为**放弃受遗赠**。
-/
inductive RoleInSuccession where
  | heir
  | legatee
  deriving DecidableEq, Repr

inductive AcceptanceResult where
  | accepted
  | renounced
  deriving DecidableEq, Repr

def silenceOutcomeAfterDeadline : RoleInSuccession → AcceptanceResult
  | .heir => .accepted
  | .legatee => .renounced

theorem art1124_silence_asymmetry :
    silenceOutcomeAfterDeadline .heir ≠ silenceOutcomeAfterDeadline .legatee := by
  decide

/--
**制度特征四（《民法典》第1128条第1款 vs 第2款“代位继承递归深度不对称”）**：
直系代位支持第 2 代及以上（如孙子女、曾孙子女），旁系代位严格截断于第 1 代（仅限侄子女/外甥子女）。
-/
inductive SubrogationOrder where
  | directLineDescendant
  | collateralSiblingChild
  deriving DecidableEq, Repr

def canSubrogateAtDepth : SubrogationOrder → Nat → Bool
  | .directLineDescendant, d => d ≥ 1
  | .collateralSiblingChild, d => d == 1

theorem art1128_subrogation_depth_asymmetry :
    canSubrogateAtDepth .directLineDescendant 2 = true ∧
    canSubrogateAtDepth .collateralSiblingChild 2 = false := by
  decide

end CnLaw.Semantics.Succession
