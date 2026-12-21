import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring

/-!
# The section program on a finite alphabet

The coordinate type indexes a block. A face prescribes some letters and
leaves the other positions free. The weight of a free letter is b = q/a.
Tests are zero on words containing a letter of weight greater than one.
We prove attainment and exact multiplicativity over two disjoint blocks,
allowing zero objective values, zero weights and threshold atoms.
-/

noncomputable section

namespace SectionPrograms

variable {A I J : Type}

def Allowed (b : A → ℝ) (x : I → A) : Prop := ∀ i, b (x i) ≤ 1

def entry [DecidableEq A] (b : A → ℝ) : Option A → A → ℝ
  | none, s => b s
  | some t, s => if s = t then 1 else 0

def weight [Fintype I] [DecidableEq A] (b : A → ℝ) (f : I → Option A) (x : I → A) : ℝ :=
  ∏ i, entry b (f i) (x i)

def score {X : Type} [Fintype X] (p u : X → ℝ) : ℝ := ∑ x, p x * u x

variable [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

/-- A common right side allows the second block to have value zero. -/
def Budget (b : A → ℝ) (u : (I → A) → ℝ) (t : ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ (∀ x, ¬Allowed b x → u x = 0) ∧
    ∀ f : I → Option A, score (weight b f) u ≤ t

def value (b : A → ℝ) (p : (I → A) → ℝ) : ℝ :=
  sSup (score p '' {u | Budget b u 1})

omit [Fintype A] [DecidableEq I] in
theorem weight_nonneg {b : A → ℝ} (hb : ∀ s, 0 ≤ b s)
    (f : I → Option A) (x : I → A) : 0 ≤ weight b f x := by
  apply Finset.prod_nonneg
  intro i _
  cases h : f i with
  | none => exact hb (x i)
  | some s => simp only [entry]; split <;> simp

theorem singleton_score (b : A → ℝ) (u : (I → A) → ℝ) (x : I → A) :
    score (weight b (fun i => some (x i))) u = u x := by
  have point (y : I → A) :
      weight b (fun i => some (x i)) y = if y = x then 1 else 0 := by
    by_cases h : y = x
    · subst y
      simp [weight, entry]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp [score, point, ite_mul]

theorem Budget.bound {b : A → ℝ} {u : (I → A) → ℝ} {t : ℝ}
    (hu : Budget b u t) (x : I → A) : u x ≤ t := by
  rw [← singleton_score b u x]
  exact hu.2.2 _

theorem zero_budget (b : A → ℝ) : Budget b (fun _ : I → A => 0) 1 := by
  simp [Budget, score]

theorem feasible_compact (b : A → ℝ) :
    IsCompact {u : (I → A) → ℝ | Budget b u 1} := by
  refine (isCompact_Icc (a := (0 : (I → A) → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [Budget, Set.setOf_and, Set.setOf_forall]
    refine (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter ?_
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const) ?_
    exact isClosed_iInter fun f => isClosed_le
      (continuous_finset_sum _ fun x _ => continuous_const.mul (continuous_apply x))
      continuous_const
  · intro u hu
    exact ⟨hu.1, hu.bound⟩

theorem value_attained (b : A → ℝ) (p : (I → A) → ℝ) :
    ∃ u, Budget b u 1 ∧ score p u = value b p ∧
      ∀ v, Budget b v 1 → score p v ≤ score p u := by
  have cont : Continuous (score p) :=
    continuous_finset_sum _ fun x _ => continuous_const.mul (continuous_apply x)
  obtain ⟨u, hu, hmax⟩ := (feasible_compact (I := I) b).exists_isMaxOn
    ⟨_, zero_budget b⟩ cont.continuousOn
  have greatest : IsGreatest (score p '' {v | Budget b v 1}) (score p u) := by
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hmax hv
  exact ⟨u, hu, greatest.csSup_eq.symm, fun _ hv => hmax hv⟩

theorem score_le_value {b : A → ℝ} {u : (I → A) → ℝ} (p : (I → A) → ℝ)
    (hu : Budget b u 1) : score p u ≤ value b p := by
  obtain ⟨v, _, hv, hmax⟩ := value_attained b p
  exact (hmax u hu).trans_eq hv

theorem value_nonneg (b : A → ℝ) (p : (I → A) → ℝ) : 0 ≤ value b p := by
  simpa [score] using score_le_value p (zero_budget b)

theorem scaled_score_le {b : A → ℝ} {u : (I → A) → ℝ} {t : ℝ}
    (p : (I → A) → ℝ) (hu : Budget b u t) (ht : 0 ≤ t) :
    score p u ≤ value b p * t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    have hz : u = fun _ => 0 := funext fun x => le_antisymm (hu.bound x) (hu.1 x)
    simp [hz, score]
  let v x := u x / t
  have div_score (r : (I → A) → ℝ) : score r v = score r u / t := by
    simp only [score, v, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have hv : Budget b v 1 := by
    refine ⟨fun x => div_nonneg (hu.1 x) ht, fun x hx => ?_, fun f => ?_⟩
    · simp [v, hu.2.1 x hx]
    · rw [div_score, div_le_iff₀ h, one_mul]
      exact hu.2.2 f
  rw [← div_le_iff₀ h, ← div_score]
  exact score_le_value p hv

/-- A zero-one event passing every normalized face test cannot use an
overweight letter. A one-coordinate face already detects that violation. -/
theorem integral_feasible {b : A → ℝ} (hb : ∀ s, 0 ≤ b s)
    {u : (I → A) → ℝ} (hu : ∀ x, u x = 0 ∨ u x = 1)
    (hf : ∀ f : I → Option A, score (weight b f) u ≤ 1) :
    Budget b u 1 := by
  have nn (x) : 0 ≤ u x := by
    rcases hu x with h | h <;> simp [h]
  refine ⟨nn, ?_, hf⟩
  intro x hbad
  rcases hu x with h | h
  · exact h
  exfalso
  apply hbad
  intro i
  let f : I → Option A := fun j => if j = i then none else some (x j)
  have oneRow : weight b f x = b (x i) := by
    unfold weight
    rw [Finset.prod_eq_single i]
    · simp [f, entry]
    · intro j _ hji
      simp [f, hji, entry]
    · simp
  have le : weight b f x * u x ≤ score (weight b f) u :=
    Finset.single_le_sum (f := fun y => weight b f y * u y)
      (fun y _ => mul_nonneg (weight_nonneg hb f y) (nn y)) (Finset.mem_univ x)
  simpa [h, oneRow] using le.trans (hf f)

/-- Upper half of the rounding comparison for an arbitrary finite input law. -/
theorem integral_score_le {b : A → ℝ} (hb : ∀ s, 0 ≤ b s)
    {u : (I → A) → ℝ} (hu : ∀ x, u x = 0 ∨ u x = 1)
    (hf : ∀ f : I → Option A, score (weight b f) u ≤ 1) (p : (I → A) → ℝ) :
    score p u ≤ value b p :=
  score_le_value p (integral_feasible hb hu hf)

/-- The objective on the combined block uses the product mass of the two restrictions. -/
def tensor (p : (I → A) → ℝ) (q : (J → A) → ℝ) (z : I ⊕ J → A) : ℝ :=
  p (z ∘ Sum.inl) * q (z ∘ Sum.inr)

variable [Fintype J] [DecidableEq J]

omit [Fintype A] [DecidableEq I] [DecidableEq J] in
theorem split_weight (b : A → ℝ) (f : I ⊕ J → Option A) :
    weight b f = tensor (weight b (f ∘ Sum.inl)) (weight b (f ∘ Sum.inr)) := by
  funext z
  exact Fintype.prod_sum_type _

omit [DecidableEq A] in
theorem split_score (p : (I → A) → ℝ) (q : (J → A) → ℝ) (u : (I ⊕ J → A) → ℝ) :
    score (tensor p q) u =
      ∑ x, ∑ y, p x * q y * u (Sum.elim x y) := by
  unfold score
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I J A).symm, Fintype.sum_prod_type]
  rfl

omit [DecidableEq A] in
theorem tensor_score (p u : (I → A) → ℝ) (q v : (J → A) → ℝ) :
    score (tensor p q) (tensor u v) = score p u * score q v := by
  rw [split_score]
  unfold score
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change p x * q y * (u x * v y) = p x * u x * (q y * v y)
  ring

theorem tensor_feasible {b : A → ℝ} (hb : ∀ s, 0 ≤ b s)
    {u : (I → A) → ℝ} {v : (J → A) → ℝ}
    (hu : Budget b u 1) (hv : Budget b v 1) : Budget b (tensor u v) 1 := by
  refine ⟨fun z => mul_nonneg (hu.1 _) (hv.1 _), ?_, ?_⟩
  · intro z hz
    by_cases h : Allowed b (z ∘ Sum.inl)
    · have h' : ¬Allowed b (z ∘ Sum.inr) := by
        intro h'
        exact hz fun i => Sum.rec (motive := fun i => b (z i) ≤ 1) h h' i
      simp [tensor, hv.2.1 _ h']
    · simp [tensor, hu.2.1 _ h]
  · intro f
    rw [split_weight, tensor_score]
    have hnn : 0 ≤ score (weight b (f ∘ Sum.inr)) v :=
      Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg hb _ y) (hv.1 y)
    exact (mul_le_of_le_one_left hnn (hu.2.2 _)).trans (hv.2.2 _)

/-- Contracting the first coordinate block against a face gives a feasible
test on the second block. The original test need not be a product. -/
theorem slice_feasible {b : A → ℝ} (hb : ∀ s, 0 ≤ b s)
    {u : (I ⊕ J → A) → ℝ} (hu : Budget b u 1) (f : I → Option A) :
    Budget b (fun y => ∑ x, weight b f x * u (Sum.elim x y)) 1 := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ =>
    mul_nonneg (weight_nonneg hb f x) (hu.1 _), ?_, ?_⟩
  · intro y hy
    refine Finset.sum_eq_zero fun x _ => ?_
    have bad : ¬ Allowed b (Sum.elim x y) :=
      fun h => hy fun j => h (.inr j)
    rw [hu.2.1 _ bad, mul_zero]
  · intro g
    have h := hu.2.2 (Sum.elim f g)
    rw [split_weight, split_score] at h
    change (∑ x, ∑ y, weight b f x * weight b g y * u (Sum.elim x y)) ≤ 1 at h
    refine le_of_eq_of_le ?_ h
    unfold score
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Averaging against the second objective leaves a right side equal to its
own optimum. This intermediate conclusion includes value zero. -/
theorem average_budget {b : A → ℝ} (hb : ∀ s, 0 ≤ b s)
    {u : (I ⊕ J → A) → ℝ} (hu : Budget b u 1)
    {q : (J → A) → ℝ} (hq : ∀ y, 0 ≤ q y) :
    Budget b (fun x => ∑ y, q y * u (Sum.elim x y)) (value b q) := by
  refine ⟨fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hq y) (hu.1 _), ?_, ?_⟩
  · intro x hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have bad : ¬ Allowed b (Sum.elim x y) :=
      fun h => hx fun i => h (.inl i)
    rw [hu.2.1 _ bad, mul_zero]
  · intro f
    refine le_of_eq_of_le ?_ (score_le_value q (slice_feasible hb hu f))
    unfold score
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- The multiplicativity assertion of Theorem 1.1 for any two finite blocks.
The right table is nonnegative. The left table can even be signed. -/
theorem value_tensor {b : A → ℝ} (hb : ∀ s, 0 ≤ b s)
    (p : (I → A) → ℝ) {q : (J → A) → ℝ} (hq : ∀ y, 0 ≤ q y) :
    value b (tensor p q) = value b p * value b q := by
  apply le_antisymm
  · obtain ⟨u, hu, huval, _⟩ := value_attained b (tensor p q)
    rw [← huval, split_score]
    refine le_of_eq_of_le ?_
      (scaled_score_le p (average_budget hb hu hq) (value_nonneg b q))
    simp only [score, Finset.mul_sum, mul_assoc]
  · obtain ⟨u, hu, huval, _⟩ := value_attained b p
    obtain ⟨v, hv, hvval, _⟩ := value_attained b q
    rw [← huval, ← hvval, ← tensor_score]
    exact score_le_value _ (tensor_feasible hb hu hv)

end SectionPrograms
