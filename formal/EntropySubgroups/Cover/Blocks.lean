import EntropySubgroups.Information.Gain

/-!
# Finite block sums and complementary noise

All laws are tested on the actual group values, so distinct configurations
may have the same sum. We use two full copies of the product space to
represent independent block sums, even when a block is empty.
-/

open Finset Real EntropyIncrements.Gauss
noncomputable section

namespace EntropySubgroups.Cover

section Law

variable {α β G : Type*} [Fintype α] [Fintype β]

/-- Equality in law for signals on possibly different finite alphabets. -/
def SameLaw (p : α → ℝ) (q : β → ℝ) (X : α → G) (U : β → G) : Prop :=
  ∀ F : G → ℝ, (∑ a, p a * F (X a)) = ∑ b, q b * F (U b)

theorem SameLaw.entropy {p : α → ℝ} {q : β → ℝ} {X : α → G} {U : β → G}
    (h : SameLaw p q X U) : discreteEntropy p X = discreteEntropy q U := by
  classical
  let m (x : G) := ∑ i, if X i = x then p i else 0
  have hm (x : G) : m x = ∑ j, if U j = x then q j else 0 := by
    simpa only [m, mul_ite, mul_one, mul_zero] using h (fun y => if y = x then 1 else 0)
  refine (h (fun y => -log (m y))).trans ?_
  refine sum_congr rfl fun j _ => ?_
  rw [hm]
  rfl

def joint (p : α → ℝ) (q : β → ℝ) (a : α × β) : ℝ :=
  p a.1 * q a.2

def plus [Add G] (X : α → G) (U : β → G) (a : α × β) : G :=
  X a.1 + U a.2

end Law

variable {I : Type*} [Fintype I] {Ω : I → Type*} {G : Type*} [AddCommGroup G]

/-- Full sum. -/
def Y (X : ∀ i, Ω i → G) (a : ∀ i, Ω i) : G := ∑ i, X i (a i)

/-- Sum over the block `s`. -/
def Z (X : ∀ i, Ω i → G) (s : Finset I) (a : ∀ i, Ω i) : G := ∑ i ∈ s, X i (a i)

variable [DecidableEq I]

theorem Z_add_compl (X : ∀ i, Ω i → G) (s : Finset I) (a : ∀ i, Ω i) :
    Z X s a + Z X sᶜ a = Y X a := sum_add_sum_compl s (fun i => X i (a i))

variable [∀ i, Fintype (Ω i)]

/-- Entropy lost by retaining only the block `s`. -/
def D (w : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → G) (s : Finset I) : ℝ :=
  discreteEntropy (weight w) (Y X) - discreteEntropy (weight w) (Z X s)

variable {w : ∀ i, Ω i → ℝ}

/-- Disjoint blocks are independent, by exchanging the coordinates outside `s`. -/
theorem disjoint_test (hsum : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G)
    {s t : Finset I} (hd : Disjoint s t) (F : G → G → ℝ) :
    (∑ a, weight w a * F (Z X s a) (Z X t a)) =
      ∑ a, ∑ b, weight w a * weight w b * F (Z X s a) (Z X t b) := by
  refine (weight_piecewise hsum s (fun a => F (Z X s a) (Z X t a))).symm.trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hs : Z X s (s.piecewise a b) = Z X s a := by
    exact sum_congr rfl fun i hi => congrArg (X i) (piecewise_eq_of_mem s a b hi)
  have ht : Z X t (s.piecewise a b) = Z X t b := by
    exact sum_congr rfl fun i hi =>
      congrArg (X i) (piecewise_eq_of_notMem s a b (disjoint_left.mp hd.symm hi))
  rw [hs, ht]

theorem complement_test (hsum : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G)
    (s : Finset I) (F : G → G → ℝ) :
    (∑ a, weight w a * F (Z X s a) (Z X sᶜ a)) =
      ∑ b, weight w b * ∑ a, weight w a * F (Z X s a) (Z X sᶜ b) := by
  rw [disjoint_test hsum X disjoint_compl_right, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by rw [mul_comm (weight w a) (weight w b), mul_assoc]

theorem split_law (hsum : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G)
    {s t : Finset I} (hd : Disjoint s t) :
    SameLaw (weight w) (joint (weight w) (weight w))
      (Z X (s ∪ t)) (plus (Z X s) (Z X t)) := by
  intro F
  rw [Fintype.sum_prod_type]
  simpa only [Z, sum_union hd, joint, plus] using disjoint_test hsum X hd (fun x y => F (x + y))

theorem full_law (hsum : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G) (s : Finset I) :
    SameLaw (weight w) (joint (weight w) (weight w))
      (Y X) (plus (Z X s) (Z X sᶜ)) := by
  have h := split_law hsum X (s := s) (t := sᶜ) disjoint_compl_right
  rw [union_compl] at h
  exact h

theorem D_eq_gain (hsum : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G) (s : Finset I) :
    D w X s = gain (weight w) (weight w) (Z X sᶜ) (Z X s) := by
  have h := full_law hsum X sᶜ
  rw [compl_compl] at h
  exact congrArg (· - discreteEntropy (weight w) (Z X s)) h.entropy

theorem D_nonneg (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → G) (s : Finset I) : 0 ≤ D w X s := by
  rw [D_eq_gain hsum]
  exact gain_nonneg _ _ _ _ (weight_pos hw) (weight_sum hsum) (weight_pos hw) (weight_sum hsum)

end EntropySubgroups.Cover
