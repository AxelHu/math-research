import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Finite-tree escape. Coordinates are in chronological order: `Fin.append u v`
adds the suffix `v` on the right. All sums are unconditioned Bernoulli masses. -/
namespace DerivativeDecay.Slabs

open scoped BigOperators

abbrev Word (I : Type*) (k : ℕ) := Fin k → I

variable {I : Type*}

def weight (p : I → ℝ) {k : ℕ} (u : Word I k) : ℝ := ∏ i, p (u i)

variable [Fintype I]

/-- The sum is over the actual finite set of good words, with no multiplicities. -/
def mass (p : I → ℝ) {k : ℕ} (A : Finset (Word I k)) : ℝ := ∑ u ∈ A, weight p u

open Classical in
private theorem mass_eq_indicator (p : I → ℝ) {k : ℕ} (A : Finset (Word I k)) :
    mass p A = ∑ u : Word I k, (if u ∈ A then weight p u else 0) := by
  classical
  rw [← Finset.sum_filter]
  simp [mass]

omit [Fintype I] in
theorem weight_nonneg (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {k : ℕ} (u : Word I k) :
    0 ≤ weight p u := Finset.prod_nonneg (fun i _ => hp (u i))

omit [Fintype I] in
theorem weight_append (p : I → ℝ) {k J : ℕ} (u : Word I k) (v : Word I J) :
    weight p (Fin.append u v) = weight p u * weight p v := by
  unfold weight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem sum_weight (p : I → ℝ) (h1 : ∑ i, p i = 1) (k : ℕ) :
    (∑ u : Word I k, weight p u) = 1 := by
  classical
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin k) i => p i)]
  simp [h1]

/-- Removing at least one atom of mass at least δ leaves mass at most 1 − δ. -/
private theorem missing_atom {V : Type*} [Fintype V] (q : V → ℝ)
    (hq : ∀ v, 0 ≤ q v) (h1 : ∑ v, q v = 1) (good : V → Prop)
    [DecidablePred good] {δ : ℝ} (hbad : ∃ v, ¬ good v ∧ δ ≤ q v) :
    (∑ v, if good v then q v else 0) ≤ 1 - δ := by
  classical
  obtain ⟨v, hv, hvδ⟩ := hbad
  let f : V → ℝ := fun x => if good x then q x else 0
  change ∑ x, f x ≤ _
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ v)]
  have hz : f v = 0 := if_neg hv
  rw [hz, add_zero]
  apply le_trans (b := ∑ x ∈ Finset.univ.erase v, q x)
  · apply Finset.sum_le_sum
    intro x _
    by_cases h : good x <;> simp [f, h, hq]
  · apply (le_sub_iff_add_le).2
    calc
      _ ≤ (∑ x ∈ Finset.univ.erase v, q x) + q v := add_le_add_right hvδ _
      _ = ∑ x, q x := Finset.sum_erase_add _ _ (Finset.mem_univ v)
      _ = 1 := h1

/-- One block of J ordinary letters, not a pre-assumed contraction of level masses. -/
theorem block_step (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {k J : ℕ} (A : Finset (Word I k)) (B : Finset (Word I (k+J))) {δ : ℝ}
    (parent : ∀ u v, Fin.append u v ∈ B → u ∈ A)
    (escape : ∀ u ∈ A, ∃ v : Word I J, Fin.append u v ∉ B ∧ δ ≤ weight p v) :
    mass p B ≤ mass p A * (1 - δ) := by
  classical
  let f : Word I (k+J) → ℝ := fun w => if w ∈ B then weight p w else 0
  let survive (u : Word I k) := ∑ v : Word I J, if Fin.append u v ∈ B then weight p v else 0
  have split : mass p B = ∑ u : Word I k, weight p u * survive u := by
    rw [mass_eq_indicator]
    change (∑ w, f w) = _
    rw [← (Fin.appendEquiv k J).sum_comp f, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    unfold survive
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change (if Fin.append u v ∈ B then weight p (Fin.append u v) else 0) = _
    by_cases h : Fin.append u v ∈ B <;> simp [h, weight_append]
  rw [split, mass_eq_indicator, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : u ∈ A
  · rw [if_pos hu]
    exact mul_le_mul_of_nonneg_left
      (missing_atom (fun v : Word I J => weight p v) (weight_nonneg p hp)
        (sum_weight p h1 J) (fun v => Fin.append u v ∈ B) (escape u hu))
      (weight_nonneg p hp u)
  · have hall (v : Word I J) : Fin.append u v ∉ B := fun hv => hu (parent u v hv)
    simp [hu, survive, hall]

/-- Only block-boundary heredity is needed. The bad suffix may depend on both the
level and the prefix. δ bounds the whole suffix's product weight from below. -/
theorem block_escape (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (E : (k : ℕ) → Finset (Word I k)) (J : ℕ) {δ : ℝ} (hδ : δ ≤ 1)
    (parent : ∀ n (u : Word I (n*J)) (v : Word I J),
      Fin.append u v ∈ E (n*J+J) → u ∈ E (n*J))
    (escape : ∀ n (u : Word I (n*J)), u ∈ E (n*J) →
      ∃ v : Word I J, Fin.append u v ∉ E (n*J+J) ∧ δ ≤ weight p v)
    (n : ℕ) : mass p (E (n*J)) ≤ (1 - δ)^n := by
  classical
  induction n with
  | zero =>
    rw [Nat.zero_mul, pow_zero]
    calc
      mass p (E 0) ≤ ∑ u : Word I 0, weight p u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => weight_nonneg p hp u)
      _ = 1 := sum_weight p h1 0
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (block_step p hp h1 _ _ (parent n) (escape n)).trans
      (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ))

/-- The one-letter form, with the escape lower bound on an actual letter probability. -/
theorem letter_escape (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (E : (k : ℕ) → Finset (Word I k)) {δ : ℝ} (hδ : δ ≤ 1)
    (parent : ∀ n (u : Word I n) (a : I),
      Fin.append u (fun _ : Fin 1 => a) ∈ E (n+1) → u ∈ E n)
    (escape : ∀ n (u : Word I n), u ∈ E n →
      ∃ a : I, Fin.append u (fun _ : Fin 1 => a) ∉ E (n+1) ∧ δ ≤ p a)
    (n : ℕ) : mass p (E n) ≤ (1 - δ)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    calc
      mass p (E 0) ≤ ∑ u : Word I 0, weight p u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => weight_nonneg p hp u)
      _ = 1 := sum_weight p h1 0
  | succ n ih =>
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ))
    apply block_step p hp h1 (J := 1)
    · intro u v hv
      have heq : (fun _ : Fin 1 => v 0) = v := funext (fun i => congrArg v (Subsingleton.elim 0 i))
      apply parent n u (v 0)
      rw [heq]
      exact hv
    · intro u hu
      obtain ⟨a, ha, hδa⟩ := escape n u hu
      exact ⟨fun _ => a, ha, by simpa [weight] using hδa⟩

omit [Fintype I] in
/-- Deleting one last letter preserves goodness, hence so does deleting a whole suffix. -/
theorem parent_of_suffix (E : (k : ℕ) → Finset (Word I k))
    (parent : ∀ n (w : Word I (n+1)), w ∈ E (n+1) → Fin.init w ∈ E n)
    {k : ℕ} (u : Word I k) (J : ℕ) (v : Word I J) :
    Fin.append u v ∈ E (k+J) → u ∈ E k := by
  induction J with
  | zero =>
    have hv : v = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [hv, Fin.append_elim0]
    exact id
  | succ j ih =>
    intro h
    apply ih (Fin.init v)
    have h' := parent (k+j) (Fin.append (m := k) (n := j+1) u v) h
    have heq : Fin.append u v = Fin.snoc (Fin.append u (Fin.init v)) (v (Fin.last j)) :=
      (congrArg (Fin.append u) (Fin.snoc_init_self v).symm).trans (Fin.append_snoc _ _ _)
    rw [heq] at h'
    simpa using h'

/-- Fixed-length bad suffixes under the original, one-letter prefix heredity. -/
theorem block_escape_of_prefix (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (E : (k : ℕ) → Finset (Word I k)) (J : ℕ) {δ : ℝ} (hδ : δ ≤ 1)
    (parent : ∀ k (w : Word I (k+1)), w ∈ E (k+1) → Fin.init w ∈ E k)
    (escape : ∀ n (u : Word I (n*J)), u ∈ E (n*J) →
      ∃ v : Word I J, Fin.append u v ∉ E (n*J+J) ∧ δ ≤ weight p v)
    (n : ℕ) : mass p (E (n*J)) ≤ (1 - δ)^n :=
  block_escape p hp h1 E J hδ (fun _ u v => parent_of_suffix E parent u J v) escape n

end DerivativeDecay.Slabs
