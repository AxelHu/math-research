import FourierEnvelopes.Circle

/-!
# Exact contraction kernel at every point

The identity applies to any family of complex rows. For letters indexed
by a sign and a positive frequency, disjoint normalized colours give the
ordinary complex Hermite partial-pairing polynomial.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
variable {k : A → ℤ} {v : J → A → ℂ}

theorem pair_at_point (d : A) (hn : ∀ a, k a ≠ 0) (t : Point)
    (v : J → A → ℂ) {i j : J} (h : i ≠ j) :
    activeSum d k (phased k v t) {{i,j}} =
      ∑ a, ∑ b, if k a + k b = 0 then v i a * v j b else 0 := by
  rw [active_pair d hn _ h]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · rename_i he
    rw [phased, phased, ← ContinuousMap.mul_apply, term_mul, he, term, char_zero,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  · rfl

def matchingPolynomial (C : Finset J → ℂ) (z : J → ℂ) : ℂ :=
  ∑ E : Finset (Finset J) with Pairing E,
    (-1 : ℂ)^E.card * ((∏ e ∈ E, C e) * ∏ i ∈ univ \ touched E, z i)

theorem wick_eq (d : A) (hn : ∀ a, k a ≠ 0) (t : Point) (C : Finset J → ℂ)
    (h : ∀ i j, i ≠ j → (∑ a, ∑ b, if k a + k b = 0 then v i a * v j b else 0) =
      C {i,j}) :
    wick d k (phased k v t) = matchingPolynomial C (fun i => poly k (v i) t) := by
  unfold wick matchingPolynomial
  refine sum_congr rfl fun E hE => congrArg _ (congrArg₂ (· * ·) ?_ ?_)
  · refine prod_congr rfl fun e he => ?_
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ((mem_filter.mp hE).2.1 e he)
    exact (pair_at_point d hn t v hij).trans (h i j hij)
  · unfold unpaired poly phased
    simp_rw [ContinuousMap.sum_apply]

omit [Fintype J] [DecidableEq J] in
theorem contraction_inverse (hi : Function.Injective k) (p : A → A)
    (hp : ∀ a, k (p a) = -k a) (v : J → A → ℂ) (i j : J) :
    (∑ a, ∑ b, if k a + k b = 0 then v i a * v j b else 0) =
      ∑ a, v i a * v j (p a) := by
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (p a) (mem_univ _)]
  · rw [hp, if_pos (add_neg_cancel _)]
  · intro b _ hb
    apply if_neg
    intro he
    apply hb
    apply hi
    rw [hp]
    omega

variable {B : Type*} [Fintype B]

def polarized (s : J → Bool) (w : J → B → ℂ) (i : J) (a : Bool × B) : ℂ :=
  if a.1 = s i then w i a.2 else 0

omit [Fintype J] [DecidableEq J] in
theorem contraction_signed (s : J → Bool) (w : J → B → ℂ) (i j : J) :
    (∑ a : Bool × B, polarized s w i a * polarized s w j (!a.1, a.2)) =
      if s i = s j then 0 else ∑ b, w i b * w j b := by
  rw [Fintype.sum_prod_type]
  cases h₁ : s i <;> cases h₂ : s j <;> simp [polarized, h₁, h₂]

omit [Fintype J] [DecidableEq J] in
theorem polarized_norm (s : J → Bool) (w : J → B → ℂ) (i : J) :
    (∑ a : Bool × B, ‖polarized s w i a‖^2) = ∑ b, ‖w i b‖^2 := by
  rw [Fintype.sum_prod_type]
  cases h : s i <;> simp [polarized, h]

variable {C : Type*} [DecidableEq C]

def kernel (s : J → Bool) (c : J → C) (e : Finset J) : ℂ :=
  if ∃ i ∈ e, ∃ j ∈ e, s i ≠ s j ∧ c i = c j then 1 else 0

omit [Fintype J] in
theorem kernel_pair (s : J → Bool) (c : J → C) (i j : J) :
    kernel s c {i,j} =
      if s i = s j then 0 else if c i = c j then 1 else 0 := by
  unfold kernel
  have he : (∃ a ∈ ({i,j} : Finset J), ∃ b ∈ ({i,j} : Finset J),
      s a ≠ s b ∧ c a = c b) ↔ s i ≠ s j ∧ c i = c j := by
    constructor
    · rintro ⟨a, ha, b, hb, hs, hc⟩
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hs rfl).elim
      · exact ⟨hs, hc⟩
      · exact ⟨hs.symm, hc.symm⟩
      · exact (hs rfl).elim
    · rintro ⟨hs, hc⟩
      exact ⟨i, by simp, j, by simp, hs, hc⟩
  simp only [he]
  by_cases hs : s i = s j <;> simp [hs]

/-- For orthonormal colours the partial-pairing polynomial permits exactly
the pairs of different signs and equal colour. -/
theorem wick_coloured (d : Bool × B) {k : Bool × B → ℤ}
    (hi : Function.Injective k) (hn : ∀ a, k a ≠ 0)
    (hp : ∀ a : Bool × B, k (!a.1, a.2) = -k a)
    (s : J → Bool) (c : J → C) (w : J → B → ℂ)
    (hw : ∀ i j, (∑ b, w i b * w j b) = if c i = c j then 1 else 0) (t : Point) :
    wick d k (phased k (polarized s w) t) =
      matchingPolynomial (kernel s c) (fun i => poly k (polarized s w i) t) := by
  apply wick_eq d hn
  intro i j _
  rw [contraction_inverse hi (fun a => (!a.1, a.2)) hp, contraction_signed, hw, kernel_pair]

end
end FourierEnvelopes
