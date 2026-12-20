import SpectralSampling.Dictionaries

/-!
# Combining repeated frequencies and filling unused slots

The raw packet used to define best error may repeat eigenvalues.
First occurrences receive the combined coefficients. All other slots
receive zero and fresh phases outside the finite input list.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter Real

theorem phase_injective_interval {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (he : unitPhase x = unitPhase y) : x = y := by
  have hy' : unitPhase y ≠ 0 := Complex.exp_ne_zero _
  have hz : unitPhase (x-y) = 1 := by
    apply mul_right_cancel₀ hy'
    rw [← phase_add, sub_add_cancel, he, one_mul]
  rw [unitPhase, Complex.exp_eq_one_iff] at hz
  obtain ⟨n,hn⟩ := hz
  have hreal : x-y = n := by
    apply Complex.ofReal_injective
    have hp : (2:ℂ) * Real.pi * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    apply mul_right_cancel₀ hp
    push_cast at hn ⊢
    rw [← hn]
    ring
  have hl : (-1:ℤ) < n := by
    exact_mod_cast (show (-1:ℝ) < (n:ℝ) by linarith [hx.1,hy.2])
  have hu : n < 1 := by
    exact_mod_cast (show (n:ℝ) < 1 by linarith [hx.2,hy.1])
  rw [show n = 0 by omega, Int.cast_zero] at hreal
  exact sub_eq_zero.mp hreal

def spare (j : ℕ) := ((j:ℝ)+2)⁻¹

theorem spare_injective : Function.Injective (fun j => unitPhase (spare j)) := by
  have hs (j : ℕ) : spare j ∈ Set.Ioo (0:ℝ) 1 := by
    unfold spare
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg (α := ℝ) j)])⟩
  intro i j he
  have h := phase_injective_interval (hs i) (hs j) he
  unfold spare at h
  exact_mod_cast add_right_cancel (inv_inj.mp h)

theorem fresh_phases (θ : ℕ → ℝ) (m : ℕ) :
    ∃ N : ℕ, ∀ i < m, ∀ j : ℕ, unitPhase (θ i) ≠ unitPhase (spare (j+N)) := by
  let S := Set.range (fun i : Fin m => unitPhase (θ i))
  have hs : S.Finite := Set.finite_range _
  have hf := hs.preimage (spare_injective.injOn (s := _))
  obtain ⟨a,ha⟩ := hf.bddAbove
  refine ⟨a+1, ?_⟩
  intro i hi j he
  have hu : j+(a+1) ≤ a := ha (show unitPhase (spare (j+(a+1))) ∈ S from ⟨⟨i,hi⟩,he⟩)
  omega

variable (θ : ℕ → ℝ)

def firstIndex (i : ℕ) := Nat.find
  (show ∃ j, unitPhase (θ j) = unitPhase (θ i) from ⟨i,rfl⟩)

theorem first_phase (i : ℕ) :
    unitPhase (θ (firstIndex θ i)) = unitPhase (θ i) :=
  Nat.find_spec (show ∃ j, unitPhase (θ j) = unitPhase (θ i) from ⟨i,rfl⟩)

theorem first_min {i j : ℕ} (he : unitPhase (θ j) = unitPhase (θ i)) :
    firstIndex θ i ≤ j := Nat.find_min' _ he

theorem first_le (i : ℕ) : firstIndex θ i ≤ i := first_min θ rfl

theorem first_eq {i j : ℕ} (he : unitPhase (θ i) = unitPhase (θ j)) :
    firstIndex θ i = firstIndex θ j :=
  le_antisymm (first_min θ ((first_phase θ j).trans he.symm))
    (first_min θ ((first_phase θ i).trans he))

theorem first_idempotent (i : ℕ) : firstIndex θ (firstIndex θ i) = firstIndex θ i :=
  first_eq θ (first_phase θ i)

def fill (m N i : ℕ) := if i < m ∧ firstIndex θ i = i then θ i else spare (i+N)

theorem fill_injective {m N : ℕ}
    (hf : ∀ i < m, ∀ j : ℕ, unitPhase (θ i) ≠ unitPhase (spare (j+N))) :
    Function.Injective (fun i => unitPhase (fill θ m N i)) := by
  intro i j he
  simp only [fill] at he
  split at he <;> split at he
  · next hi hj =>
      exact hi.2.symm.trans ((first_eq θ he).trans hj.2)
  · next hi _ => exact False.elim (hf i hi.1 j he)
  · next _ hj => exact False.elim (hf j hj.1 i he.symm)
  · exact Nat.add_right_cancel (spare_injective he)

theorem fill_at_first {m i : ℕ} (N : ℕ) (hi : i < m) :
    unitPhase (fill θ m N (firstIndex θ i)) = unitPhase (θ i) := by
  rw [fill, if_pos ⟨lt_of_le_of_lt (first_le θ i) hi, first_idempotent θ i⟩, first_phase]

end
end SpectralSampling
