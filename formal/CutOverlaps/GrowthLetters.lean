import CutOverlaps.GrowthFraction

/-! One common degree parameter controls the finitely many
generators, including the oscillation of their denominators. -/

noncomputable section
open Set Polynomial MobiusOverlaps.Cuts
namespace CutOverlaps.Growth
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {J : Set ℂ}

def Quotients (g : A → ℂ → ℂ) (J : Set ℂ) : Prop :=
  ∀ i, ∃ P Q : ℂ[X], ∀ z ∈ J, Q.eval z ≠ 0 ∧ g i z = P.eval z / Q.eval z

theorem denominator (compact : IsCompact J) (live : J.Nonempty) (Q : ℂ[X])
    (away : ∀ z ∈ J, Q.eval z ≠ 0) :
    ∃ d : ℕ, ∀ x ∈ J, ∀ y ∈ J, ‖Q.eval x‖ ≤ (2:ℝ)^d * ‖Q.eval y‖ := by
  have cont : ContinuousOn (fun x => ‖Q.eval x‖) J :=
    (show Continuous (fun x => Q.eval x) from
      continuous_iff_continuousAt.mpr fun x => (Q.hasDerivAt x).continuousAt).norm.continuousOn
  obtain ⟨a,_,upper⟩ := compact.exists_isMaxOn live cont
  obtain ⟨b,hb,lower⟩ := compact.exists_isMinOn live cont
  have low := norm_pos_iff.mpr (away b hb)
  obtain ⟨d,high⟩ := pow_unbounded_of_one_lt (‖Q.eval a‖/‖Q.eval b‖)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨d,fun _ hx _ hy => ?_⟩
  exact (upper hx).trans (((div_lt_iff₀ low).mp high).le.trans
    (mul_le_mul_of_nonneg_left (lower hy) (by positivity)))

theorem Quotients.letter (h : Quotients g J) (compact : IsCompact J) (live : J.Nonempty) (i) :
    ∃ m : ℕ, Nonempty (Fraction J (g i) m) := by
  obtain ⟨P,Q,valid⟩ := h i
  have away (z) (hz : z ∈ J) := (valid z hz).1
  obtain ⟨d,cost⟩ := denominator compact live Q away
  let m := max d (max P.natDegree Q.natDegree)
  have sizes : max P.natDegree Q.natDegree ≤ m := le_max_right _ _
  refine ⟨m,⟨⟨P,Q,(le_max_left _ _).trans sizes,(le_max_right _ _).trans sizes,
    ?_,away,?_⟩⟩⟩
  · intro z hz
    rw [(valid z hz).2,div_mul_cancel₀ _ (away z hz)]
  intro x hx y hy
  refine (cost x hx y hy).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (le_max_left _ _)) (norm_nonneg _)

theorem Quotients.common [Finite A] (h : Quotients g J) (compact : IsCompact J)
    (live : J.Nonempty) : ∃ m : ℕ, Nonempty (∀ i, Fraction J (g i) m) := by
  choose d each using h.letter compact live
  obtain ⟨m,high⟩ := (Set.finite_range d).bddAbove
  exact ⟨m,⟨fun i => (Classical.choice (each i)).enlarge (high (Set.mem_range_self i))⟩⟩

def word {m : ℕ} (letters : ∀ i, Fraction J (g i) m)
    (forward : ∀ i, MapsTo (g i) J J) (n : ℕ) (x : Path A) :
    Fraction J (composeMaps g n x) ((m+1)^n) := by
  induction n with
  | zero =>
    rw [pow_zero,composeMaps]
    exact Fraction.identity J
  | succ n ih =>
    rw [pow_succ,composeMaps]
    exact ih.compose (letters (x n)) (forward _)

end CutOverlaps.Growth
