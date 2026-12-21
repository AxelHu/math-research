import CutOverlaps.PhaseChoice

/-! A single deterministic grid translation for an arbitrary
finite-dimensional random vector. Only a sparse set of output
levels is needed. At every power-of-two level k ≥ 4, the distance
threshold is 2⁻ᵏ/(8k), and the bad mass is at most d/k. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Phase

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → I → ℝ} {k : ℕ}

theorem window (hf : ∀ i, Measurable (fun x => f x i)) (hk : 4 ≤ k) (a : ℝ) :
    ∃ b, a ≤ b ∧ b + period (2*k) ≤ a + period k ∧
      ∀ θ, b ≤ θ → θ ≤ b + period (2*k) →
        μ.real (edge f k θ (radius k)) ≤ (Fintype.card I:ℝ)/k := by
  obtain ⟨i,small⟩ := choose μ hf (show 0 < k by omega) a
  obtain ⟨left,right⟩ := candidate_bounds hk a i
  refine ⟨_,left,right,fun θ lo hi => (measureReal_mono ?_).trans small⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j,enclosed lo
    (hi.trans (add_le_add le_rfl (next_small hk))) hj⟩

def level (n : ℕ) := (2:ℕ)^(n+2)

theorem level_succ (n : ℕ) : level (n+1) = 2*level n := by
  rw [level,level,show n+1+2 = (n+2)+1 by omega,pow_succ,mul_comm]

theorem level_big (n : ℕ) : 4 ≤ level n := by
  induction n with
  | zero => norm_num [level]
  | succ n ih => rw [level_succ]; omega

theorem fixed (hf : ∀ i, Measurable (fun x => f x i)) :
    ∃ θ : ℝ, ∀ n : ℕ, 2 ≤ n →
      μ.real (edge f (2^n) θ (radius (2^n))) ≤ (Fintype.card I:ℝ)/(↑((2:ℕ)^n):ℝ) := by
  have step (n : ℕ) (a : ℝ) : ∃ b, a ≤ b ∧
      b + period (level (n+1)) ≤ a + period (level n) ∧
      ∀ θ, b ≤ θ → θ ≤ b + period (level (n+1)) →
        μ.real (edge f (level n) θ (radius (level n))) ≤
          (Fintype.card I:ℝ)/(level n:ℝ) := by
    rw [level_succ]
    exact window μ hf (level_big n) a
  choose advance spec using step
  let t : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 0 (fun n a => advance n a)
  have inc : Monotone t := monotone_nat_of_le_succ fun n => (spec n (t n)).1
  have dec : Antitone (fun n => t n + period (level n)) :=
    antitone_nat_of_succ_le fun n => (spec n (t n)).2.1
  have up (n m : ℕ) : t m ≤ t n + period (level n) := by
    rcases le_total m n with h|h
    · exact (inc h).trans (le_add_of_nonneg_right (period_pos _).le)
    exact (le_add_of_nonneg_right (period_pos _).le).trans (dec h)
  have bd : BddAbove (range t) := ⟨_,by rintro _ ⟨m,rfl⟩; exact up 0 m⟩
  let θ := ⨆ n, t n
  have all (n : ℕ) : μ.real (edge f (level n) θ (radius (level n))) ≤
      (Fintype.card I:ℝ)/(level n:ℝ) :=
    (spec n (t n)).2.2 θ (le_ciSup bd (n+1)) (ciSup_le (up (n+1)))
  refine ⟨θ,fun n hn => ?_⟩
  have a := all (n-2)
  rw [level,Nat.sub_add_cancel hn] at a
  exact a

end CutOverlaps.Phase
