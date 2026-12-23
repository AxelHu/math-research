import CutOverlaps.PlaceSelectComplexAmplitude

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {t : ℂ} {Z B U V : Mat}

def sampleAt (B U : Mat) (t : ℂ) (i j : ℕ) : ℂ :=
  (middle B U t i * up t j B).trace

theorem filterable (large : 1 < ‖t‖) (b : ∀ i j, B i j ≠ 0) (u : U ≠ 0) :
    ∃ f, Ample f ∧ ∀ i, f i ≠ 0 → Ample (sampleAt B U t i) := by
  by_cases r : bottom U
  · refine ⟨_,rising_ample large b r,fun i h => ?_⟩
    have eq : sampleAt B U t i =
        wave t (fixed B (middle B U t i)) (rising B (middle B U t i))
          (falling B (middle B U t i)) := funext fun j => tr_wave _ _ _ j
    rw [eq]
    exact sparse large (.inr (.inl h))
  have z : U 0 0 ≠ 0 ∨ U 0 1 ≠ 0 := by
    by_contra! bad
    unfold bottom at r
    push Not at r
    apply u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bad.1,bad.2,r.1,r.2]
  refine ⟨_,falling_ample large b z,fun i h => ?_⟩
  have eq : sampleAt B U t i =
      wave t (fixed B (middle B U t i)) (rising B (middle B U t i))
        (falling B (middle B U t i)) := funext fun j => tr_wave _ _ _ j
  rw [eq]
  exact sparse large (.inr (.inr h))

theorem choose_pair (large : 1 < ‖t‖) (nr : t.im ≠ 0) (b : ∀ i j, B i j ≠ 0)
    (n : Z.det ≠ 0) (z : off Z) (u : U ≠ 0) (v : V ≠ 0) :
    ∃ i < 9, ∃ j < 45, (sampleAt B Z t i j ^ 2).im ≠ 0 ∧
      sampleAt B U t i j ≠ 0 ∧ sampleAt B V t i j ≠ 0 := by
  obtain ⟨f,hf,kf⟩ := filterable large b u
  obtain ⟨g,hg,kg⟩ := filterable large b v
  obtain ⟨i,hi,a,c,h,k⟩ := four (fixed_ample large b z)
    (rising_ample large b (bottom_of_det n)) hf hg
  obtain ⟨j,hj,m,r,s⟩ := forty_five large nr a c (falling B (middle B Z t i))
    (kf i h) (kg i k)
  exact ⟨i,hi,j,hj,by rw [sampleAt,tr_wave]; exact m,r,s⟩

end Twist

end CutOverlaps.PlaceSelect
