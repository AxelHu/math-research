import CutOverlaps.StepPotential

/-! Double one side while keeping the other fixed. Both coordinates
of the test are Lipschitz, even at atoms near the edge of a box. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace CutOverlaps.Step.Plane
open Dictionary Cells

theorem sum_contrast {e : ℕ} (he : 0 < e) {A B C D : ℤ → ℝ} {b : ℤ}
    (h : ∀ j : ℕ, j < e → Real.log 2 + A (b+j) - B (b+j) ≤ C (b+j) - D (b+j)) :
    Real.log 2 + average e A b - average e B b ≤ average e C b - average e D b := by
  have p : 0 < (e:ℝ) := by positivity
  have k := Finset.sum_le_sum (s := Finset.range e) fun j hj => h j (Finset.mem_range.mp hj)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at k
  unfold average
  field_simp
  linarith only [k]

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → GridPoint)

def test (d e : ℕ) := smooth d e (fraction μ x d e)

theorem row {d e : ℕ} (hd : 0 < d) {y : X} (h : 0 < μ.real ((label x).atPoint y))
    (j : ℕ) (hj : j < e) :
    let b := (x y).2 + (j:ℤ)
    let a := (x y).1
    Real.log 2 + average d (fun p => Real.log (mass μ x d e (p,b))) a -
      average (d+d) (fun p => Real.log (mass μ x (d+d) e (p,b))) a ≤
      average d (fun p => fraction μ x d e (p,b)) (a+d) -
      average d (fun p => fraction μ x d e (p,b)) a := by
  intro b a
  have pd : 0 < (d:ℝ) := by positivity
  have key := Finset.sum_le_sum (s := Finset.range d) fun i hi =>
    unit_step μ x (mass_live μ x (Finset.mem_range.mp hi) hj h)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show ∀ i : ℕ, (x y).1 + (i:ℤ) + d = (x y).1 + d + i by intro; ring] at key
  rw [average_double]
  unfold average
  dsimp only [a,b]
  field_simp
  linarith only [key]

theorem step {d e : ℕ} (hd : 0 < d) (he : 0 < e) {y : X}
    (h : 0 < μ.real ((label x).atPoint y)) :
    Real.log 2 + potential μ x d e (x y) - potential μ x (d+d) e (x y) ≤
      test μ x d e (x y + ((d:ℤ),0)) - test μ x d e (x y) := by
  simp only [potential,test,smooth,Prod.fst_add,Prod.snd_add,add_zero]
  apply sum_contrast he
  exact row μ x hd h

def level (d e : ℕ) := ∫ y, potential μ x d e (x y) ∂μ

def response (f : GridPoint → ℝ) (z : GridPoint) := ∫ y, f (x y + z) ∂μ

def gain (d e : ℕ) :=
  response μ x (test μ x d e) ((d:ℤ),0) - response μ x (test μ x d e) 0

theorem doubling {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    Real.log 2 + level μ x d e - level μ x (d+d) e ≤ gain μ x d e := by
  have h :
      (∫ y, Real.log 2 + potential μ x d e (x y) - potential μ x (d+d) e (x y) ∂μ) ≤
      ∫ y, test μ x d e (x y + ((d:ℤ),0)) - test μ x d e (x y) ∂μ := by
    refine integral_mono_ae Integrable.of_finite Integrable.of_finite ?_
    filter_upwards [Angles.live_ae μ (label x)] with y hy
    exact step μ x hd he hy
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const,probReal_univ,one_smul,
      integral_sub Integrable.of_finite Integrable.of_finite] at h
  unfold level gain response
  simpa only [add_zero] using h

end CutOverlaps.Step.Plane
