import CutOverlaps.WindowProfile
import CutOverlaps.LocalLists
import CutOverlaps.SecantPrice

/-! The conditional output has a constant list at fast prefixes.
At every other prefix the list costs at most d(L+3) bits,
uniformly over the unknown starting depth. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Cells Components Observation Angles

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X]
    [Fintype K] [MeasurableSingletonClass A] [Fintype A]
    {f : A → Action X} (s : Presentation f K)
    {n u L : ℕ} {x y : Path A}

def fast (n L : ℕ) (x : Path A) :=
  ∀ y : Path A, block 0 n y = block 0 n x →
    dist (s.point x) (s.point y) ≤ period L/2 *
      dist (s.point (shift n x)) (s.point (shift n y))

theorem tail_distance (hit : y ∈ (s.rows n u).atPoint x) :
    dist (s.point (shift n x)) (s.point (shift n y)) ≤ 2 * period u :=
  s.lower _ _ _ (period_pos _).le (Coding.within_of_cell hit.2)

theorem shallow (L : ℕ) (hit : y ∈ (s.rows n u).atPoint x) :
    dist (s.point x) (s.point y) ≤ (2:ℝ)*2^L*period (u+L) := by
  have e : multiply f n y = multiply f n x := multiply_depends f n hit.1
  rw [←s.word n x,←s.word n y,e]
  refine ((multiply f n x).contracts _ _).trans ((s.tail_distance hit).trans_eq ?_)
  rw [period_add]
  calc
    _ = 2*period u*((2:ℝ)^L*period L) := by rw [TestGeometry.cancel_period,mul_one]
    _ = _ := by ring

theorem deep (h : s.fast n L x) (hit : y ∈ (s.rows n u).atPoint x) :
    dist (s.point x) (s.point y) ≤ period (u+L) := by
  rw [period_add]
  exact (h y hit.1).trans ((mul_le_mul_of_nonneg_left (s.tail_distance hit)
    (half_pos (period_pos L)).le).trans_eq (by ring))

variable (p : Process A)

theorem wide_list (n u L : ℕ) :
    Lists (s.coding.cell 0 (u+L)) (s.rows n u) (boxes K (2*2^L)) := by
  intro x
  obtain ⟨t,c,_,cover⟩ := spatial_cells s.coding (u+L) (2*2^L) x
  refine ⟨t,c,?_⟩
  intro y hit
  apply cover
  intro i
  push_cast
  exact (s.upper x y i).trans (s.shallow L hit)

theorem narrow_list [Nonempty A] {B : Set (Path A)} (mB : MeasurableSet B)
    (quick : ∀ x ∈ B, s.fast n L x) (u : ℕ) :
    entropy p.law B (s.coding.cell 0 (u+L)) (s.rows n u) ≤
      p.law.real B * bits (1/(boxes K 1:ℝ)) := by
  apply price_on p.law mB (by unfold boxes; positivity)
  intro x hx
  obtain ⟨t,c,_,cover⟩ := spatial_cells s.coding (u+L) 1 x
  refine ⟨t,c,?_⟩
  intro y hit
  apply cover
  intro i
  rw [Nat.cast_one,one_mul]
  exact (s.upper x y i).trans (s.deep (quick x hx) hit)

end CutOverlaps.Phase.Presentation
