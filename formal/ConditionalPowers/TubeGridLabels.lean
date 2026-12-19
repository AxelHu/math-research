import ConditionalPowers.AffineTubeGrid
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric Set
open scoped NNReal ENNReal
namespace ConditionalPowers.TubeGridLabels
open LabelNetGeometry AffineTubeGrid
abbrev E (b : ℕ) := EuclideanSpace ℝ (Fin b)
def tag {b : ℕ} (r : ℝ) (x : E b) : Fin b → ℤ := gridLabel fun i => x i / r

theorem measurable_tag {b : ℕ} (r : ℝ) : Measurable (tag (b:=b) r) := by
  apply measurable_pi_lambda
  intro j
  exact Int.measurable_floor.comp ((PiLp.continuous_apply 2 (fun _ : Fin b => ℝ) j).measurable.div_const _)

theorem tag_mem {b : ℕ} (r : ℝ) (hr : 0 < r) (x z : E b) (n : ℕ)
    (hx : dist x z ≤ n*r) :
    tag r x ∈ labelWindow (fun i => z i / r) n := by
  apply Fintype.mem_piFinset.mpr
  intro j
  apply Finset.mem_Icc.mpr
  apply bounded_floor
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  exact (show |x j-z j| ≤ dist x z from PiLp.dist_apply_le x z j).trans hx

/-- Labels of scale-r grid cells which contain any point of the truncated tube. -/
theorem tube_cells {b : ℕ} (A : AffineSubspace ℝ (E b)) (hA : (A:Set (E b)).Nonempty)
    (z : E b) (R : ℝ) (hR : 0 ≤ R) (r : ℝ≥0) (hr : 0 < r) :
    ∃ F : Finset (Fin b → ℤ),
      (∀ x ∈ closedBall z R ∩ tube A r, tag r x ∈ F) ∧
      (F.card : ℝ) ≤ 7^b * (1+2*(2*R+4*r)/r)^Module.finrank ℝ A.direction := by
  classical
  obtain ⟨C,hC,hcard⟩ := truncated_cover A hA z R hR r hr
  let K := fun y : E b => labelWindow (fun i => y i / (r:ℝ)) 3
  refine ⟨C.biUnion K, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hC hx)
    exact Finset.mem_biUnion.mpr ⟨y,hy,tag_mem r (by exact_mod_cast hr) x y 3
      (by simpa using mem_closedBall.mp hxy)⟩
  · have hbound : (C.biUnion K).card ≤ C.card * 7^b := by
      calc
        _ ≤ ∑ y ∈ C, (K y).card := Finset.card_biUnion_le
        _ = _ := by simp [K,label_window_card]
    have H : ((C.biUnion K).card:ℝ) ≤ (C.card:ℝ)*7^b := by exact_mod_cast hbound
    calc
      _ ≤ _ := H
      _ ≤ _ := by rw [mul_comm (C.card:ℝ)]; gcongr

theorem cell_diameter {b : ℕ} (r : ℝ) (hr : 0 < r) (x y : E b) (h : tag r x = tag r y) :
    dist x y ≤ ((b:ℝ)+1)*r := by
  have hs (i : Fin b) : dist (x i) (y i) ≤ r := by
    have hi : ⌊x i / r⌋ = ⌊y i / r⌋ := congrFun h i
    rw [Real.dist_eq, ← div_le_one hr, ← abs_of_pos hr, ← abs_div, sub_div]
    have h₁ := Int.floor_le (x i/r)
    have h₂ := Int.lt_floor_add_one (x i/r)
    have h₃ := Int.floor_le (y i/r)
    have h₄ := Int.lt_floor_add_one (y i/r)
    rw [hi] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh : dist x y ^ 2 ≤ (b:ℝ)*r^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hs i) 2).trans_eq (by simp)
  have hb : (b:ℝ) ≤ ((b:ℝ)+1)^2 := by nlinarith [sq_nonneg (b:ℝ),Nat.cast_nonneg (α:=ℝ) b]
  have hh' := mul_le_mul_of_nonneg_right hb (sq_nonneg r)
  nlinarith [dist_nonneg (x:=x) (y:=y), show 0 ≤ ((b:ℝ)+1)*r by positivity]
end ConditionalPowers.TubeGridLabels
