import CutOverlaps.ClockPacketEstimate

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

theorem child_digit (k : ℕ) (x : ℝ) :
    2 * digit k 0 x ≤ digit (k+1) 0 x ∧ digit (k+1) 0 x ≤ 2 * digit k 0 x + 1 := by
  have a := Phase.lower k 0 x
  have b := Phase.upper k 0 x
  rw [Phase.finer] at a b
  have p := period_pos (k+1)
  have u : (2:ℝ) * digit k 0 x < digit (k+1) 0 x + (1:ℝ) := by
    apply lt_of_mul_lt_mul_right _ p.le
    linarith only [a,Phase.upper (k+1) 0 x]
  have v : (digit (k+1) 0 x:ℝ) < 2 * digit k 0 x + (2:ℝ) := by
    apply lt_of_mul_lt_mul_right _ p.le
    linarith only [b,Phase.lower (k+1) 0 x]
  have u' : 2 * digit k 0 x < digit (k+1) 0 x + 1 := by exact_mod_cast u
  have v' : digit (k+1) 0 x < 2 * digit k 0 x + 2 := by exact_mod_cast v
  omega

variable {K : Set unitInterval} (q : Source K)

theorem bit_scale (k : ℕ) :
    entropy q.paths univ (location q.model (k+1)) (location q.model k) ≤ 1 := by
  have h : Lists (location q.model (k+1)) (location q.model k) 2 := by
    intro x
    let a := 2 * digit k 0 (q.output x)
    let parts := fun i : Fin 2 => {z | digit (k+1) 0 (q.output z) = a + i.val}
    classical
    refine ⟨Finset.univ.image parts,Finset.card_image_le.trans (by simp),?_⟩
    intro y hy
    have eq : digit k 0 (q.output y) = digit k 0 (q.output x) :=
      (location_at q.model k x y).mp hy
    have hr := child_digit k (q.output y)
    rw [eq] at hr
    let d := digit (k+1) 0 (q.output y)
    have range : a ≤ d ∧ d ≤ a + 1 := hr
    let i : Fin 2 := ⟨(d-a).toNat,by omega⟩
    have same : a + (i.val:ℤ) = d := by dsimp only [i]; omega
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    unfold parts
    rw [same]
    exact Set.ext fun z => (location_at q.model (k+1) y z).symm
  have e := h.price q.paths (by decide) MeasurableSet.univ
  rw [probReal_univ,one_mul,bits,one_div,Real.log_inv,neg_neg,Nat.cast_ofNat,
    div_self log_two_pos.ne'] at e
  exact e

theorem point_zero : pointPrice q 0 ≤ three := by
  refine fixed_bill q.paths (location_at q.model 0) ?_
  intro x y _
  have h : period 0 = 1 := by simp [period,tolerance]
  rw [h]
  change |q.output x - q.output y| ≤ 1
  obtain ⟨ax,bx⟩ := q.output_in x
  obtain ⟨ay,by'⟩ := q.output_in y
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem point_lipschitz (k j : ℕ) : pointPrice q (k+j) ≤ pointPrice q k + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := Shared.joint q.paths (location q.model (k+j+1)) (location q.model (k+j))
    unfold pointPrice at *
    rw [Nat.cast_succ,←Nat.add_assoc]
    linarith only [ih,e,bit_scale q (k+j)]

theorem point_bound (v : ℕ) : pointPrice q v ≤ three + v := by
  simpa only [zero_add] using
    (point_lipschitz q 0 v).trans (add_le_add (point_zero q) le_rfl)

theorem point_nonneg (v : ℕ) : 0 ≤ pointPrice q v :=
  entropy_nonneg q.paths MeasurableSet.univ _ _

theorem point_mono : Monotone (pointPrice q) :=
  fun _ _ h => Shared.monotone q.paths (location_refines q.model h) (blank _)

end DistinctPressure.PacketGain.Clock
