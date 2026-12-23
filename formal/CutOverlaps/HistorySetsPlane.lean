import CutOverlaps.HistorySetsGrid

/-! The ambient cap from a Euclidean square grid. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
open Metric
open scoped ENNReal NNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


namespace Cap
variable {s : ℝ} {U V : Set ℂ}

theorem square (compact : IsCompact K) : Nets K 2 := by
  obtain ⟨M,pos,sub⟩ := compact.isBounded.subset_closedBall_lt 0 0
  refine ⟨(2*(M- -M+1))^2,?_⟩
  intro r hr small
  obtain ⟨G,_,cov,cost⟩ := interval (l := -M) (h := M) (by linarith) (half_pos hr) (by linarith)
  let pair : ℝ × ℝ → ℂ := fun x => x.1 + (x.2:ℂ)*Complex.I
  let V := (G ×ˢ G).image pair
  refine ⟨V,?_,?_⟩
  · intro z hz
    have norm : ‖z‖ ≤ M := by simpa [mem_closedBall] using sub hz
    obtain ⟨a,ha,lo⟩ := cov z.re (abs_le.mp ((Complex.abs_re_le_norm _).trans norm))
    obtain ⟨b,hb,hi⟩ := cov z.im (abs_le.mp ((Complex.abs_im_le_norm _).trans norm))
    refine ⟨_,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Real.dist_eq] at lo hi
    simp [pair]
    linarith
  have card : V.card ≤ G.card^2 :=
    Finset.card_image_le.trans_eq (by rw [Finset.card_product,sq])
  have count : (V.card:ℝ) ≤ (G.card:ℝ)^2 := by exact_mod_cast card
  have bound : (G.card:ℝ)*r ≤ 2*(M- -M+1) := by linarith
  rw [Real.rpow_two]
  refine (mul_le_mul_of_nonneg_right count (sq_nonneg r)).trans ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) bound _

theorem plane (compact : IsCompact K) : upperBox K ≤ ENNReal.ofReal 2 :=
  upper_le _ (by norm_num) (square compact).uniform

end Cap

end CutOverlaps.History.Sets
