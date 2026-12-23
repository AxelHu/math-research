import CutOverlaps.PlaceSelectPulseGap

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

open scoped RealInnerProductSpace

def gain (V : Submodule ℝ ℂ) (K : Set ℂ) := (4*((finrank ℝ V:ℝ)+1)) * (diam K- -diam K+1)

theorem gain_pos (V : Submodule ℝ ℂ) (K : Set ℂ) : 0 < gain V K := by
  have hd : 0 ≤ diam K := diam_nonneg
  unfold gain
  exact mul_pos (by positivity) (by linarith)

theorem grid {U : Type*} (V : Submodule ℝ ℂ) (L : ℕ) (x : U → V)
    (bound : ∀ z, ‖x z‖ ≤ diam K) :
    ∃ G : Finset ℝ, (G.card:ℝ) ≤ gain V K * (2:ℝ)^L ∧
      ∃ code : U → Fin (finrank ℝ V) → G, ∀ z z', code z = code z' →
        dist (x z) (x z') < period L := by
  let b := stdOrthonormalBasis ℝ V
  let h := 4*((finrank ℝ V:ℝ)+1)
  have hp : 0 < h := by unfold h; positivity
  have h1 : 1 < h := by unfold h; linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ V)]
  let R := period L / h
  have Rpos : 0 < R := div_pos (period_pos L) hp
  have Rsmall : R < 1 := (div_lt_one hp).mpr (lt_of_le_of_lt
    (show period L ≤ 1 from (tolerance_anti (Nat.cast_nonneg L)).trans_eq
      (show tolerance 0 = 1 by simp [tolerance])) h1)
  obtain ⟨G,_,cover,count⟩ := Cap.interval (neg_le_self (show 0 ≤ diam K from diam_nonneg)) Rpos Rsmall
  have size : (G.card:ℝ) ≤ gain V K * (2:ℝ)^L := by
    change (G.card:ℝ) * (period L / h) ≤ diam K - -diam K + 1 at count
    rw [←mul_div_assoc,div_le_iff₀ hp,period,tolerance,Real.rpow_neg (by norm_num),
      Real.rpow_natCast,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at count
    exact count.trans_eq (by unfold gain h; ring)
  have loc : ∀ z i, ∃ y : G, dist ⟪b i,x z⟫ (y:ℝ) ≤ R := by
    intro z i
    have hh := norm_inner_le_norm (𝕜 := ℝ) (b i) (x z)
    rw [b.orthonormal.1 i,one_mul,Real.norm_eq_abs] at hh
    obtain ⟨y,hy,d⟩ := cover _ (abs_le.mp (hh.trans (bound z)))
    exact ⟨⟨y,hy⟩,d⟩
  choose f close using loc
  refine ⟨G,size,f,fun z z' heq => ?_⟩
  have each (i) : ‖⟪b i,x z-x z'⟫ • b i‖ ≤ R+R := by
    rw [norm_smul,b.orthonormal.1 i,mul_one,inner_sub_right,←dist_eq_norm]
    have e : f z i = f z' i := congrFun heq i
    exact (dist_triangle_right _ _ _).trans (add_le_add (close z i)
      (by rw [e]; exact close z' i))
  change dist (x z:ℂ) (x z':ℂ) < period L
  rw [dist_eq_norm,←Submodule.coe_sub,←Submodule.coe_norm,←b.sum_repr' (x z-x z')]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum (fun i _ => each i)).trans_lt ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have eq : h * R = period L := mul_div_cancel₀ _ hp.ne'
  unfold h at eq
  nlinarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ V)]

end Pulse
end Variation

end CutOverlaps.History.Sets
