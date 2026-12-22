import CutOverlaps.PairExpansion

/-! Any desired small Lipschitz bound on the error is achieved
by one long prefix, simultaneously over every outer word. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Swap
open TestGeometry

theorem sub_distance (a b c d : ℝ) :
    dist (a-b) (c-d) ≤ dist a c + dist b d := by
  rw [dist_eq_norm,sub_sub_sub_comm,dist_eq_norm,dist_eq_norm]
  exact norm_sub_le _ _

theorem add_distance (a b c d : ℝ) :
    dist (a+b) (c+d) ≤ dist a c + dist b d := by
  rw [dist_eq_norm,add_sub_add_comm,dist_eq_norm,dist_eq_norm]
  exact norm_add_le _ _

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {h : ℝ → ℝ}
    (d : Distortion.Data f segment)

include d in
theorem uniform_residue (hh : Regular h) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m : ℕ} (w : Word A m), ∀ x ∈ segment, ∀ y ∈ segment,
      dist (residue h (product f w) x) (residue h (product f w) y) ≤ K * dist x y := by
  obtain ⟨D,pos,hD⟩ := bounded hh.analytic
  have nn := div_nonneg d.rate_nonneg (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le
  refine ⟨d.rate / Real.log 2 + D,add_pos_of_nonneg_of_pos nn pos,?_⟩
  intro m w x hx y hy
  rw [add_mul,residue,residue]
  exact (sub_distance _ _ _ _).trans (add_le_add (distortion d w hx hy) (hD x hx y hy))

include d in
theorem small_remainder (hh : Regular h) {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, ∀ (i j : A) {b m : ℕ} (t : Word A b) (w : Word A m),
      ∀ x ∈ segment, ∀ y ∈ segment,
      dist (remainder h f i j t n w x) (remainder h f i j t n w y) ≤ ε * dist x y := by
  obtain ⟨K,hK,rate⟩ := uniform_residue d hh
  have twice : 0 < 2*K := mul_pos zero_lt_two hK
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos pos twice) d.small.2
  have small := (lt_div_iff₀' twice).mp hn
  refine ⟨n,?_⟩
  intro i j b m t w x hx y hy
  have one (bit : Bool) :
      let L := product f (side i j t n bit)
      dist (residue h (product f w) (L x)) (residue h (product f w) (L y)) ≤
        K * (d.ρ ^ n * dist x y) := by
    let v := side i j t n bit
    have stays : MapsTo (product f v) segment segment :=
      Components.compose_invariant d.forward (n + (1 + (1 + b))) (extend v)
    have close := contracts d v hx hy
    refine (rate w _ (stays hx) _ (stays hy)).trans (mul_le_mul_of_nonneg_left
      (close.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)) hK.le)
    exact pow_le_pow_of_le_one d.small.1.le d.small.2.le (Nat.le_add_right _ _)
  rw [remainder,remainder]
  refine ((sub_distance _ _ _ _).trans (add_le_add (one false) (one true))).trans ?_
  exact (show _ = 2*K*d.ρ^n * dist x y by ring).trans_le
    (mul_le_mul_of_nonneg_right small.le dist_nonneg)

end CutOverlaps.Line.Swap
