import ProductFibres.ThroughZero
import Mathlib.Analysis.Convex.StrictConvexSpace

/-! Affine maps cannot have a positive-rank leaf inside an exact
distance level of a strictly convex norm. -/
noncomputable section
namespace ProductFibres.AffineLeaf

open Set Metric
local instance : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [StrictConvexSpace ℝ F]

/-- A strictly convex sphere contains no midpoint of two distinct
points of the sphere. This is applied to an actual affine image. -/
theorem affine_midpoint_closer (G : E →ᵃ[ℝ] F) (p : F) (x y : E)
    (hne : G x ≠ G y) (hSame : dist (G x) p=dist (G y) p) :
    dist (G (midpoint ℝ x y)) p < dist (G x) p := by
  have hx : G x ∈ closedBall p (dist (G x) p) := mem_closedBall.mpr le_rfl
  have hy : G y ∈ closedBall p (dist (G x) p) := mem_closedBall.mpr hSame.ge
  have hm := combo_mem_ball_of_ne hx hy hne (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  rw [G.map_midpoint]
  rw [midpoint_eq_smul_add]
  apply mem_ball.mp
  simpa only [smul_add,invOf_eq_inv,one_div] using hm

/-- If the derivative of the distance observation vanishes along the
indicated direction on a source ball, then the affine linear part
annihilates that direction. In the paper this contradicts the positive
leaf rank that is forced by a bad pin. -/
theorem affine_leaf_flat_implies_kernel (G : E →ᵃ[ℝ] F) (p : F)
    (x w : E) (R : ℝ) (hR : 0<R)
    (D : E → E →L[ℝ] ℝ)
    (hDeriv : ∀ z ∈ ball x R, HasFDerivAt (fun v => dist (G v) p) (D z) z)
    (hFlat : ∀ z ∈ ball x R, D z w=0) :
    G.linear w=0 := by
  let c := R/(‖w‖+1)
  have hc : 0 < c := div_pos hR (by positivity)
  let u := c • w
  have huR : ‖u‖ < R := by
    have h : ‖w‖/(‖w‖+1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have e : c*‖w‖ = R*(‖w‖/(‖w‖+1)) := by dsimp [c]; ring
    rw [show u=c • w from rfl,norm_smul,Real.norm_of_nonneg hc.le,e]
    exact mul_lt_of_lt_one_right hR h
  let line : ℝ → E := fun t => x+t • u
  let hObs : ℝ → ℝ := fun t => dist (G (line t)) p
  have hline (t : ℝ) : HasDerivAt line u t := by
    simpa [line] using (((hasDerivAt_id t).smul_const u).const_add x)
  have inB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : line t ∈ ball x R := by
    apply mem_ball.mpr
    rw [show line t=x+t • u from rfl,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt huR
  have hzero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt hObs 0 t := by
    have h := (hDeriv _ (inB t ht)).comp_hasDerivAt t (hline t)
    have he : D (line t) u = 0 := by
      rw [show u=c • w from rfl,map_smul,hFlat _ (inB t ht),smul_zero]
    exact he ▸ h
  have hconst (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : hObs t=hObs 0 := by
    have hD : ∀ a ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ hObs a :=
      fun a ha => (hzero a ha).differentiableAt
    have hNorm : ∀ a ∈ Icc (0:ℝ) 1, ‖deriv hObs a‖ ≤ (0:ℝ) := by
      intro a ha
      rw [(hzero a ha).deriv,norm_zero]
    have e := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le hD hNorm
      (by norm_num : (0:ℝ) ∈ Icc 0 1) ht
    rw [zero_mul] at e
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))
  have he₀ : line 0=x := by simp [line]
  have he₁ : line 1=x+u := by simp [line]
  have heMid : line (1/2)=midpoint ℝ x (x+u) := by
    rw [midpoint_eq_smul_add,invOf_eq_inv,show line (1/2)=x+(1/2:ℝ) • u from rfl]
    simp only [smul_add]
    module
  have hSame : dist (G x) p=dist (G (x+u)) p := by
    simpa only [hObs,he₀,he₁] using (hconst 1 (by norm_num)).symm
  have hMid : dist (G (midpoint ℝ x (x+u))) p=dist (G x) p := by
    simpa only [hObs,he₀,heMid] using hconst (1/2) (by norm_num)
  have hG : G (x+u) = G x := by
    by_contra! hn
    exact (affine_midpoint_closer G p x (x+u) hn.symm hSame).ne hMid
  have hlin : G.linear u = 0 := by
    have eq := G.map_vadd x u
    rw [vadd_eq_add,add_comm u x,hG,vadd_eq_add] at eq
    exact add_right_cancel ((zero_add (G x)).trans eq).symm
  have hCu : c • G.linear w = 0 := by simpa only [u,map_smul] using hlin
  exact (smul_eq_zero.mp hCu).resolve_left hc.ne'

/-- The affine image of the entire flat leaf direction space is the
zero subspace, not just the vanishing of one test vector. -/
theorem affine_flat_image_eq_bot (G : E →ᵃ[ℝ] F) (p : F)
    (x : E) (R : ℝ) (hR : 0<R) (W : Submodule ℝ E)
    (D : E → E →L[ℝ] ℝ)
    (hDeriv : ∀ z ∈ ball x R, HasFDerivAt (fun v => dist (G v) p) (D z) z)
    (hFlat : ∀ z ∈ ball x R, ∀ w ∈ W, D z w=0) :
    W.map G.linear = ⊥ := by
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hy
  exact (Submodule.mem_bot ℝ).mpr
    (affine_leaf_flat_implies_kernel G p x w R hR D hDeriv (fun z hz => hFlat z hz w hw))

/-- An affine leaf with nonzero image cannot have all its derivatives
flat on any open ball. This is the strictly convex geometric
contradiction in the affine-pins case. -/
theorem exists_nonflat_affine_direction (G : E →ᵃ[ℝ] F) (p : F)
    (x : E) (R : ℝ) (hR : 0<R) (W : Submodule ℝ E)
    (hnonzero : W.map G.linear ≠ ⊥)
    (D : E → E →L[ℝ] ℝ)
    (hDeriv : ∀ z ∈ ball x R, HasFDerivAt (fun v => dist (G v) p) (D z) z) :
    ∃ z ∈ ball x R, ∃ w ∈ W, D z w ≠ 0 := by
  by_contra hn
  push Not at hn
  exact hnonzero (affine_flat_image_eq_bot G p x R hR W D hDeriv hn)

end ProductFibres.AffineLeaf
