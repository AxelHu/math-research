import ExposureLength.GraphSeparation

/-! A minimizing point of a finite maximum on a closed ball in
the polar gives a supporting form. The supporting form has an
explicit upper bound relative to a prescribed nearby form. -/

noncomputable section
namespace TangentChains.Depth

open Metric
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {K : Set E} {R : E → ℝ} {x y : E} {r c D : ℝ} {g : E →ₗ[ℝ] ℝ}
    {G : ι → E →ₗ[ℝ] ℝ}

def graphMap (G : ι → E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E × (ι → ℝ) :=
  LinearMap.prod LinearMap.id (LinearMap.pi G)

theorem graph_separate
    (hm : ∀ p ∈ polar K R, p ∈ closedBall x r → ∃ i, c ≤ G i p) :
    ∃ L : E × (ι → ℝ) →L[ℝ] ℝ, (∀ w ∈ ball x r ×ˢ below ι c, L w < 0) ∧
      ∀ p ∈ polar K R, 0 ≤ L (graphMap G p) := by
  let U := ball x r ×ˢ below ι c
  let V := graphMap G '' polar K R
  have hu : Convex ℝ U := (convex_ball x r).prod (below_convex ι c)
  have ho : IsOpen U := isOpen_ball.prod (below_open ι c)
  have hv : Convex ℝ V := (polar_convex K R).linear_image _
  have hd : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro _ hU ⟨p,hp,rfl⟩
    obtain ⟨i,hi⟩ := hm p hp (ball_subset_closedBall hU.1)
    exact hi.not_gt (hU.2 i)
  obtain ⟨L,u,hL,hL'⟩ := geometric_hahn_banach_open hu ho hv hd
  have h0 : u ≤ 0 := by simpa using hL' _ ⟨0,polar_zero K R,rfl⟩
  refine ⟨L,fun w hw => (hL _ hw).trans_le h0,?_⟩
  intro p hp
  by_contra! hn
  have ht : 0 ≤ u / L (graphMap G p) + 1 := add_nonneg
    (div_nonneg_of_nonpos h0 hn.le) zero_le_one
  have hh := hL' _ ⟨_,polar_scale ht hp,rfl⟩
  rw [map_smul,map_smul,smul_eq_mul,add_mul,div_mul_cancel₀ _ hn.ne,one_mul] at hh
  linarith only [hn,hh]

theorem graph_bound (hr : 0 < r) (hx : x ∈ polar K R) (hg : g x = 0)
    (hy : y ∈ polar K R) (hy' : y ∈ closedBall x r) (hc : c ≤ D)
    (hm : ∀ p ∈ polar K R, p ∈ closedBall x r → ∃ i, c ≤ G i p)
    (he : ∀ i, G i y ≤ c)
    (hu : ∀ p ∈ closedBall x r, ∀ i, G i p ≤ g p + D) :
    ∃ q ∈ DualFace K R, q y = 0 ∧ ∀ z : E, ‖z‖ ≤ r → q z ≤ g z + (D-c) := by
  obtain ⟨L,hL,hL'⟩ := graph_separate hm
  let e : E × (ι → ℝ) := (0,fun _ => 1)
  have he' : 0 < L e := by
    let d := D-c+1
    have hw : graphMap G x - d • e ∈ ball x r ×ˢ below ι c := by
      constructor
      · change x - d • (0 : E) ∈ ball x r
        rw [smul_zero,sub_zero]
        exact mem_ball_self hr
      intro i
      change G i x - d * 1 < c
      have h0 := hu x (mem_closedBall_self hr.le) i
      unfold d
      linarith only [hg,h0]
    have ha := hL _ hw
    rw [map_sub,map_smul,smul_eq_mul] at ha
    have hp : 0 < d := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hc) one_pos
    exact pos_of_mul_pos_right ((hL' x hx).trans_lt (sub_neg.mp ha)) hp.le
  let q := (L e)⁻¹ • (L.toLinearMap.comp (graphMap G))
  have hq (p : E) : q p = (L e)⁻¹ * L (graphMap G p) := rfl
  refine ⟨q,dual_polar.mp (fun p hp => mul_nonneg (inv_pos.mpr he').le (hL' p hp)),?_,?_⟩
  · have hz : L (graphMap G y) ≤ 0 := closed_box hr hL y hy' (fun i => G i y) he
    rw [hq,le_antisymm hz (hL' y hy),mul_zero]
  intro z hz
  let d := g z + (D-c)
  have hb : x+z ∈ closedBall x r := by simpa [mem_closedBall,dist_eq_norm] using hz
  have hv (i : ι) : G i (x+z) - d ≤ c := by
    have ha := hu _ hb i
    rw [g.map_add,hg,zero_add] at ha
    unfold d
    linarith only [ha]
  have hw := closed_box hr hL _ hb (fun i => G i (x+z) - d) hv
  have ht : L (graphMap G (x+z) - d • e) ≤ 0 := by
    have heq : graphMap G (x+z) - d • e = (x+z,fun i => G i (x+z) - d) := by
      apply Prod.ext
      · change x + z - d • (0 : E) = x+z
        simp
      funext i
      change G i (x+z) - d * 1 = _
      rw [mul_one]
    rwa [heq]
  rw [map_sub,map_add,map_add,map_smul,smul_eq_mul] at ht
  rw [hq,inv_mul_le_iff₀ he']
  change L (graphMap G z) ≤ L e * d
  linarith only [ht,hL' x hx]

end TangentChains.Depth
