import CutOverlaps.HistoryPlaneLower

/-! The anchors can be replaced simultaneously by equal-length
cylinders at any prescribed relative accuracy. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open Step Continuations

variable [Nonempty A] (d : Distortion.Data f K) {q : Planar f K} {B C : ℝ}

include d in
theorem cylinders (ho : o ∈ K) (hx : x ∈ K) (hy : y ∈ K)
    (ao : Address f K o) (ax : Address f K x) (ay : Address f K y)
    (pc : 0 < C) (upper : ∀ {m} (W : Word A m), ∀ s ∈ K, ∀ t ∈ K,
      dist (q.signal W s) (q.signal W t) ≤ C * dist s t)
    (pb : 0 < B) (area : Transverse q x y o B) : q.Separated := by
  have pm := zero_lt_one.trans_le d.large
  have c := mul_pos pc pm
  have nn : 0 ≤ diam K := diam_nonneg
  refine ⟨B,C * d.maximum * diam K + 1,pb,by positivity,?_⟩
  intro ξ hξ
  have tiny := tendsto_pow_atTop_nhds_zero_of_lt_one d.small.1.le d.small.2
  have lim : Tendsto (fun l => C * d.maximum * Curve.radius d l) atTop (𝓝 0) := by
    simpa only [Curve.radius,zero_mul,mul_zero] using
      ((tiny.mul_const (diam K)).const_mul (C*d.maximum))
  obtain ⟨l,small⟩ := (lim.eventually (gt_mem_nhds hξ)).exists
  obtain ⟨a,ha⟩ := ao.tight d l
  obtain ⟨b,hb⟩ := ax.tight d l
  obtain ⟨u,hu⟩ := ay.tight d l
  refine ⟨l,a,b,u,?_⟩
  intro m n W P
  have sp : 0 < size f K P := (scale_bounds d ⟨o,ho⟩ (extend P) n).1
  let v := q.signal W ∘ product f P
  have height (z : ℂ) (hz : z ∈ K) :
      ‖v z - v o‖ ≤ (C * d.maximum * diam K + 1) * size f K P := by
    rw [← dist_eq_norm]
    exact (prefix_lipschitz d pc.le upper W P hz ho).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (dist_le_diam_of_mem d.compact.isBounded hz ho) c.le).trans
        (le_add_of_nonneg_right zero_le_one)) sp.le)
  have near (z : ℂ) (hz : z ∈ K) (w : Word A l)
      (bound : ∀ t ∈ K, dist (product f w t) z ≤ Curve.radius d l) :
      ∀ t ∈ K, dist (v (product f w t)) (v z) ≤ ξ * size f K P := by
    intro t ht
    exact (prefix_lipschitz d pc.le upper W P (Curve.forward d w ht) hz).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (bound t ht) c.le).trans small.le) sp.le)
  exact ⟨v o,v x,v y,area W P,height x hx,height y hy,
    near o ho a ha,near x hx b hb,near y hy u hu⟩

include d in
theorem planar_reading (family : RealMultipliers.OpenFamily Δ f)
    (sub : K ⊆ Δ) (live : K.Nonempty) (nr : ¬ RealMultipliers.AllReal Δ f)
    (na : ¬ HolomorphicOverlaps.AffineIn Δ f) :
    ∃ l, ∃ L : Bool → Word A l, ∃ q : Planar f K, Reading L q ∧ q.Separated ∧
      ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ {m} (W : Word A m), ∀ x ∈ K, ∀ y ∈ K,
        lo * dist x y ≤ dist (q.signal W x) (q.signal W y) ∧
        dist (q.signal W x) (q.signal W y) ≤ hi * dist x y := by
  obtain ⟨o,μ,dir⟩ := orbit family d sub live nr
  obtain ⟨ε,pos,window⟩ := area_stable dir.nonreal
  obtain ⟨c⟩ := reference family d sub live (Classical.arbitrary A)
  have pm := zero_lt_one.trans_le d.large
  let θ := min (ε/4/d.maximum) (1/2)
  have pt : 0 < θ := by unfold θ; positivity
  have small : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have thin : θ * d.maximum ≤ ε/4 := (le_div_iff₀ pm).mp (min_le_left _ _)
  obtain ⟨l,L,q,read,k,T,a,nz,relative⟩ := c.choose na pt
  obtain ⟨lo,hi,pl,ph,bounds⟩ := relative.metric d pt small nz live
  obtain ⟨x,hx,y,hy,ax,ay,B,pb,area⟩ := area_lower d dir pos window pt.le thin nz relative
  exact ⟨l,L,q,read,cylinders d dir.center hx hy dir.reachable ax ay ph
    (fun W x hx y hy => (bounds W x hx y hy).2) pb area,lo,hi,pl,ph,bounds⟩

end CutOverlaps.History.Plane
