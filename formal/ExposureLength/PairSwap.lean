import ExposureLength.PairFinite

/-! Exchanging the coordinate factors preserves both tests. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


def flip (g : E × V →ₗ[ℝ] ℝ) :=
  g.comp (LinearEquiv.prodComm ℝ V E).toLinearMap

theorem flip_domination (hd : DominationFor (K ×ˢ L) ι) :
    DominationFor (L ×ˢ K) ι := by
  intro G T hm hr h hh
  obtain ⟨c,hc,hh'⟩ := hd (fun i => flip (G i)) (fun z => T (z.2,z.1))
    (fun _ hz => hm _ ⟨hz.2,hz.1⟩) (fun _ hz => hr _ ⟨hz.2,hz.1⟩)
    (flip h) (fun _ hz => hh _ ⟨hz.2,hz.1⟩)
  exact ⟨c,hc,fun z hz => hh' (z.2,z.1) ⟨hz.2,hz.1⟩⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem flip_norm (q g : E × V →ₗ[ℝ] ℝ) :
    ‖LinearMap.toContinuousLinearMap (flip q-flip g)‖ ≤
      ‖LinearMap.toContinuousLinearMap (q-g)‖ := by
  let A := LinearMap.toContinuousLinearMap (q-g)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have he : ‖(z.2,z.1)‖ = ‖z‖ := by rw [Prod.norm_def,Prod.norm_def,max_comm]
  exact (A.le_opNorm (z.2,z.1)).trans_eq (congrArg (‖A‖ * ·) he)

theorem flip_stable [Fintype ι] (hk : ConeHyp K) (hl : ConeHyp L)
    (hs : StableFor (K ×ˢ L) ι) : StableFor (L ×ˢ K) ι := by
  intro G T hm hr
  by_contra hn
  obtain ⟨a,ha,hg,hu⟩ := supporting_limit (cone hl hk) hm hr hn
  let f := average G a
  let S (z : E × V) := T (z.2,z.1)
  have hface : flip f ∈ DualFace (K ×ˢ L) S := fun _ hz => hg _ ⟨hz.2,hz.1⟩
  have hc : ContactLimit (K ×ˢ L) S (flip f) := by
    intro ε hε
    obtain ⟨w,hw,hsmall,p,hp,hpos,h0,he⟩ := hu ε hε
    exact ⟨flip w,fun _ hz => hw _ ⟨hz.2,hz.1⟩,(flip_norm w f).trans_lt hsmall,
      (p.2,p.1),⟨hp.2,hp.1⟩,hpos,h0,he⟩
  have hf := hc.lower hface (T := S)
    (fun _ hz => ⟨average_le ha hm ⟨hz.2,hz.1⟩,le_rfl⟩) (Set.Subset.refl _)
  exact hf (hs (fun i => flip (G i)) S (fun _ hz => hm _ ⟨hz.2,hz.1⟩)
    (fun _ hz => hr _ ⟨hz.2,hz.1⟩))

end TangentChains.Pair
