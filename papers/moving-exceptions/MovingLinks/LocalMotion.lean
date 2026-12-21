import MovingLinks.MotionDecay
import MovingExceptions.MotionPatch

/-! Choose the constants of the motion estimate at one regular
source and parameter pair. The source and parameter patches can be
shrunk afterwards without changing any constants. -/
noncomputable section
namespace MovingLinks
open MeasureTheory Metric Module Set Function MovingExceptions.Motion MovingExceptions.Strips
open SimilarityDimension ResonantClocks.CodedEscape ResonantClocks.Sublevel

variable {I : Type*} [Fintype I] {A Y : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, FiniteDimensional ℝ (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    (D : ∀ i, SIFS (A i) (Y i))
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
    {k m : ℕ} {P : E × (∀ i, Y i) → X →L[ℝ] Target k}

theorem local_motion (hf : ∀ i, (D i).Full) {a : E} {x : ∀ i, Y i}
    (ha : AnalyticAt ℝ P (a,x)) (hr : Surjective (P (a,x))) (hs : Spans P a x m) :
    ∃ r : ℝ, 0 < r ∧ ∃ C B L τ : ℝ,
      Patch P (law D) m (closedBall a r) (closedBall x r) C B L τ := by
  letI := FiniteDimensional.proper_real E
  letI := FiniteDimensional.proper_real (∀ i, Y i)
  obtain ⟨r,hR,ha',hr'⟩ := rectangle ha hr
  have hm : a ∈ closedBall a r := mem_closedBall_self hR.le
  obtain ⟨U,V,hU,hV,hu,hv,C,τ,hC,hτ,h⟩ := motion_decay D hf (P:=P) (a:=a)
    (convex_closedBall x r).isPreconnected (isCompact_singleton (x:=x))
    (singleton_subset_iff.mpr (mem_closedBall_self hR.le))
    (fun y hy => ha' _ ⟨hm,hy⟩) (fun y hy => hr' _ ⟨hm,hy⟩)
    m (fun J hJ => hs J hJ r hR)
  obtain ⟨s,hs,ht⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hU.prod hV).mem_nhds (show (a,x) ∈ U ×ˢ V from ⟨hu,hv (mem_singleton x)⟩))
  let t := min r s
  have hp : 0 < t := lt_min hR hs
  have hz : closedBall a t ×ˢ closedBall x t ⊆ U ×ˢ V := by
    rw [closedBall_prod_same]
    exact (closedBall_subset_closedBall (min_le_right ..)).trans ht
  have hx : closedBall x t ⊆ V :=
    fun y h => (hz (show (a,y) ∈ closedBall a t ×ˢ closedBall x t from ⟨mem_closedBall_self hp.le,h⟩)).2
  have hy : closedBall a t ⊆ U :=
    fun b h => (hz (show (b,x) ∈ closedBall a t ×ˢ closedBall x t from ⟨h,mem_closedBall_self hp.le⟩)).1
  have hi : closedBall a t ×ˢ closedBall x t ⊆ closedBall a r ×ˢ closedBall x r :=
    Set.prod_mono (closedBall_subset_closedBall (min_le_left ..))
      (closedBall_subset_closedBall (min_le_left ..))
  obtain ⟨B,L,H⟩ := prepare (P:=P) (isCompact_closedBall a t) (isCompact_closedBall x t)
    (convex_closedBall _ _) (convex_closedBall _ _) (fun z h => ha' _ (hi h))
    (fun z h => hr' _ (hi h)) hC hτ hx (fun b hb => h b (hy hb))
  exact ⟨t,hp,C,B,L,τ,H⟩

#print axioms local_motion
end MovingLinks
