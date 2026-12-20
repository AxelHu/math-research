import ConditionalPowers.OriginalReturnParameters
import ConditionalPowers.OriginalReturnRankOpen

/-! Lower semicontinuity of the genuine maximal derivative rank
over the compact family of invariant product planes. Only one point
realizing the rank on the initial plane is needed locally. -/

noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources.Axes
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Sources F}
  (A : S.Axes)

def transport (x : F) (p : A.FamilyParameters) : F :=
  S.e (fun i => (A.e i).symm ((p i).val (A.e i (S.e.symm x i))))

theorem continuous_transport (x : F) : Continuous (A.transport x) := by
  apply S.e.continuous.comp
  apply continuous_pi
  intro i
  exact (A.e i).symm.continuous.comp
    ((continuous_subtype_val.comp (continuous_apply i)).clm_apply continuous_const)

theorem transport_mem (x : F) (p : A.FamilyParameters) :
    A.transport x p ∈ (A.asTest p).plane := by
  refine ⟨fun i => (A.e i).symm ((p i).val (A.e i (S.e.symm x i))),?_,rfl⟩
  intro i _
  exact ⟨A.e i (S.e.symm x i),((A.e i).apply_symm_apply _).symm⟩

theorem transport_fixed {x : F} {p : A.FamilyParameters} (hx : x ∈ (A.asTest p).plane) :
    A.transport x p = x := by
  obtain ⟨z,hz,rfl⟩ := hx
  change S.e (fun i => (A.e i).symm ((p i).val (A.e i (S.e.symm (S.e z) i)))) = S.e z
  apply congrArg S.e
  funext i
  rw [S.e.symm_apply_apply,← A.projector i (p i)]
  have hi : A.e i (z i) ∈ (A.space i (p i)).map (A.e i).toLinearEquiv.toLinearMap :=
    ⟨_,hz i (mem_univ i),rfl⟩
  rw [Submodule.starProjection_eq_self_iff.mpr hi,(A.e i).symm_apply_apply]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem rank_lsc {O : Set F} (ne : O.Nonempty) (G : F → Y) :
    LowerSemicontinuous (fun p : A.FamilyParameters => ((A.asTest p).rank O G : ℝ)) := by
  let W := fun p : A.FamilyParameters => (A.asTest p).plane
  let r := fun p x => Module.finrank ℝ ((W p).map (fderiv ℝ G x).toLinearMap)
  have bounded (p) : BddAbove (r p '' O) := by
    refine ⟨Module.finrank ℝ Y,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact Submodule.finrank_le _
  intro p a ha
  obtain ⟨x,hx,att⟩ := Nat.sSup_mem (ne.image (r p)) (bounded p)
  have variation : ∀ v ∈ W p, ∃ f : A.FamilyParameters → F,
      Continuous f ∧ f p = v ∧ ∀ q, f q ∈ W q :=
    fun v hv => ⟨A.transport v,A.continuous_transport v,A.transport_fixed hv,A.transport_mem v⟩
  filter_upwards [rank_stable W (fderiv ℝ G x) p variation] with q hq
  have large : r p x ≤ r q x := hq
  have h : (A.asTest p).rank O G ≤ (A.asTest q).rank O G :=
    att.symm.trans_le (large.trans (le_csSup (bounded q) (mem_image_of_mem _ hx)))
  exact ha.trans_le (Nat.cast_le.mpr h)

end ConditionalPowers.OriginalReturnProducts.Sources.Axes
