import ExposureLength.PlaneWitness

/-! The complete domination test is pointwise equivalent to
membership of all non-linear tangent directions in the actual
radial cone. Both implications preserve the base point. -/

noncomputable section
namespace TangentChains.Length

open Reduction
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {p : E} {m : ℕ}

def RadialAt (K : Set E) (p : E) : Prop :=
  ∀ x ∈ tangent K p, x ∉ axis (tangent K p) → x ∈ radial K p

def RadialEverywhere (K : Set E) : Prop := ∀ p ∈ K, p ≠ 0 → RadialAt K p

theorem DefectAt.not_radial (hc : ConeHyp K) (hp : p ∈ K) (hd : DefectAt K p m) :
    ¬RadialAt K p := by
  obtain ⟨F,R,hm,hr,_,he,hf,x,hx,ho,hn,_⟩ := hd.simultaneous hc hp
  intro hu
  obtain ⟨k,hk,t,rfl⟩ := hu x hx ho
  have hz : R k = 0 := by
    obtain ⟨i,hi⟩ := (hm k hk).2
    refine le_antisymm ?_ (hr _ hk)
    simpa only [map_add,map_smul,hf,smul_zero,add_zero,hi] using hn i
  refine ho (((tangent_region hc p).axis_iff isClosed_closure hx).mpr ?_)
  intro g hg
  rw [map_add,map_smul,zero_axis hg (tangent_axis hc p),smul_zero,add_zero]
  exact (he.le hg _ hk).2 hz

theorem plane_failure (hc : ConeHyp K) (hp : p ∈ K) (hn : ¬RadialAt K p) :
    ∃ m, Simultaneous K p m := by
  unfold RadialAt at hn
  push Not at hn
  obtain ⟨x,hx,ho,hmiss⟩ := hn
  obtain ⟨h,hh,hdet⟩ := strict_axis_form (tangent_region hc p) isClosed_closure
  have hpos : 0 < h x :=
    lt_of_le_of_ne (hh _ hx) (fun hz => ho ((hdet _ hx).mp hz.symm))
  obtain ⟨U,h0,hu,hplane⟩ := finite_plane p x
  let F (i : U) := i.val
  letI : Nonempty U := ⟨⟨0,h0⟩⟩
  have hcover : PositiveCover K F h := by
    intro k hk hv
    by_contra! hf
    exact hmiss (in_plane hc hk (zero_axis hh (tangent_axis hc p)) hpos hv
      (hplane _ fun f hm => hf ⟨f,hm⟩))
  refine ⟨Fintype.card U,simultaneous_of_forms (F := F) hc hp hx hh hpos hdet
    (fun i : U => (hu _ i.property).1) (fun i => (hu _ i.property).2.le) ?_ hcover le_rfl⟩
  exact fun _ _ => ⟨⟨0,h0⟩,le_rfl⟩

theorem radial_at_iff (hc : ConeHyp K) (hp : p ∈ K) :
    RadialAt K p ↔ ¬DefectAt K p (Module.finrank ℝ E - 2) := by
  refine ⟨fun h hd => hd.not_radial hc hp h,?_⟩
  intro hd
  by_contra hn
  obtain ⟨_,hs⟩ := plane_failure hc hp hn
  exact hd ((hs.anchored hc).cutoff hc)

theorem radial_iff_cutoff (hc : ConeHyp K) :
    RadialEverywhere K ↔ DominationFor K (Fin (Module.finrank ℝ E - 2)) := by
  rw [length_criterion hc]
  refine ⟨?_,?_⟩
  · rintro h ⟨p,hp,hne,hd⟩
    exact hd.not_radial hc hp (h _ hp hne)
  exact fun h p hp hne => (radial_at_iff hc hp).mpr (fun hd => h ⟨p,hp,hne,hd⟩)

theorem radial_iff_all (hc : ConeHyp K) :
    RadialEverywhere K ↔ ∀ m : ℕ, DominationFor K (Fin m) :=
  ⟨fun h _ => domination_cutoff hc ((radial_iff_cutoff hc).mp h),
   fun h => (radial_iff_cutoff hc).mpr (h _)⟩

theorem radial_iff_all_margins (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) :
    RadialEverywhere K ↔ ∀ m : ℕ, AllMargins K (Fin m) := by
  simp only [radial_iff_all hc,domination_iff_all hc hk]

end TangentChains.Length
