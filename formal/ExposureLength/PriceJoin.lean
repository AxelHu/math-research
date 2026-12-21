import ExposureLength.PriceAnchor

/-! An exact deletion keeps the whole zero cone, its dual face
and every witness for unbounded ratios. A retained support
also keeps all its contacts and the same limiting normals. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable {R V : E → ℝ} {g : E →ₗ[ℝ] ℝ}

structure Exact (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ)
    (S : Finset ι) (V : E → ℝ) : Prop where
  nonempty : S.Nonempty
  maximum : MaximumOn K (fun i : S => F i) V
  bounds : ∀ x ∈ K, 0 ≤ V x ∧ V x ≤ R x
  zero_iff : ∀ x ∈ K, V x = 0 ↔ R x = 0

theorem Exact.zero_eq (a : Exact K F R S V) : zeros K V = zeros K R :=
  Set.ext fun x => and_congr_right fun hx => a.zero_iff x hx

theorem Exact.face_eq (a : Exact K F R S V) : DualFace K V = DualFace K R := by
  ext h
  exact ⟨fun hh x hx => ⟨(hh x hx).1,fun hr =>
      (hh x hx).2 ((a.zero_iff x hx).mpr hr)⟩,
    fun hh x hx => ⟨(hh x hx).1,fun hr => (hh x hx).2 ((a.zero_iff x hx).mp hr)⟩⟩

theorem Exact.preserve (a : Exact K F R S V) (hu : UnboundedRatio K R h) :
    UnboundedRatio K V h := hu.mono fun _ hx => (a.bounds _ hx).2

theorem Exact.contact (a : Exact K F R S V) (hb : ∀ y ∈ K, g y ≤ V y)
    (hx : x ∈ K) (he : g x = R x) : V x = R x :=
  le_antisymm (a.bounds _ hx).2 (he.symm.trans_le (hb _ hx))

theorem Exact.limit [FiniteDimensional ℝ E] (a : Exact K F R S V)
    (hb : ∀ y ∈ K, g y ≤ V y) (hu : ContactLimit K R g) : ContactLimit K V g := by
  intro ε hε
  obtain ⟨q,hq,hn,y,hy,hp,hz,he⟩ := hu ε hε
  have h0 := a.contact hb hy he
  exact ⟨q,a.face_eq.symm ▸ hq,hn,y,hy,hp.trans_eq h0.symm,hz,he.trans h0.symm⟩

theorem join [Fintype ι] (hm : MaximumOn K F R) (hn : S.Nonempty)
    (hs : S ⊆ live K F R) (ha : coversOutside K F R S)
    (hb : represents K R (fun i : T => F i)) :
    ∃ V : E → ℝ, Exact K F R (S ∪ T) V := by
  obtain ⟨i,hi⟩ := hn
  have hi' : i ∈ S ∪ T := Finset.mem_union_left _ hi
  letI : Nonempty ↥(S ∪ T) := ⟨⟨i,hi'⟩⟩
  obtain ⟨V,hV⟩ := maximum_exists K (fun j : ↥(S ∪ T) => F j)
  have hle := Maximum_sublist (s := S ∪ T) hm hV
  have hf (x) (hx : x ∈ K) (hv : V x ≤ 0) : x ∈ Submodule.span ℝ (zeros K R) :=
    ha _ hx fun j hj => ((hV _ hx).1 ⟨j,Finset.mem_union_left _ hj⟩).trans hv
  have h0 (x) (hx : x ∈ K) : 0 ≤ V x := by
    by_contra! hneg
    have hz := live_vanish (hs hi) x (hf _ hx hneg.le)
    exact hneg.not_ge (hz.symm.trans_le ((hV _ hx).1 ⟨i,hi'⟩))
  refine ⟨V,⟨i,hi'⟩,hV,fun _ hx => ⟨h0 _ hx,hle _ hx⟩,?_⟩
  intro x hx
  refine ⟨fun he => (hb x ⟨hx,hf _ hx he.le⟩).mpr ?_,
    fun he => le_antisymm ((hle x hx).trans_eq he) (h0 _ hx)⟩
  exact fun j => ((hV _ hx).1 ⟨j,Finset.mem_union_right _ j.property⟩).trans_eq he

end TangentChains.Deletion
