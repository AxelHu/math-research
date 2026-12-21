import CutOverlaps.CompactDerivative
import CutOverlaps.LimitPoint
import CutOverlaps.InverseRoom
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Construct the two actions, inverse neighbourhood and
one-letter inverse bound directly on compact subsets of a
complete normed field. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}

structure RegularSystem (g : A → 𝕜 → 𝕜) (I J : Set 𝕜) : Prop where
  compact : IsCompact J
  inside : I ⊆ interior J
  forward : ∀ a, MapsTo (g a) J I
  strict : ∀ a, ∀ x ∈ J, ∀ y ∈ J, x ≠ y → dist (g a x) (g a y) < dist x y
  injective : ∀ a, InjOn (g a) J
  regular : ∀ a, Nonsingular (g a) J

namespace RegularSystem

variable (r : RegularSystem g I J)

theorem analytic (compact : IsCompact J) (inside : I ⊆ interior J)
    (forward : ∀ a, MapsTo (g a) J I)
    (strict : ∀ a, ∀ x ∈ J, ∀ y ∈ J, x ≠ y → dist (g a x) (g a y) < dist x y)
    (injective : ∀ a, InjOn (g a) J) (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) J)
    (nonzero : ∀ a, ∀ x ∈ J, deriv (g a) x ≠ 0) : RegularSystem g I J :=
  ⟨compact,inside,forward,strict,injective,
    fun a x hx => ⟨_,nonzero a x hx,(smooth a x hx).hasStrictDerivAt⟩⟩

include r in
theorem sub : I ⊆ J := r.inside.trans interior_subset

include r in
theorem continuous (a : A) : ContinuousOn (g a) J := by
  intro x hx
  obtain ⟨_,_,d⟩ := r.regular a x hx
  exact d.hasDerivAt.continuousAt.continuousWithinAt

include r in
theorem weak (a : A) {x y : 𝕜} (hx : x ∈ J) (hy : y ∈ J) :
    dist (g a x) (g a y) ≤ dist x y := by
  by_cases h : x = y
  · simp [h]
  exact (r.strict a x hx y hy h).le

def inner (a : A) : Action I where
  map := ⟨fun x => ⟨g a x,r.forward a (r.sub x.property)⟩,
    ((r.continuous a).mono r.sub).restrict.subtype_mk _⟩
  contracts x y := r.weak a (r.sub x.property) (r.sub y.property)

def outer (a : A) : Action J where
  map := ⟨fun x => ⟨g a x,r.sub (r.forward a x.property)⟩,
    (r.continuous a).restrict.subtype_mk _⟩
  contracts x y := r.weak a x.property y.property

theorem shrinking : Shrinking r.inner := by
  intro a x y ne
  exact r.strict a x (r.sub x.property) y (r.sub y.property)
    (fun eq => ne (Subtype.ext eq))

variable [CompleteSpace 𝕜]

theorem inside_image (a : A) (x : I) :
    (r.outer a).map ⟨x,r.sub x.property⟩ ∈ interior (range (r.outer a).map) := by
  obtain ⟨d,nz,der⟩ := r.regular a x (r.sub x.property)
  have image : g a '' J ∈ 𝓝 (g a x) := by
    rw [←der.map_nhds_eq nz]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp (r.inside x.property))
  let z := (r.outer a).map ⟨x,r.sub x.property⟩
  have read : ∀ᶠ y : J in 𝓝 z, (y:𝕜) ∈ g a '' J :=
    (continuous_subtype_val.tendsto z) image
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [read] with y hy
  obtain ⟨u,hu,eq⟩ := hy
  exact ⟨⟨u,hu⟩,Subtype.ext eq⟩

def extension : Extension r.inner J where
  incl := fun x => ⟨x,r.sub x.property⟩
  isometry := fun _ _ => rfl
  outer := r.outer
  agrees := fun _ _ => rfl
  open_at := r.inside_image
  inverse := by
    intro a
    obtain ⟨C,c⟩ := (r.regular a).inverse r.compact (r.injective a)
    exact ⟨C,fun u v => c u u.property v v.property⟩

end RegularSystem
end CutOverlaps.Components
