import CutOverlaps.HistoryComplexAffine
import CutOverlaps.GrowthDisk

/-! A nonreal multiplier and the absence of an affine coordinate are
checked on the original ambient domain. Both properties descend to
the return domain chosen inside the inverse room. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Components

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem restrict_nonreal (op : IsOpen Δ) (conn : IsPreconnected Δ)
    (letters : ∀ i, Regular Δ (φ i)) (inj : ∀ i, InjOn (φ i) Δ)
    (compact_images : ∀ i, Trapped Δ (φ i)) (original : NonrealSystem Δ φ w o)
    (compact : IsCompact E) (live : E.Nonempty) (seen : E ⊆ Ω)
    (inv : ∀ i, MapsTo (φ i) E E)
    (openΩ : IsOpen Ω) (sub : Ω ⊆ Δ) (maps : ∀ i, MapsTo (φ i) Ω Ω) :
    NonrealSystem Ω φ w o := by
  have trap := trapped_word letters compact_images original.nonempty
  have reg := Regular.words letters w
  have fixed := trap.fixed op conn reg original.center original.fixed compact.isClosed
    live (seen.trans sub) (word_maps inv w)
  refine ⟨seen fixed,original.fixed,original.nonreal,?_,?_⟩
  · rintro ⟨x,hx,eq⟩
    exact original.separate ⟨x,sub hx,eq⟩
  intro affine
  have capture := trap.entry op conn reg original.center original.fixed openΩ
    (seen fixed) (word_maps maps w)
  exact original.nonlinear (affine_extension conn letters inj openΩ sub
    (live.mono seen) maps capture affine)

theorem nonreal_sections [Fintype A] [Nonempty A] [CompactSpace K]
    (sys : RegularSystem φ K V) (connected : IsPreconnected K) (inside : K ⊆ Δ)
    (op : IsOpen Δ) (conn : IsPreconnected Δ)
    (letters : ∀ i, Regular Δ (φ i)) (inj : ∀ i, InjOn (φ i) Δ)
    (compact_images : ∀ i, Trapped Δ (φ i)) (original : NonrealSystem Δ φ w o)
    (compact : IsCompact E) (live : E.Nonempty) (seen : E ⊆ K)
    (inv : ∀ i, MapsTo (φ i) E E) (crowd : Products.Crowding φ E) :
    ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧ SectionLaw sys.extension B c₀ ℓ := by
  obtain ⟨c,r,_,hr,disk,_⟩ := Growth.disk sys (live.mono seen)
  have inter : (interior K).Nonempty :=
    ⟨c,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds c hr) disk)⟩
  exact local_nonreal_sections (w := w) (o := o) sys inter connected op inside
    (fun _ eye sub openΩ _ maps => restrict_nonreal op conn letters inj compact_images
      original compact live (seen.trans eye) inv openΩ sub maps)
    compact live seen inv crowd

end CutOverlaps.History
