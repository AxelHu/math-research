import CutOverlaps.HistoryComplexNonreal
import CutOverlaps.PairOpenFamily

/-! The original open domain may be unbounded. The compactness is
required only of the image closures, and all tests are intrinsic to
the original family. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Components

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem open_regular (family : RealMultipliers.OpenFamily Δ φ) (i : A) :
    Regular Δ (φ i) :=
  ⟨(family.letter i).hol,(family.letter i).maps,family.regular i⟩

theorem open_trapped (family : RealMultipliers.OpenFamily Δ φ) (i : A) :
    Trapped Δ (φ i) :=
  ⟨closure (φ i '' Δ),family.compact i,(family.letter i).inner,
    fun _ hx => subset_closure (mem_image_of_mem _ hx)⟩

theorem open_nonreal (family : RealMultipliers.OpenFamily Δ φ)
    (nr : ¬ RealMultipliers.AllReal Δ φ) (nonlinear : ¬ AffineIn Δ φ) :
    ∃ w o, NonrealSystem Δ φ w o := by
  obtain ⟨w,o,ho,fix,ne⟩ := family.nonreal nr
  refine ⟨w,o,ho,fix,ne,?_,nonlinear⟩
  rintro ⟨x,hx,all⟩
  obtain ⟨j,hj⟩ := family.moves x hx
  exact hj (all j)

theorem open_sections [Fintype A] [Nonempty A] [CompactSpace K]
    (family : RealMultipliers.OpenFamily Δ φ) (nr : ¬ RealMultipliers.AllReal Δ φ)
    (nonlinear : ¬ AffineIn Δ φ)
    (sys : RegularSystem φ K V) (connected : IsPreconnected K) (inside : K ⊆ Δ)
    (compact : IsCompact E) (live : E.Nonempty) (seen : E ⊆ K)
    (inv : ∀ i, MapsTo (φ i) E E) (crowd : Products.Crowding φ E) :
    ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧ SectionLaw sys.extension B c₀ ℓ := by
  obtain ⟨w,o,h⟩ := open_nonreal family nr nonlinear
  exact nonreal_sections sys connected inside family.op family.conn.isPreconnected
    (open_regular family) (fun i => (family.letter i).inj) (open_trapped family)
    h compact live seen inv crowd

theorem open_closing [MeasurableSpace A] [Fintype A] [Nonempty A] {D : Type*}
    (family : RealMultipliers.OpenFamily Δ φ) (nr : ¬ RealMultipliers.AllReal Δ φ)
    (nonlinear : ¬ AffineIn Δ φ) (r : Realized φ E D)
    (connected : IsPreconnected r.core) (inside : r.core ⊆ Δ)
    (compact : IsCompact E) (live : E.Nonempty) (inv : ∀ i, MapsTo (φ i) E E) :
    r.Closing :=
  open_sections family nr nonlinear r.system connected inside compact live r.contains inv

end CutOverlaps.History
