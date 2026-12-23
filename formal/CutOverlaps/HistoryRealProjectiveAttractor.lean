import CutOverlaps.HistoryRealProjectiveResult

/-! Existence and uniqueness of the compact interval attractor,
and detection of exact coincidences on that attractor only. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

theorem point_injective : Function.Injective point :=
  fun _ _ eq => Subtype.ext (Complex.ofReal_injective eq)

def InvariantSet (G : Generators A) (K : Set unitInterval) :=
  IsCompact K ∧ K.Nonempty ∧
    ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z

theorem point_preimage (z : ℂ) (hz : z ∈ base) : ∃ x : unitInterval, point x = z := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨⟨x,hx⟩,rfl⟩

namespace Bridge
variable (b : Bridge G) [Fintype A] [Nonempty A]
include b

theorem invariant_set : ∃! K : Set unitInterval, InvariantSet G K := by
  let o := point 0
  have inside : o ∈ b.Ω := b.sub (point_in _)
  let c := Sets.core b.F inside
  have sub : attractor b.f o ⊆ base :=
    minimal b.F inside solid.isClosed b.sub live (b.trace.forward G.mapsTo)
  let K := point ⁻¹' attractor b.f o
  have eq : copy K = attractor b.f o := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro z hz
    obtain ⟨x,rfl⟩ := point_preimage z (sub hz)
    exact ⟨_,hz,rfl⟩
  refine ⟨K,⟨?_,?_,?_⟩,?_⟩
  · exact (c.compact.isClosed.preimage
      (Complex.continuous_ofReal.comp continuous_subtype_val)).isCompact
  · obtain ⟨z,hz⟩ := c.live
    obtain ⟨x,rfl⟩ := point_preimage z (sub hz)
    exact ⟨_,hz⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨i,y,hy,hit⟩ := c.back _ hz
      obtain ⟨x,rfl⟩ := point_preimage y (sub hy)
      exact ⟨i,x,hy,point_injective ((b.letter _ _).symm.trans hit)⟩
    rintro ⟨i,x,hx,rfl⟩
    change point (G.restrict i x) ∈ attractor b.f o
    rw [←b.letter]
    exact c.forward i hx
  rintro L ⟨compact,ne,inv⟩
  have same := ((b.core compact ne inv).unique inside).trans eq.symm
  exact point_injective.image_injective same

theorem detects (inv : InvariantSet G K) {m : ℕ} {g h : LipEnd unitInterval}
    (hg : g ∈ G.family.system.maps n) (hh : h ∈ G.family.system.maps m)
    (agree : ∀ x ∈ K, g • x = h • x) : g = h := by
  let c := b.core inv.1 inv.2.1 inv.2.2
  obtain ⟨a,ha,matchG⟩ := b.up hg
  obtain ⟨d,hd,matchH⟩ := b.up hh
  have same : a = d := by
    apply (c.detects ha hd).mp
    rintro _ ⟨x,hx,rfl⟩
    rw [matchG,matchH,agree x hx]
  subst d
  exact b.unique_right matchG matchH

end Bridge

end CutOverlaps.History.Sets.IntervalCase
