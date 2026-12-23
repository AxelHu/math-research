import CutOverlaps.HistoryRealProjectiveFamily

/-! The same compact attractor is seen on the real segment and in
the domain. In particular an identity on the real points suffices
for an identity of holomorphic maps throughout this domain. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

def point (x : unitInterval) : ℂ := (x.val:ℂ)
def copy (K : Set unitInterval) : Set ℂ := point '' K

theorem point_in (x : unitInterval) : point x ∈ base := real_mem x.property

theorem dimension : dimH (copy K) = dimH ((Subtype.val : unitInterval → ℝ) '' K) := by
  rw [←Complex.isometry_ofReal.dimH_image ((Subtype.val : unitInterval → ℝ) '' K),image_image]
  rfl

namespace Bridge
variable (b : Bridge G)

theorem letter (j : A) (z : unitInterval) : b.f j (point z) = point (G.restrict j z) :=
  b.trace.eq j _ z.property

theorem core (ck : IsCompact K) (ne : K.Nonempty)
    (eq : ∀ z : unitInterval, z ∈ K ↔ ∃ j, ∃ x ∈ K, G.restrict j x = z) :
    Core b.F (copy K) where
  compact := ck.image (Complex.continuous_ofReal.comp continuous_subtype_val)
  live := ne.image _
  sub := by
    rintro _ ⟨x,_,rfl⟩
    exact b.sub (point_in _)
  forward := by
    rintro j _ ⟨x,hx,rfl⟩
    exact ⟨_,(eq _).mpr ⟨j,x,hx,rfl⟩,(b.letter j x).symm⟩
  back := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨j,x,hx,rfl⟩ := (eq _).mp hy
    exact ⟨j,_,mem_image_of_mem _ hx,b.letter j x⟩

theorem identity [Fintype A] (c : Core b.F (copy K)) {u v : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u b.Ω) (hv : AnalyticOnNhd ℂ v b.Ω)
    (eq : ∀ x ∈ unitInterval, u x = v x) : EqOn u v b.Ω := by
  obtain ⟨x,hx⟩ := c.live
  refine hu.eqOn_of_preconnected_of_mem_closure hv b.F.conn.isPreconnected
    (c.sub hx) (closure_mono ?_ (c.accumulation hx))
  rintro _ ⟨⟨y,_,rfl⟩,ne⟩
  exact ⟨eq _ y.property,ne⟩

end Bridge

end CutOverlaps.History.Sets.IntervalCase
