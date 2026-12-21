import CutOverlaps.GeometricTests
import CutOverlaps.TreeReports
import CutOverlaps.ComponentRate

/-! Simultaneous choice of the comparison schedule. The level
zero entropy error and the profile are fixed before choosing the
target length. The reference selector may then depend on the
dyadic level. -/

noncomputable section
open MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Components
open Slots

def Profile.schedule (u : Profile) {K c : ℕ} (hk : K+1 ≤ c) {err : ℕ → ℝ}
    (h : Tendsto err atTop (𝓝 0)) : Scales K where
  c := c
  scale := hk
  C := u.C
  cost := u.cost
  profile := u.e
  decreasing := u.decreasing
  nonneg := u.nonneg
  decay := u.decay
  err := err
  negligible := h

variable {A X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} {g : Extension f Y} {D ℓ : ℕ} {p : Process A}
    {ν : ι → Measure (Future A)} {ε η S B c₀ : ℝ} {d : Ends p ν ε η}

theorem assemble (room : Room g D) (base : 1 ≤ B) (hℓ : 0 < ℓ)
    (sections : SectionLaw g B c₀ ℓ) (reports : ExpReports f p S) (tree : TreeReports f d) :
    Requirements f S d ℓ c₀ := by
  obtain ⟨u,prices⟩ := tree
  obtain ⟨T,above⟩ := eventually_atTop.mp prices
  obtain ⟨L,law⟩ := sections
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 1] with r hr
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 8] with K hK
  obtain ⟨c,hk,covers⟩ := cover_exists B K
  have hc : 0 < c := (Nat.succ_pos K).trans_le hk
  obtain ⟨err,limit,coarse⟩ := reports.level_zero hc
  let h := rawLength ℓ r
  have grow : Tendsto (fun a : ℕ => a*h) atTop atTop :=
    CutOverlaps.progression (raw_pos hℓ r)
  refine ⟨u.schedule hk (limit.comp grow),?_⟩
  filter_upwards [eventually_ge_atTop 1,grow.eventually coarse,
    grow.eventually (eventually_ge_atTop (Fintype.card A)),
    grow.eventually (eventually_ge_atTop D),grow.eventually (eventually_ge_atTop 8),
    grow.eventually (eventually_ge_atTop L),grow.eventually (eventually_ge_atTop T)]
    with a ha cost hm hd big large enough
  let n := a*h
  let s := (K+1)*n
  have hs : n ≤ s := Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
  have hs' : s ≤ c*n := Nat.mul_le_mul_right n hk
  have long (i : ℕ) := width_long hc n i
  have trees (i : ℕ) := (above (width c n i) (enough.trans (long i))).concrete
    (Action.compatible X) hc hm (by exact le_trans (by decide : 2 ≤ 8) big) hs hs'
  choose j price using trees
  refine ⟨j,?_,fun i _ => price i,cost⟩
  intro i _ l hl
  have counted := law _ _ large (long i) r a K hr ha hK rfl
  exact geometry d j room base hc hk covers big hd hm counted (by omega)

end CutOverlaps.Components
