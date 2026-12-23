import CutOverlaps.HistorySetsControl
import CutOverlaps.HistorySetsRoot
import DistinctPressure.PressureBoxLimit

/-! The stopping rule is applied on the original domain. The
centers and the covering radius belong to the ambient plane. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
open Metric
open scoped ENNReal NNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

namespace Block
variable (h : Block F K m)
omit [Nonempty A]

theorem back (c : Core F K) : h.S.Preimages {z : Ω | z.val ∈ K} := by
  intro z hz
  obtain ⟨a,ha,x,hx,eq⟩ := c.preimage m hz
  refine ⟨pack F ⟨a,ha⟩,?_,⟨x,c.sub hx⟩,hx,Subtype.ext ?_⟩
  · rw [h.letters]
    exact (mem_stage F).mpr ha
  exact (at_point a (c.sub hx)).symm.trans eq

theorem cover (c : Core F K) {N : ℕ} {r : ℝ} (hr : r < 1) (hN : h.S.hi^N ≤ r)
    (hx : x ∈ K) :
    ∃ a ∈ h.S.stopped r N, ∃ y ∈ K, act a.val y = x := by
  obtain ⟨a,ha,y,hy,eq⟩ := h.S.stopped_cover (h.back c) hr hN
    (z := (⟨x,c.sub hx⟩ : Ω)) hx
  exact ⟨a,ha,_,hy,(at_point a.val y.property).trans (congrArg Subtype.val eq)⟩

theorem stopped_level {N : ℕ} {r : ℝ} {a : Element F} (ha : a ∈ h.S.stopped r N) :
    ∃ n ≥ m, a.val ∈ level F n ∧ Sets.scale K a.val ≤ r := by
  letI : DecidableEq (Element F) := fun x y => Classical.propDecidable (x = y)
  obtain ⟨n,_,he⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨hm,low⟩ := h.S.edge_member he
  rw [h.maps] at hm
  exact ⟨m*(n+1),Nat.le_mul_of_pos_right m (Nat.succ_pos _),(mem_stage F).mp hm,
    (h.scale a).symm.trans_le low⟩

theorem centers (c : Core F K) (q : Control F K) (hm : q.N ≤ m)
    {N : ℕ} {r : ℝ≥0} (hr : (r:ℝ) < 1) (hN : h.S.hi^N ≤ (r:ℝ)/q.radius) :
    coveringNumber r K ≤ ↑(h.S.stopped ((r:ℝ)/q.radius) N).card := by
  obtain ⟨x₀,hx⟩ := c.live
  have pos : 0 < q.radius := one_pos.trans_le q.wide
  have small : (r:ℝ)/q.radius < 1 := (div_lt_one pos).mpr (hr.trans_le q.wide)
  let V := h.S.stopped ((r:ℝ)/q.radius) N
  let centers := V.image fun a => act a.val x₀
  have sub : (centers : Set ℂ) ⊆ K := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,_,lev,_⟩ := h.stopped_level ha
    exact c.maps lev hx
  have cov : IsCover r K (centers : Set ℂ) := by
    intro z hz
    obtain ⟨a,ha,y,hy,rfl⟩ := h.cover c small hN hz
    obtain ⟨n,ge,lev,low⟩ := h.stopped_level ha
    refine ⟨act a.val x₀,Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
    change edist _ _ ≤ (r : ℝ≥0∞)
    rw [edist_dist,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((q.diameter c (hm.trans ge) lev hy hx).trans
      ((le_div_iff₀' pos).mp low))
  have card := cov.coveringNumber_le_encard sub
  rw [Set.encard_coe_eq_coe_finsetCard] at card
  exact card.trans (ENat.coe_le_coe.mpr Finset.card_image_le)

end Block

end CutOverlaps.History.Sets
