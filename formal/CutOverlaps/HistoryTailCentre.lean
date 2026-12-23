import CutOverlaps.HistoryTailNet

/-! The preimage inclusion supplies a word around each selected centre.
Use the true scale stopping family of the pressure argument. Appending
the last letter costs its elementary estimate plus one distortion. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

open scoped Pointwise

theorem cost_length (U : Piece G) : U.cost ≤ U.length * (-Pressure.bits G.lo) := by
  have h := Pressure.bits_le (pow_pos G.family.system.lo_pos _)
    (G.family.system.scale_bounds U.value.property).1
  rw [Pressure.bits_pow] at h
  rw [Piece.cost,Pressure.loss,mul_neg]
  exact neg_le_neg h

theorem cost_iff (U : Piece G) {t : ℝ} : t ≤ U.cost ↔ tolerance U.cost ≤ tolerance t := by
  rw [tolerance,tolerance,Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2),neg_le_neg_iff]

theorem low_cost (U : Piece G) {t : ℝ} : U.cost ≤ t ↔ tolerance t ≤ tolerance U.cost := by
  rw [tolerance,tolerance,Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2),neg_le_neg_iff]

def margin (D : Distortion.Data G.map Line.segment) := -Pressure.bits G.lo + 2*toll D

private theorem last_edge {α : Type*} [Monoid α] (S : System α) {r : ℝ}
    {N : ℕ} {g : α} (h : g ∈ S.stopped r N) :
    ∃ m : ℕ, ∃ w ∈ S.maps m, ∃ i ∈ S.maps 1, w*i = g ∧ r < S.scale w ∧ S.scale g ≤ r := by
  obtain ⟨m,_,edge⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hprod,small⟩ := Finset.mem_filter.mp edge
  obtain ⟨w,hw,i,hi,eq⟩ := Finset.mem_mul.mp hprod
  obtain ⟨hw,large⟩ := Finset.mem_filter.mp hw
  exact ⟨m,w,hw,i,by simpa only [System.maps,pow_one] using hi,eq,large,small⟩

theorem around (D : Distortion.Data G.map Line.segment) (pre : G.family.system.Preimages K)
    {x : unitInterval} (hx : x ∈ K) (hn : 1 ≤ n) :
    ∃ U : Piece G, n ≤ U.cost ∧ charge D U ≤ n + margin D ∧ ∃ y ∈ K, U.act y = x := by
  have lt : period n < 1 := by
    refine (tolerance_anti (Nat.cast_le.mpr hn)).trans_lt ?_
    rw [tolerance_nat]
    norm_num
  obtain ⟨N,hN⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one G.family.system.hi_pos.le
    G.family.system.hi_lt).eventually_lt_const (period_pos n) |>.exists
  obtain ⟨g,hg,y,hy,eq⟩ := G.family.system.stopped_cover pre lt hN.le hx
  obtain ⟨m,w,hw,i,hi,rfl,large,small⟩ := last_edge G.family.system hg
  let P : Piece G := ⟨m,w,hw⟩
  let V : Piece G := ⟨1,i,hi⟩
  refine ⟨P.join V,(cost_iff _).mpr ?_,?_,y,hy,eq⟩
  · rw [tol_cost]
    exact small
  · have near : P.cost ≤ n := by
      rw [low_cost,tol_cost]
      exact large.le
    have cheap : V.cost ≤ -Pressure.bits G.lo := by
      simpa only [V,Nat.cast_one,one_mul] using cost_length V
    unfold charge margin toll
    linarith only [Piece.cost_upper D P V,near,cheap]

theorem preimages (eq : ∀ x : unitInterval,
    x ∈ K ↔ ∃ i, ∃ y ∈ K, G.restrict i y = x) : G.family.system.Preimages K := by
  intro x hx
  obtain ⟨i,y,hy,he⟩ := (eq x).mp hx
  exact ⟨G.letter i,G.mem_letters.mpr ⟨i,rfl⟩,y,hy,he⟩

end CutOverlaps.History.Tail
