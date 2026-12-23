import CutOverlaps.PacketGainReuseCheap

/-! Once a common suffix schedule has been fixed, the marker
and probe constructions can pass to any further subsequence. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter Clock

variable (G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Target n (p n))
    (good : ∀ q : Source K, Original G q → Prop) {b : ℝ}

def Triples (b : ℝ) (hb : 0 < b) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 →
    ∀ (o : Source K) (r : Original G o), good o r →
    ∀ J : ℕ, 0 < J → ∀ ζ : ℝ, 0 < ζ → ζ < 1/20 →
    ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℕ, ∃ d : ℕ → Piece G, ∀ c ≥ N₀,
    ∀ (j : ℕ → ℕ) (hj : ∀ i, 0 < j i), StrictMono j →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ (A C : ℝ) (s : ℕ → ThreeSegment G),
      let N := j ∘ ρ
      let hn := fun i => hj (ρ i)
      let hm := fun i => copies_positive o hb (hn i)
      let q := fun i => (s i).draw r analytic h (valid (N i)) (hn i) (hm i)
      let L := fun i => (s i).packetLabel r analytic h (valid (N i)) (hn i) (hm i) c
      RowChecks q N L θ τ ∧
      (∀ᶠ i in atTop, (s i).suffix = d (N i) ∧ (s i).Linear (N i) A ∧
        (∃ width η : ℝ, (s i).Priced (N i) θ width C ∧
          η*width ≤ θ*N i ∧ ((dimH K).toReal-η)*width ≤ Dictionary.price (s i).ν id) ∧
        (s i).middleChecks r analytic h (valid (N i)) (hn i) (hm i) c J θ ∧
        (s i).rowChecks r analytic h (valid (N i)) (hn i) (hm i) θ ζ ∧
        good (q i) ((s i).original r analytic h (valid (N i)) (hn i) (hm i)))

theorem repeated_tests (hb : 0 < b) (test : Triples G analytic h valid good b hb) :
    Repeated G analytic h valid good b hb := by
  intro θ pos small o r ok J large ζ hz tiny τ ht start
  obtain ⟨N₀,d,experiments⟩ := test θ pos small o r ok J large ζ hz tiny τ ht
  obtain ⟨c,big,j,mono,hj,bill⟩ :=
    choose_cheap G analytic o valid hb d (max N₀ start) pos
  obtain ⟨ρ,increasing,A,C,s,rows,tests⟩ := experiments c (by omega) j hj mono
  let N := j ∘ ρ
  let hn := fun i => hj (ρ i)
  let hm := fun i => copies_positive o hb (hn i)
  let q := fun i => (s i).draw r analytic h (valid (N i)) (hn i) (hm i)
  let L := fun i => (s i).packetLabel r analytic h (valid (N i)) (hn i) (hm i) c
  have cheap (a : ℕ) : ∀ᶠ i in atTop, LowCost (q i) (L i) (a*N i) (2*θ*N i) := by
    filter_upwards [increasing.tendsto_atTop.eventually (bill a),tests] with i hi data
    have now : CheapAt G analytic o b p (N i) c a (s i).suffix θ := by
      rw [data.1]
      exact hi
    exact (s i).cheap analytic (valid := valid) (r := r) (h := h) (hn := hn i) (hb := hb) now
  have grows : Tendsto N atTop atTop := (mono.comp increasing).tendsto_atTop
  obtain ⟨a,angles⟩ := rows.conclusion ht grows cheap
  refine ⟨c,by omega,A,C,?_⟩
  intro k
  obtain ⟨i,high,data,angle⟩ := ((grows.eventually (eventually_ge_atTop (max k a))).and
    (tests.and angles)).exists
  obtain ⟨_,linear,⟨width,η,priced,wide,new⟩,middle,row,kept⟩ := data
  have paid := angle _ (first_read (c := a) (n := N i) (by omega))
  refine ⟨N i,hn i,s i,width,η,by omega,linear,priced,wide,new,?_,middle,row,kept⟩
  exact paid.trans (le_of_eq (by ring))

end DistinctPressure.PacketGain
