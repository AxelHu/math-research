import CutOverlaps.PacketGainReuseWindow
import CutOverlaps.PacketGainRowAssembly

/-! Closing the record-family induction with actual samples.
All length, distortion, list and recovery thresholds are taken
after the geometric constants. The layer allowance is six bits
uniformly in the family and all later choices. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter

variable (G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Target n (p n))
    (good : ∀ q : Source K, Original G q → Prop) {b : ℝ}

abbrev Inventory := Σ q : Source K, {r : Original G q // good q r}

def Repeated (b : ℝ) (hb : 0 < b) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 →
    ∀ (o : Source K) (r : Original G o), good o r →
    ∀ J : ℕ, 0 < J → ∀ ζ : ℝ, 0 < ζ → ζ < 1/20 →
    ∀ τ : ℝ, 0 < τ → ∀ start : ℕ,
    ∃ c ≥ start, ∃ A C : ℝ, ∀ N : ℕ, ∃ (n : ℕ) (hn : 0 < n) (s : ThreeSegment G)
      (width η : ℝ), let hm := copies_positive o hb hn
      N ≤ n ∧ s.Linear n A ∧ s.Priced n θ width C ∧
      η*width ≤ θ*n ∧ ((dimH K).toReal-η)*width ≤ Dictionary.price s.ν id ∧
      s.observed r analytic h (valid n) hn hm c ≤ 3*θ*n+τ*n ∧
      s.middleChecks r analytic h (valid n) hn hm c J θ ∧
      s.rowChecks r analytic h (valid n) hn hm θ ζ ∧
      good (s.draw r analytic h (valid n) hn hm) (s.original r analytic h (valid n) hn hm)

theorem repeated_rows (hb : 0 < b) (trials : Repeated G analytic h valid good b hb) :
    RowReuse G.family.system p (fun i : Inventory G good => i.1) b := by
  intro θ pos tiny i J large ζ hz narrow
  let o := i.1
  let r := i.2.1
  obtain ⟨a,fast⟩ := exists_nat_gt o.data.lyapunov
  refine ⟨a,fast,6,by norm_num,?_⟩
  intro τ ht N
  obtain ⟨start,enough⟩ := old_scale o hb a
  obtain ⟨c,early,A,C,cases⟩ := trials θ pos tiny o r i.2.2 J large ζ hz narrow τ ht start
  obtain ⟨D⟩ := original_distortions G analytic
  obtain ⟨D₀⟩ := distortions o.sys
  have rate := square_root_cost (symbolCost G) (4*C)
    (C + 2*Pressure.bits D.maximum + Pressure.bits D₀.maximum) ht
  have six : ∀ᶠ n : ℕ in atTop, 6 ≤ τ*n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (6/τ))] with n high
    exact (div_le_iff₀' ht).mp high
  obtain ⟨L,later⟩ := eventually_atTop.1 ((padded_length o r hb A).and (rate.and six))
  obtain ⟨n,hn,s,width,η,high,short,priced,wide,new,low,mid,row,kept⟩ :=
    cases (max (max N L) (max c o.data.slots))
  let hm := copies_positive o hb hn
  let q := s.draw r analytic h (valid n) hn hm
  let j : Inventory G good := ⟨q,s.original r analytic h (valid n) hn hm,kept⟩
  obtain ⟨fits,margin,pay⟩ := later n (by omega)
  have enough' := enough c early n (by omega)
  refine ⟨n,j,by omega,s.slots r analytic h (valid n) hn hm,
    targetMetric G analytic s.d n,?_⟩
  exact s.window r analytic h (valid n) hn hm enough' (by omega) pay (fits s short)
    priced D D₀ margin wide new low mid row

end DistinctPressure.PacketGain
