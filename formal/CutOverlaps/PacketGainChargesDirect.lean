import CutOverlaps.PacketGainChargesSingle
import CutOverlaps.ClockPacketEstimate

/-! Direct branch with a genuine pressure draw. The fixed public
markers and the short square-root marker cost o(n) uniformly over
their values. The two short powers and the clock cost 3 θ n. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter

theorem square_root_cost (A B D : ℝ) {τ : ℝ} (positive : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt n + B)*A + D ≤ τ*n := by
  have h := half_pos positive
  have natCast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [natCast.eventually (eventually_ge_atTop ((A/(τ/2))^2)),
    natCast.eventually (eventually_ge_atTop ((B*A+D)/(τ/2)))] with n big fixed
  have lower := (le_abs_self (A/(τ/2))).trans (by
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt big : |A/(τ/2)| ≤ Real.sqrt n)
  have high := mul_le_mul_of_nonneg_right ((div_le_iff₀' h).mp lower) (Real.sqrt_nonneg n)
  rw [mul_assoc,←pow_two,Real.sq_sqrt (Nat.cast_nonneg _)] at high
  exact (show _ ≤ τ*n by linarith only [high,(div_le_iff₀' h).mp fixed])

variable (G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Target n (p n))

def OneSegmentTests : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∃ B : ℝ, ∀ τ : ℝ, 0 < τ → ∀ N : ℕ,
    ∃ (n : ℕ) (hn : 0 < n) (s : OneSegment G) (v : ℕ), N ≤ n ∧
      (∀ e, (s.length e:ℝ) + s.k ≤ 3*θ*n + Real.sqrt n + B) ∧
      Clock.FromLeft (s.draw analytic h (valid n) hn) id v ≤ (θ+τ)*n

theorem direct (tests : OneSegmentTests G analytic h valid) :
    Direct G.family.system K p := by
  intro θ hθ small τ ht
  obtain ⟨B,frequent⟩ := tests θ hθ small
  obtain ⟨D⟩ := original_distortions G analytic
  obtain ⟨N,later⟩ := eventually_atTop.1
    (square_root_cost (symbolCost G) B (Pressure.bits D.maximum) ht)
  obtain ⟨n,hn,s,v,high,short,observed⟩ := frequent τ ht N
  let q := s.draw analytic h (valid n) hn
  let u := s.target analytic h (valid n) hn
  refine ⟨n,v,q,u,hn,s.law_target analytic h (valid n) hn,?_,?_⟩
  · have seen : (symbol (id : q.A → q.A)).refines (symbol u) :=
      fun x y eq => congrArg u (show y 0 = x 0 from eq)
    exact (Dictionary.Shared.monotone q.paths seen (location q.model v)).trans
      (observed.trans_eq (add_mul _ _ _))
  let L := 3*θ*n + Real.sqrt n + B - s.k
  have low : 0 ≤ symbolCost G := generator_cost_nn G
  have left (a : q.A) : Charge (fun x => (s.outer a.1).val • x) (L*symbolCost G) :=
    (raw_charge (s.outer a.1).property).weaken
      (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (short a.1)) low)
  intro a x hx
  have bill := single_charge (q := q) (d := s.d) (u := u) D
    (fun a => (s.outer a.1).val) left (s.action analytic h (valid n) hn) a ⟨x,hx⟩
  refine bill.trans (add_le_add le_rfl ?_)
  change _ ≤ 3*θ*n*symbolCost G + τ*n
  unfold L
  linarith only [later n high]

end DistinctPressure.PacketGain
