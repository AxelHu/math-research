module

public import PriceInfinite.Spike
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! A rational spike has finite joint degree exactly at p-power
denominators. Every irrational spike has the infinite profile. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → G →+ H} {f : G → A}
variable [Fintype G] [IsDivisibleBy A ℕ] {p s r : ℕ} [hp : Fact p.Prime]

theorem rational_spike_iff (hcard : Fintype.card G = p^s)
    (hn : ¬ Local L f) (b : G) (q : ℚ) (hr : 0 < r) :
    FiniteDegree (fun i => axes r (L i))
      (dd r (spike b ((q : ℝ) : UnitAddCircle))) ↔
      ∃ k : ℕ, q.den = p^k := by
  rw [joint_finite_spike_iff_order hcard hn b _ hr]
  have hq : addOrderOf ((q : ℝ) : UnitAddCircle) = q.den := by
    simpa only [mul_one] using AddCircle.addOrderOf_coe_rat (p := (1:ℝ)) (q := q)
  rw [hq]

theorem irrational_spike (hcard : Fintype.card G = p^s)
    (hn : ¬ Local L f) (b : G) {u : ℝ} (hu : Irrational u) :
    InfiniteProfile L (spike b (u : UnitAddCircle)) := by
  apply (infinite_spike_iff hcard hn b _).mpr
  intro k hk
  have h := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p^k,pow_pos hp.out.pos _,hk⟩
  obtain ⟨q,hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp h
  exact hu ⟨q,by simpa using hq⟩

theorem sqrt_two_spike (hcard : Fintype.card G = p^s) (hn : ¬ Local L f) (b : G) :
    InfiniteProfile L (spike b (Real.sqrt 2 : UnitAddCircle)) :=
  irrational_spike hcard hn b irrational_sqrt_two

/-- A nontrivial list supports a universal choice of irrational weight,
regardless of the input point or the nonlocal function witnessing it. -/
theorem nonlocal_iff_infinite (hcard : Fintype.card G = p^s) :
    (∃ f : G → UnitAddCircle, ¬ Local L f) ↔
      ∃ f : G → UnitAddCircle, InfiniteProfile L f := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,sqrt_two_spike hcard hf 0⟩
  rintro ⟨f,hf⟩
  refine ⟨f,fun hl => (infinite_iff_nonprimary hcard).mp hf 0 ?_⟩
  simpa using hl

end PhasePrices.Polar
