import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Exponential lag estimates yield an actual periodic limit, with a
single geometric error bound for every residue class. -/
noncomputable section
namespace PeakFlat.PeriodicExponentialGauge
open Filter Topology

variable {α : Type*} [MetricSpace α] [CompleteSpace α]

theorem periodic_limit_of_lag_exponent (f : ℕ → α) (N L : ℕ)
    (hL : 0 < L) {C q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hstep : ∀ n, dist (f (N+n)) (f (N+n+L)) ≤ C*q^n) :
    ∃ g : ℕ → α, Function.Periodic g L ∧
      (∀ n, dist (f (N+n)) (g n) ≤ C*q^n/(1-q^L)) ∧
      (∀ a, Tendsto (fun j : ℕ => f (N+a+j*L)) atTop (𝓝 (g a))) := by
  have hqL : q^L < 1 := pow_lt_one₀ hq hq₁ hL.ne'
  let z (a j : ℕ) := f (N+a+j*L)
  have hgeom (a j : ℕ) : dist (z a j) (z a (j+1)) ≤ (C*q^a)*(q^L)^j := by
    simpa only [z, Nat.add_mul, one_mul, ← Nat.add_assoc, pow_add, pow_mul',
      mul_assoc] using hstep (a+j*L)
  have hconv (a : ℕ) : ∃ g, Tendsto (z a) atTop (𝓝 g) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hqL (hgeom a))
  choose G hG using hconv
  let g (n : ℕ) := G (n%L)
  have hperiod : Function.Periodic g L := by
    intro n
    simp [g]
  have hd (n : ℕ) : n%L+n/L*L=n := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  refine ⟨g,hperiod,?_,?_⟩
  · intro n
    have h := dist_le_of_le_geometric_of_tendsto _ _ hqL (hgeom (n%L)) (hG (n%L)) (n/L)
    simpa only [z, g, Nat.add_assoc, ← pow_mul', mul_assoc, ← pow_add, hd] using h
  · intro a
    have H := (hG (a%L)).comp (tendsto_add_atTop_nat (a/L))
    have e (j : ℕ) : a%L+(j+a/L)*L = a+j*L := by
      rw [Nat.add_mul, Nat.add_left_comm, hd a, Nat.add_comm]
    have eq : (z (a%L) ∘ fun j : ℕ => j+a/L) = z a := by
      funext j
      simp only [Function.comp_apply, z, Nat.add_assoc, e]
    simpa only [eq, g, z, Function.comp_def] using H

#print axioms periodic_limit_of_lag_exponent
end PeakFlat.PeriodicExponentialGauge
