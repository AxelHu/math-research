import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Sequences

/-! Simultaneous arbitrarily late returns near even integers, with the
even parity required by the actual signed clock increments. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockEvenTorusReturns
open Filter Topology
open scoped Classical

theorem strictMono_gap (φ : ℕ→ℕ) (hφ : StrictMono φ) (k B : ℕ) :
    B≤φ (k+B)-φ k := by
  have h := hφ.add_le_nat B k
  rw [add_comm B k] at h
  omega

theorem late_additive_returns {V : Type*} [NormedAddCommGroup V] [CompactSpace V]
    (z : V) {ε : ℝ} (hε : 0<ε) (B : ℕ) : ∃ m : ℕ,B≤m ∧ ‖m • z‖<ε := by
  obtain ⟨y,φ,hφ,hy⟩ := SeqCompactSpace.tendsto_subseq (fun k : ℕ=>k • z)
  obtain ⟨k,hk⟩ := (Metric.tendsto_atTop.mp hy) (ε/2) (by positivity)
  have hh : φ k≤φ (k+B) := hφ.monotone (Nat.le_add_right k B)
  refine ⟨φ (k+B)-φ k,strictMono_gap φ hφ k B,?_⟩
  rw [sub_nsmul _ hh,←sub_eq_add_neg,←dist_eq_norm]
  exact (dist_triangle _ y _).trans_lt <|
    (add_lt_add (hk (k+B) (Nat.le_add_right k B))
      (by rw [dist_comm]; exact hk k le_rfl)).trans_le (by linarith)

theorem late_even_torus_returns {J : Type*} [Fintype J] (α : J→ℝ)
    {ε : ℝ} (hε : 0<ε) (B : ℕ) :
    ∃ m : ℕ, B≤m ∧ ∃ q : J→ℤ, ∀ j, |(m:ℝ)*α j-2*(q j:ℝ)|<ε := by
  letI : Fact (0<(2:ℝ)) := ⟨by norm_num⟩
  let z : J→AddCircle (2:ℝ) := fun j=>α j
  obtain ⟨m,hm,hz⟩ := late_additive_returns z hε B
  refine ⟨m,hm,fun j => round ((2:ℝ)⁻¹*((m:ℝ)*α j)),fun j=>?_⟩
  have hj := (pi_norm_lt_iff hε).mp hz j
  change ‖m • (α j : AddCircle (2:ℝ))‖<ε at hj
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul,AddCircle.norm_eq] at hj
  simpa only [mul_comm (2:ℝ)] using hj

end MultiplicativeConvolutions.ClockEvenTorusReturns
