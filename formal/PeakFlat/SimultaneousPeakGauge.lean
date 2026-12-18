import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Instances.Complex
import Mathlib.Tactic

/-! A single subsequence supplies the unit gauge on every integer
clock shift and every finite renewal state. -/
noncomputable section
namespace PeakFlat.SimultaneousPeakGauge
open Filter Topology
variable {K : Type*} [Fintype K]

theorem integer_clock_tendsto (n : ℤ) (L : ℕ) (hL : 0<L) :
    Tendsto (fun j : ℕ=>n+(j:ℤ)*(L:ℤ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  refine (eventually_ge_atTop (b-n).toNat).mono (fun j hj=>?_ )
  have hm : b-n≤(j:ℤ) := by omega
  have hL' : (1:ℤ)≤(L:ℤ) := by omega
  have he : (j:ℤ)≤(j:ℤ)*(L:ℤ) := le_mul_of_one_le_right (by positivity) hL'
  linarith only [hm,he]

theorem simultaneous_unit_gauge (ψ : ℤ→K→ℂ) (θ : ℝ) (hθ : 0<θ)
    (hB : ∀ n k,‖ψ n k‖≤1) (hM : ∀ k,Tendsto (fun n : ℤ=>‖ψ n k‖) atTop (𝓝 θ))
    (L : ℕ) (hL : 0<L) :
    ∃ (u : ℤ→K→ℂ) (f : ℕ→ℕ), StrictMono f ∧ (∀ n k,‖u n k‖=1) ∧
      ∀ n k,Tendsto (fun j=>ψ (n+(f j:ℤ)*(L:ℤ)) k/(θ:ℂ)) atTop (𝓝 (u n k)) := by
  let g (j : ℕ) (nk : ℤ×K) := ψ (nk.1+(j:ℤ)*(L:ℤ)) nk.2/(θ:ℂ)
  let S : Set ((ℤ×K)→ℂ) := Set.pi Set.univ (fun _=>Metric.closedBall 0 (1/θ))
  have hS : IsCompact S := isCompact_univ_pi fun _=>isCompact_closedBall _ _
  have hIn (j : ℕ) : g j ∈ S := by
    intro nk _
    rw [Metric.mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg hθ.le]
    exact div_le_div_of_nonneg_right (hB _ _) hθ.le
  obtain ⟨v,hV,f,hf,hLim⟩ := hS.tendsto_subseq hIn
  let u (n : ℤ) (k : K) := v (n,k)
  have hCoord (n : ℤ) (k : K) :
      Tendsto (fun j=>ψ (n+(f j:ℤ)*(L:ℤ)) k/(θ:ℂ)) atTop (𝓝 (u n k)) :=
    (continuous_apply (n,k)).continuousAt.tendsto.comp hLim
  refine ⟨u,f,hf,?_,hCoord⟩
  intro n k
  have h1 := (continuous_norm.tendsto (u n k)).comp (hCoord n k)
  have h2 := (((hM k).comp (integer_clock_tendsto n L hL)).comp hf.tendsto_atTop).div_const θ
  have H2 : Tendsto (fun j=>‖ψ (n+(f j:ℤ)*(L:ℤ)) k/(θ:ℂ)‖) atTop (𝓝 (1:ℝ)) := by
    simpa only [Function.comp_apply,norm_div,Complex.norm_real,Real.norm_of_nonneg hθ.le,
      div_self hθ.ne'] using h2
  exact tendsto_nhds_unique h1 H2

#print axioms simultaneous_unit_gauge
end PeakFlat.SimultaneousPeakGauge
