import PeakFlat.SimultaneousPeakGauge
import PeakFlat.RenewalGaugeCocycle

/-! Construct a unit gauge and its exact edge identity from actual
peak mods, square-summable renewal deviations and limiting phases. -/
noncomputable section
namespace PeakFlat.RealizedGaugeCocycle
open Filter Topology PeakFlat.SimultaneousPeakGauge PeakFlat.RenewalGaugeCocycle
variable {I K : Type*} [Fintype K]

private theorem nat_to_integer_tendsto {X : Type*} [TopologicalSpace X]
    (F : ℤ→X) (x : X) (h : Tendsto (fun n : ℕ=>F n) atTop (𝓝 x)) :
    Tendsto F atTop (𝓝 x) := by
  have hT : Tendsto (fun n : ℤ=>n.toNat) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop (b:ℤ)).mono (fun n hn=>by omega)
  refine (h.comp hT).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
  simp only [Function.comp_apply,Int.toNat_of_nonneg hn]

private theorem complex_error_tendsto_of_square_summable (f : ℤ→ℂ)
    (h : Summable (fun n : ℕ=>‖f n‖^2)) : Tendsto f atTop (𝓝 0) := by
  apply nat_to_integer_tendsto
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H := h.tendsto_atTop_zero.eventually_lt_const (show 0<ε^2 by positivity)
  filter_upwards [H] with n hn
  simpa only [dist_zero_right] using (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn

theorem realized_unit_cocycle (ψ : ℤ→K→ℂ) (θ : ℝ) (hθ : 0<θ)
    (hB : ∀ n k,‖ψ n k‖≤1) (hM : ∀ k,Tendsto (fun n : ℤ=>‖ψ n k‖) atTop (𝓝 θ))
    (d : I→ℕ) (R : I→Equiv.Perm K) (a b : ℤ→K→I→ℂ)
    (L : ℕ) (hL : 0<L)
    (hPeriod : ∀ k i,Function.Periodic (fun n=>b n k i) (L:ℤ))
    (hApprox : ∀ k i,Tendsto (fun n : ℤ=>a n k i-b n k i) atTop (𝓝 0))
    (hEdge : ∀ k i,Summable (fun n : ℕ=>‖a n k i*ψ ((n:ℤ)-d i) (R i k)-ψ n k‖^2)) :
    ∃ (u : ℤ→K→ℂ) (f : ℕ→ℕ), StrictMono f ∧ (∀ n k,‖u n k‖=1) ∧
      (∀ n k,Tendsto (fun j=>ψ (n+(f j:ℤ)*(L:ℤ)) k/(θ:ℂ)) atTop (𝓝 (u n k))) ∧
      ∀ n k i,u n k=b n k i*u (n-d i) (R i k) := by
  obtain ⟨u,f,hf,hu,hU⟩ := simultaneous_unit_gauge ψ θ hθ hB hM L hL
  refine ⟨u,f,hf,hu,hU,?_⟩
  intro n k i
  let t (j : ℕ) := n+(f j:ℤ)*(L:ℤ)
  have ht : Tendsto t atTop atTop := (integer_clock_tendsto n L hL).comp hf.tendsto_atTop
  have hb (j : ℕ) : b (t j) k i=b n k i := by
    simpa only [t,nsmul_eq_mul] using (hPeriod k i).nsmul (f j) n
  have hA₀ := ((hApprox k i).comp ht).add_const (b n k i)
  have hA : Tendsto (fun j=>a (t j) k i) atTop (𝓝 (b n k i)) := by
    simpa only [Function.comp_apply,hb,sub_add_cancel,zero_add] using hA₀
  have hV := hU n k
  have hW : Tendsto (fun j=>ψ (t j-d i) (R i k)/(θ:ℂ)) atTop (𝓝 (u (n-d i) (R i k))) := by
    convert hU (n-d i) (R i k) using 2
    dsimp [t]
    congr 2; ring
  have hDev := ((complex_error_tendsto_of_square_summable
    (fun m=>a m k i*ψ (m-d i) (R i k)-ψ m k) (hEdge k i)).comp ht).div_const (θ:ℂ)
  have hDev' : Tendsto (fun j=>a (t j) k i*(ψ (t j-d i) (R i k)/(θ:ℂ))-ψ (t j) k/(θ:ℂ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_div,mul_div_assoc,zero_div] using hDev
  exact gauge_edge_of_limits _ _ _ _ _ _ hA hV hW hDev'

#print axioms realized_unit_cocycle
end PeakFlat.RealizedGaugeCocycle
