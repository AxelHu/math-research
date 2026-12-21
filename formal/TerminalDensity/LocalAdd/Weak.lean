import TerminalDensity.LocalAdd.Core
import TerminalDensity.LocalAdd.Approx

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

/-- A violation of an additive bound forces a cubic amount of
mass on one prescribed scale. -/
theorem cubic {P Q T : ℝ → ℝ} (hp : Band P) (hq : Band Q) (hr : Profile T)
    {h c : ℝ} {n : ℕ} (hh : 0 < h) (he : (n : ℝ)*h = 1)
    (hc : 2*h ≤ c) (hc1 : c ≤ 1)
    (ht : Tested T h (c-h/2)) (hP : 3*h ≤ mass P) (hQ : 3*h ≤ mass Q)
    (hs : 1-c+5*h ≤ mass P + mass Q) :
    h^3/2 < triple P Q T := by
  have ha : h^2 ≤ h := by nlinarith [show h ≤ 1 by linarith]
  rw [pow_succ h 2]
  exact single_scale hp hq hr hh hh he le_rfl hc hc1 ht
    (by linarith) (by linarith) (by linarith)

theorem scale_choice {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : 1 < a+b+c) :
    ∃ (n : ℕ) (h : ℝ), 0 < h ∧ (n : ℝ)*h = 1 ∧
      5*h ≤ a ∧ 5*h ≤ b ∧ 2*h ≤ c ∧ 1+8*h ≤ a+b+c := by
  have hp : 0 < min (min (a/5) (b/5)) (min (c/2) ((a+b+c-1)/8)) :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
  let h := 1/((k : ℝ)+1)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hk
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₂
  have hk' : (k : ℝ)+1 ≠ 0 := by positivity
  refine ⟨k+1, h, by unfold h; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ _ hk'
  all_goals unfold h; linarith

theorem near_constant {T : ℝ → ℝ} (hr : Profile T) {h c : ℝ} (hh : 0 < h)
    (he : ∀ x ∈ Icc (0 : ℝ) 2, |prim T x - c*x| ≤ h^2/4) :
    Tested T h (c-h/2) := by
  intro u hu hv
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he u ⟨hu,by linarith⟩)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he (u+h) ⟨by linarith,hv⟩)
  unfold block
  rw [← hr.diff]
  linarith only [h₂,h₃]

/-- Only the two masses and the primitives of the last factor need
to converge. There is no convergence hypothesis on either input
density as a function of position. -/
theorem weak {P Q T : ℕ → ℝ → ℝ} {a b c : ℝ}
    (hp : ∀ j, Band (P j)) (hq : ∀ j, Band (Q j)) (hr : ∀ j, Profile (T j))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hP : Tendsto (fun j => mass (P j)) atTop (𝓝 a))
    (hQ : Tendsto (fun j => mass (Q j)) atTop (𝓝 b))
    (hT : ∀ x ∈ Icc (0 : ℝ) 2, Tendsto (fun j => prim (T j) x) atTop (𝓝 (c*x)))
    (hJ : Tendsto (fun j => triple (P j) (Q j) (T j)) atTop (𝓝 0)) :
    a+b+c ≤ 1 := by
  by_contra! hsum
  obtain ⟨n,h,hh,he,ha',hb',hcl,hs⟩ := scale_choice ha hb hc hsum
  have hconst : Profile (fun _ => c) :=
    ⟨measurable_const, fun _ => hc.le, fun _ => hc1⟩
  have hpr (x : ℝ) : prim (fun _ => c) x = c*x := by simp [prim, mul_comm]
  have hunif := prim_uniform hr hconst (a := 0) (b := 2) (fun x hx => by
    rw [hpr]
    exact hT x hx)
  have hp' := hP.eventually (lt_mem_nhds (show a-h < a by linarith))
  have hq' := hQ.eventually (lt_mem_nhds (show b-h < b by linarith))
  have hj' := hJ.eventually (gt_mem_nhds (show 0 < h^3/2 by positivity))
  have ht' := Metric.tendstoUniformlyOn_iff.mp hunif (h^2/4) (by positivity)
  obtain ⟨j,hpj,hqj,hjj,htj⟩ := (hp'.and (hq'.and (hj'.and ht'))).exists
  change a - h < mass (P j) at hpj
  change b - h < mass (Q j) at hqj
  change triple (P j) (Q j) (T j) < h^3/2 at hjj
  have htt : Tested (T j) h (c-h/2) := by
    apply near_constant (hr j) hh
    intro x hx
    have hu := htj x hx
    rw [hpr, dist_comm, Real.dist_eq] at hu
    exact hu.le
  exact hjj.not_ge (cubic (hp j) (hq j) (hr j) hh he hcl hc1 htt
    (by linarith) (by linarith) (by linarith)).le

end TerminalDensity.LocalAdd
