import PeakCoeff.Digits.PathCost

/-! The full integer-base endpoint constants and a certified interval
of phase locking for the genuine angular optimization problem. -/

noncomputable section
namespace PeakDigits
open Real Filter Topology Finset MeasureTheory

def best (s : ℕ) (ω : ℝ) (N : ℕ) := sSup (Set.range (angularSum s ω N))

theorem limit_of_bounds {f : ℕ → ℝ → ℝ} {b B : ℝ}
    (h : ∀ N : ℕ,(∀ x : ℝ,f N x ≤ N*b+B) ∧ (∃ x : ℝ,N*b-B≤f N x)) :
    Tendsto (fun N : ℕ => sSup (Set.range (f N))/(N:ℝ)) atTop (𝓝 b) := by
  have he : Tendsto (fun n : ℕ => B/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => b+B/(n:ℝ)) atTop (𝓝 b) := by
    simpa only [add_zero] using he.const_add b
  have hl : Tendsto (fun n : ℕ => b-B/(n:ℝ)) atTop (𝓝 b) := by
    simpa only [sub_zero] using he.const_sub b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨x,hx⟩ := (h n).2
    have hp : 0<(n:ℝ) := by positivity
    have hb : BddAbove (Set.range (f n)) := ⟨_,Set.forall_mem_range.2 (h n).1⟩
    rw [le_div_iff₀' hp,mul_sub,mul_div_cancel₀ _ hp.ne']
    exact hx.trans (le_csSup hb (Set.mem_range_self _))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0<(n:ℝ) := by positivity
    rw [div_le_iff₀' hp,mul_add,mul_div_cancel₀ _ hp.ne']
    exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 (h n).1)

variable {s m : ℕ} {δ : ℝ} (hs : 3≤s)
include hs

theorem locked (hm : Odd m) (hd : Certified s δ) :
    Tendsto (fun N : ℕ => best s (-(m*angle s)+δ) N/N) atTop (𝓝 (target s δ)) := by
  obtain ⟨_,_,h⟩ := path_bounds hs hm hd
  exact limit_of_bounds h

theorem even_limit (hm : Even m) :
    Tendsto (fun N : ℕ => best s (-(m*angle s)) N/N) atTop (𝓝 2) := by
  apply limit_of_bounds (B:=0)
  intro N
  simp only [add_zero,sub_zero]
  constructor
  · intro x
    unfold angularSum
    calc
      _ ≤ ∑ _ ∈ range N, (2:ℝ) := by
        exact sum_le_sum fun _ _ => mul_le_of_le_one_right (by norm_num) (cos_le_one _)
      _ = _ := by simp
  · refine ⟨m*angle s,?_⟩
    unfold angularSum
    have he (n : ℕ) : cos ((s:ℝ)^n*(m*angle s) + -(m*angle s))=1 := by
      have h := principal_cos (orbit s m n (m*angle s)) 0
      rw [even_orbit hs hm,add_zero,add_zero,cos_zero] at h
      rw [←sub_eq_add_neg]
      exact h.symm
    simp [he]

theorem endpoint (m : ℕ) :
    Tendsto (fun N : ℕ => best s (-(m*angle s)) N/N)
      atTop (𝓝 (if Even m then 2 else 2*cos (π/((s:ℝ)+1)))) := by
  rcases Nat.even_or_odd m with hm|hm
  · rw [if_pos hm]
    exact even_limit hs hm
  · rw [if_neg (Nat.not_even_iff_odd.2 hm)]
    simpa only [target,contact,cos_zero,mul_one,add_zero] using
      locked hs hm (certified_zero hs)

theorem open_lock :
    ∃ ε>0, ∀ δ : ℝ, |δ|<ε →
      Tendsto (fun N : ℕ => best s (-angle s+δ) N/N)
        atTop (𝓝 (2*cos (π/((s:ℝ)+1))*cos δ)) := by
  obtain ⟨ε,hε,h⟩ := certified_near hs
  refine ⟨ε,hε,fun δ hδ => ?_⟩
  simpa only [Nat.cast_one,one_mul] using locked hs odd_one (h δ hδ)

omit hs in
theorem Law.digit_endpoint {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s (1/2) ν)
    {a : ℝ} (ha : 1/(s:ℝ)<a) (ha' : a<1) (m : ℕ) :
    Tendsto (fun N : ℕ => optimum s ν a m N/N) atTop
      (𝓝 (if Even m then 2 else 2*cos (π/((s:ℝ)+1)))) := by
  simp only [optimum,H.equal_weights ha ha']
  exact endpoint H.base m

end PeakDigits
