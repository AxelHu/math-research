import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A large Fourier modulus propagates down a contracting address
to an annulus, so almost extremizing frequencies supply a truly
large peak at every scale and a lacunary sequence with bounded gaps. -/
noncomputable section
namespace PeakFlat.FrequentPeaks
open Filter Set Topology Metric
variable {V : Type*} [NormedAddCommGroup V]

theorem step_iter_norm (s : V→V) {b : ℝ} (hb : 0≤b)
    (hUpper : ∀ x,‖s x‖≤b*‖x‖) (x : V) (n : ℕ) :
    ‖(s^[n]) x‖≤b^n*‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact (hUpper _).trans ((mul_le_mul_of_nonneg_left ih hb).trans_eq (mul_assoc ..).symm)

omit [NormedAddCommGroup V] in
theorem monotone_step_iter (s : V→V) (g : V→ℝ)
    (h : ∀ x,g x≤g (s x)) (x : V) (n : ℕ) :
    g x≤g ((s^[n]) x) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (h _)

/-- Starting outside a ball, hit it for the first time by actual
contractions. The last step does not reduce the observable. -/
theorem annulus_hit (s : V→V) (g : V→ℝ) {a b R : ℝ}
    (ha : 0<a) (hb : 0≤b) (hb' : b<1) (hR : 0<R)
    (hLower : ∀ x,a*‖x‖≤‖s x‖) (hUpper : ∀ x,‖s x‖≤b*‖x‖)
    (hGood : ∀ x,g x≤g (s x)) (x : V) (hx : R≤‖x‖) :
    ∃ y : V,a*R≤‖y‖ ∧ ‖y‖≤R ∧ g x≤g y := by
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').mul_const ‖x‖
  rw [zero_mul] at H
  obtain ⟨n,hn⟩ := (H.eventually_lt_const hR).exists
  have hExists : ∃ n : ℕ,‖(s^[n]) x‖≤R :=
    ⟨n,(step_iter_norm s hb hUpper x n).trans hn.le⟩
  let k := Nat.find hExists
  have hk : ‖(s^[k]) x‖≤R := Nat.find_spec hExists
  refine ⟨(s^[k]) x,?_ ,hk,monotone_step_iter s g hGood x k⟩
  by_cases h0 : k=0
  · have hab : a≤1 := by
      have H₁ := (hLower x).trans (hUpper x)
      have hnx : 0<‖x‖ := hR.trans_le hx
      have HH : a≤b := le_of_mul_le_mul_right H₁ hnx
      exact HH.trans hb'.le
    rw [h0,Function.iterate_zero_apply]
    exact ((mul_le_mul_of_nonneg_right hab hR.le).trans_eq (one_mul _)).trans hx
  · have hpred : k-1<k := by omega
    have hB : R<‖(s^[k-1]) x‖ :=
      lt_of_not_ge (Nat.find_min hExists hpred)
    have E : (s^[k]) x=s ((s^[k-1]) x) := by
      conv_lhs => rw [show k=k-1+1 by omega,Function.iterate_succ_apply']
    rw [E]
    exact ((mul_le_mul_of_nonneg_left hB.le ha.le).trans (hLower _))

variable [ProperSpace V]

theorem arbitrarily_height_peaks_in_annuli (s : V→V) (g : V→ℝ) (hg : Continuous g)
    {a b θ R : ℝ} (ha : 0<a) (hb : 0≤b) (hb' : b<1) (hR : 0<R)
    (hLower : ∀ x,a*‖x‖≤‖s x‖) (hUpper : ∀ x,‖s x‖≤b*‖x‖)
    (hGood : ∀ x,g x≤g (s x))
    (hPeak : ∀ ε>0, ∃ x : V,R≤‖x‖ ∧ θ-ε<g x) :
    ∃ y : V,a*R≤‖y‖ ∧ ‖y‖≤R ∧ θ≤g y := by
  let K : Set V := closedBall 0 R ∩ {x : V | a*R≤‖x‖}
  have hK : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)
  have hSome (ε : ℝ) (hε : 0<ε) : ∃ y∈K,θ-ε<g y := by
    obtain ⟨x,hx,h⟩ := hPeak ε hε
    obtain ⟨y,hly,huy,hy⟩ := annulus_hit s g ha hb hb' hR hLower hUpper hGood x hx
    exact ⟨y,⟨mem_closedBall_zero_iff.mpr huy,hly⟩,h.trans_le hy⟩
  obtain ⟨y,hy,hMax⟩ := hK.exists_isMaxOn (by
    obtain ⟨y,hy,_⟩ := hSome 1 one_pos
    exact ⟨y,hy⟩) hg.continuousOn
  refine ⟨y,hy.2,mem_closedBall_zero_iff.mp hy.1,?_⟩
  by_contra! hz
  have hE : 0<(θ-g y)/2 := by linarith only [hz]
  obtain ⟨w,hw,hW⟩ := hSome _ hE
  have H : g w≤g y := hMax hw
  linarith only [H,hW,hz]

omit [ProperSpace V] in
theorem lacunary_peaks_of_annuli (g : V→ℝ) {a θ : ℝ} (ha : 0<a)
    (hAnn : ∀ R>0,∃ x : V,a*R≤‖x‖ ∧ ‖x‖≤R ∧ θ≤g x) :
    ∃ ξ : ℕ→V, 4≤‖ξ 0‖ ∧ (∀ j,θ≤g (ξ j)) ∧
      ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖ ∧ ‖ξ (j+1)‖≤4/a*‖ξ j‖ := by
  obtain ⟨x,hx,_,hPeak⟩ := hAnn (4/a) (div_pos (by norm_num) ha)
  have hx' : 4≤‖x‖ := by
    have e : a*(4/a)=4 := by field_simp [ha.ne']
    rwa [e] at hx
  have H (x' : {v : V // 0<‖v‖}) :
      ∃ y : {v : V // 0<‖v‖},4*‖x'.1‖≤‖y.1‖ ∧ ‖y.1‖≤4/a*‖x'.1‖ ∧ θ≤g y.1 := by
    obtain ⟨y,hL,hU,hG⟩ := hAnn ((4/a)*‖x'.1‖) (mul_pos (div_pos (by norm_num) ha) x'.2)
    have E : a*((4/a)*‖x'.1‖)=4*‖x'.1‖ := by field_simp [ha.ne']
    rw [E] at hL
    exact ⟨⟨y,(mul_pos (by norm_num) x'.2).trans_le hL⟩,hL,hU,hG⟩
  choose S hS using H
  let x₀ : {v : V // 0<‖v‖} := ⟨x,(by norm_num : (0:ℝ)<4).trans_le hx'⟩
  let ξ (j : ℕ) : V := ((S^[j]) x₀).1
  refine ⟨ξ,hx',?_ ,fun j=>?_⟩
  · intro j
    cases j with
    | zero => exact hPeak
    | succ j =>
      change θ≤g ((S^[j+1]) x₀).1
      rw [Function.iterate_succ_apply']
      exact (hS _).2.2
  · dsimp only [ξ]
    rw [Function.iterate_succ_apply']
    exact ⟨(hS _).1,(hS _).2.1⟩


omit [NormedAddCommGroup V] [ProperSpace V] in
theorem exists_fourier_non_decreasing_branch {J : Type*}
    (B : Finset J) (p : J→ℝ) (hp : ∀ j∈B,0≤p j) (hm : ∑ j∈B,p j=1)
    (L : J→V→V) (χ : V→ℂ) (c : J→V→ℂ) (hc : ∀ j∈B,∀ x,‖c j x‖=1)
    (hEq : ∀ x,χ x=∑ j∈B,(p j:ℂ)*c j x*χ (L j x)) (x : V) :
    ∃ j∈B,‖χ x‖≤‖χ (L j x)‖ := by
  have hB : B.Nonempty := by
    by_contra H
    rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.sum_empty] at hm
    exact zero_ne_one hm
  obtain ⟨j,hj,hMax⟩ := Finset.exists_max_image B (fun j=>‖χ (L j x)‖) hB
  refine ⟨j,hj,?_⟩
  calc
    ‖χ x‖ ≤ ∑ k∈B,‖(p k:ℂ)*c k x*χ (L k x)‖ := by rw [hEq]; exact norm_sum_le _ _
    _ = ∑ k∈B,p k*‖χ (L k x)‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp k hk),hc k hk,mul_one]
    _ ≤ ∑ k∈B,p k*‖χ (L j x)‖ :=
      Finset.sum_le_sum (fun k hk=>mul_le_mul_of_nonneg_left (hMax k hk) (hp k hk))
    _ = _ := by rw [←Finset.sum_mul,hm,one_mul]

theorem lacunary_peaks_of_fourier_equation {J : Type*}
    (B : Finset J) (p : J→ℝ) (hp : ∀ j∈B,0≤p j) (hm : ∑ j∈B,p j=1)
    (L : J→V→V) (χ : V→ℂ) (hχ : Continuous χ) (c : J→V→ℂ)
    (hc : ∀ j∈B,∀ x,‖c j x‖=1)
    (hEq : ∀ x,χ x=∑ j∈B,(p j:ℂ)*c j x*χ (L j x))
    {a b θ : ℝ} (ha : 0<a) (hb : 0≤b) (hb' : b<1)
    (hLower : ∀ j∈B,∀ x,a*‖x‖≤‖L j x‖) (hUpper : ∀ j∈B,∀ x,‖L j x‖≤b*‖x‖)
    (hPeak : ∀ R ε,0<ε → ∃ x : V,R≤‖x‖ ∧ θ-ε<‖χ x‖) :
    ∃ ξ : ℕ→V,4≤‖ξ 0‖ ∧ (∀ j,θ≤‖χ (ξ j)‖) ∧
      ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖ ∧ ‖ξ (j+1)‖≤4/a*‖ξ j‖ := by
  choose j hj hGood using exists_fourier_non_decreasing_branch B p hp hm L χ c hc hEq
  let S (x : V) := L (j x) x
  exact lacunary_peaks_of_annuli (fun x=>‖χ x‖) ha (fun R hR=>
    arbitrarily_height_peaks_in_annuli S (fun x=>‖χ x‖) hχ.norm ha hb hb' hR
      (fun x=>hLower (j x) (hj x) x) (fun x=>hUpper (j x) (hj x) x) hGood (hPeak R))



omit [ProperSpace V] in
theorem peak_norm_upper_geometric (ξ : ℕ→V) {Q : ℝ} (hQ : 0≤Q)
    (hξ : ∀ j,‖ξ (j+1)‖≤Q*‖ξ j‖) (j : ℕ) : ‖ξ j‖≤Q^j*‖ξ 0‖ := by
  induction j with
  | zero => simp only [pow_zero,one_mul,le_refl]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact (hξ j).trans (mul_le_mul_of_nonneg_left ih hQ)

omit [ProperSpace V] in
theorem many_peaks_below_cutoff (ξ : ℕ→V) {Q U : ℝ} (hQ : 1<Q) (h₀ : 0<‖ξ 0‖)
    (hU : ‖ξ 0‖≤U) (hξ : ∀ j,‖ξ (j+1)‖≤Q*‖ξ j‖) :
    ∃ N : ℕ, Real.log (U/‖ξ 0‖)/Real.log Q≤(N:ℝ) ∧
      ∀ j<N,‖ξ j‖≤U := by
  let C := Real.log (U/‖ξ 0‖)/Real.log Q
  let N := ⌊C⌋₊+1
  have hC : 0≤C := div_nonneg (Real.log_nonneg ((one_le_div h₀).mpr hU)) (Real.log_pos hQ).le
  have hQ0 : 0<Q := (zero_lt_one : (0:ℝ)<1).trans hQ
  have hU0 : 0<U := h₀.trans_le hU
  have hEq : Q^C=U/‖ξ 0‖ := by
    rw [Real.rpow_def_of_pos hQ0]
    have E : Real.log Q*C=Real.log (U/‖ξ 0‖) := by
      unfold C
      field_simp [(Real.log_pos hQ).ne']
    rw [E,Real.exp_log (div_pos hU0 h₀)]
  refine ⟨N,?_ ,fun j hj=>?_⟩
  · have H := Nat.lt_floor_add_one C
    change C≤(⌊C⌋₊+1:ℕ)
    simpa only [Nat.cast_add,Nat.cast_one] using H.le
  · have hJ : j≤⌊C⌋₊ := by omega
    have hj' : (j:ℝ)≤C := (by exact_mod_cast hJ : (j:ℝ)≤(⌊C⌋₊:ℕ)).trans (Nat.floor_le hC)
    have H : Q^j≤U/‖ξ 0‖ := by
      rw [←Real.rpow_natCast Q j,←hEq]
      exact Real.rpow_le_rpow_of_exponent_le hQ.le hj'
    exact (peak_norm_upper_geometric ξ hQ0.le hξ j).trans ((le_div_iff₀ h₀).mp H)


#print axioms annulus_hit
#print axioms arbitrarily_height_peaks_in_annuli
#print axioms lacunary_peaks_of_annuli
#print axioms lacunary_peaks_of_fourier_equation
#print axioms many_peaks_below_cutoff
end PeakFlat.FrequentPeaks
