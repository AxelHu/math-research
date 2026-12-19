import SemifieldMarkers.ProgressionApplications
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Intervals

namespace SemifieldMarkers.Progressions

open Finset Filter Set
open scoped BigOperators Topology

noncomputable def digitPoly (p : ℕ) (z : ℝ) :=
  ∑ j : Fin p, z^j.val

theorem digitPoly_nonneg (p : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ digitPoly p z :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg hz _)

theorem digitPoly_at_one (p : ℕ) : digitPoly p 1 = p := by
  simp [digitPoly]

theorem digitPoly_at_zero (p : ℕ) (hp : 0 < p) : digitPoly p 0 = 1 := by
  rw [digitPoly,Fin.sum_univ_eq_sum_range]
  simp only [zero_pow_eq]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr hp)]

theorem digitPoly_derivative_at_one (p : ℕ) (hp : 1 ≤ p) :
    HasDerivAt (digitPoly p) ((p:ℝ)*((p:ℝ)-1)/2) 1 := by
  have h (j : Fin p) : HasDerivAt (fun z : ℝ => z^j.val) (j.val:ℝ) 1 := by
    simpa only [one_pow,mul_one] using (hasDerivAt_pow j.val (1:ℝ))
  have hSum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin p))) (fun j _ => h j)
  have hNat := Finset.sum_range_id_mul_two p
  have hLin : (∑ i ∈ Finset.range p, (i:ℝ)) * 2 = (p:ℝ)*((p:ℝ)-1) := by
    simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_sub hp,Nat.cast_ofNat,Nat.cast_one] using
      congrArg (fun n : ℕ => (n:ℝ)) hNat
  have hEq : (∑ j : Fin p, (j.val:ℝ)) = (p:ℝ)*((p:ℝ)-1)/2 := by
    rw [Fin.sum_univ_eq_sum_range]
    linarith only [hLin]
  rw [hEq] at hSum
  exact hSum

/-- There is a parameter just below one giving exponential saving
for the first monomial factor. Taking the cube avoids differentiating
a real power; at one the derivative is p³(p−1)/2. -/
theorem digitPoly_strict_first (p : ℕ) (hp : 1 < p) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ digitPoly p z ^ 3 < (p:ℝ)^3*z^(p-1) := by
  let f := fun z : ℝ => digitPoly p z ^ 3 - (p:ℝ)^3*z^(p-1)
  have h0 : f 1 = 0 := by simp [f,digitPoly_at_one]
  have hd1 := (digitPoly_derivative_at_one p hp.le).pow 3
  have hd2 := HasDerivAt.const_mul ((p:ℝ)^3) (hasDerivAt_pow (p-1) (1:ℝ))
  have hd : HasDerivAt f ((p:ℝ)^3*((p:ℝ)-1)/2) 1 := by
    convert hd1.sub hd2 using 1
    rw [digitPoly_at_one,one_pow,Nat.cast_sub hp.le,Nat.cast_one,mul_one]
    ring
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hpR
  have hdpos : 0 < (p:ℝ)^3*((p:ℝ)-1)/2 := div_pos (mul_pos (pow_pos hp0 _) (sub_pos.mpr hpR)) (by norm_num)
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hs : ∀ᶠ z in 𝓝[<] (1:ℝ), 0 < slope f 1 z := (tendsto_order.mp hl).1 0 hdpos
  have hnear : ∀ᶠ z in 𝓝[<] (1:ℝ), 0 < z :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hleft : ∀ᶠ z in 𝓝[<] (1:ℝ), z < 1 := self_mem_nhdsWithin
  obtain ⟨z,hz,h1,hS⟩ := (hnear.and (hleft.and hs)).exists
  rw [slope_fun_def_field] at hS
  change 0 < (f z - f 1)/(z-1) at hS
  rw [h0,sub_zero] at hS
  have hf : f z < 0 := ((div_pos_iff.mp hS).resolve_left (fun h => by linarith)).1
  exact ⟨z,hz,h1,sub_neg.mp hf⟩


theorem digitPoly_pos (p : ℕ) (hp : 0 < p) {z : ℝ} (hz : 0 ≤ z) :
    0 < digitPoly p z := by
  have h := Finset.single_le_sum (s := (univ : Finset (Fin p)))
    (f := fun j => z^j.val) (fun j _ => pow_nonneg hz j.val) (Finset.mem_univ ⟨0,hp⟩)
  exact zero_lt_one.trans_le (by simpa only [pow_zero] using h)

theorem digitPoly_continuous (p : ℕ) : Continuous (digitPoly p) :=
  continuous_finset_sum _ (fun j _ => continuous_id.pow j.val)

theorem monomial_count_cutoff {p u k : ℕ} {v z : ℝ} (hz : 0 < z) (h1 : z ≤ 1)
    (hk : (k:ℝ) ≤ v*(u:ℝ)) :
    (Fintype.card (BoundedCode p u k) : ℝ) ≤ (digitPoly p z / z^v)^u := by
  have hPow : (z^v)^u ≤ z^k := by
    rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_natCast z k]
    exact Real.rpow_le_rpow_of_exponent_ge hz h1 hk
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hz _) _)).2
  exact (mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg _)).trans
    (marked_monomial_gf u k hz.le h1)

theorem parameter_first (p : ℕ) (hp : 1 < p) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ digitPoly p z / ((p:ℝ)*z^(((p:ℝ)-1)/3)) < 1 := by
  obtain ⟨z,hz,hz1,hc⟩ := digitPoly_strict_first p hp
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (zero_lt_one.trans hp)
  let v := ((p:ℝ)-1)/3
  have hPower : (z^v)^3 = z^(p-1) := by
    rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_natCast z (p-1)]
    congr 1
    dsimp only [v]
    rw [Nat.cast_sub hp.le,Nat.cast_one]
    ring
  have hpw : 0 < (p:ℝ)*z^v := mul_pos hp0 (Real.rpow_pos_of_pos hz _)
  refine ⟨z,hz,hz1,(div_lt_iff₀ hpw).2 ?_⟩
  rw [one_mul]
  apply (pow_lt_pow_iff_left₀ (digitPoly_nonneg p hz.le) hpw.le (by decide : (3:ℕ) ≠ 0)).mp
  simpa only [mul_pow,hPower] using hc

theorem parameter_second (p : ℕ) (hp : 0 < p) {A : ℝ} (hA : A < 1) :
    ∃ z δ : ℝ, 0 < z ∧ z < 1 ∧ 0 < δ ∧
      A*(digitPoly p z/z^(((p:ℝ)-1)*δ)) < 1 := by
  let f : ℝ → ℝ := fun z => A*digitPoly p z
  have hF : Continuous f := continuous_const.mul (digitPoly_continuous p)
  have h0 : f 0 < 1 := by simpa only [f,digitPoly_at_zero p hp,mul_one] using hA
  have hnear : ∀ᶠ z in 𝓝[>] (0:ℝ), f z < 1 :=
    eventually_nhdsWithin_of_eventually_nhds ((tendsto_order.mp hF.continuousAt).2 1 h0)
  have hleft : ∀ᶠ z in 𝓝[>] (0:ℝ), z < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hright : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨z,hz,hz1,hFz⟩ := (hright.and (hleft.and hnear)).exists
  let g : ℝ → ℝ := fun δ => A*(digitPoly p z / z^(((p:ℝ)-1)*δ))
  have he : Continuous (fun δ : ℝ => z^(((p:ℝ)-1)*δ)) :=
    (Real.continuous_const_rpow hz.ne').comp (continuous_const.mul continuous_id)
  have hg : Continuous g := continuous_const.mul
    (continuous_const.div he (fun δ => (Real.rpow_pos_of_pos hz _).ne'))
  have hg0 : g 0 < 1 := by simpa only [g,mul_zero,Real.rpow_zero,div_one,f] using hFz
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), g δ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds ((tendsto_order.mp hg.continuousAt).2 1 hg0)
  obtain ⟨δ,hδ,hgδ⟩ := (hright.and hsmall).exists
  exact ⟨z,δ,hz,hz1,hδ,hgδ⟩

/-- The exact tau from the paper decays exponentially in the dimension,
uniformly for a small linear degree budget. -/
theorem progression_cap_exponential (p : ℕ) (hp : 1 < p) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (u D : ℕ), (D:ℝ) ≤ δ*u →
      (progressionCap p u D : ℝ)/(p:ℝ)^u ≤ 3*ρ^u := by
  obtain ⟨z,hz,hz1,hzA⟩ := parameter_first p hp
  let v := ((p:ℝ)-1)/3
  let A := digitPoly p z / ((p:ℝ)*z^v)
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (zero_lt_one.trans hp)
  have hA0 : 0 < A := div_pos (digitPoly_pos p (zero_lt_one.trans hp) hz.le)
    (mul_pos hp0 (Real.rpow_pos_of_pos hz _))
  obtain ⟨w,δ,hw,hw1,hδ,hB⟩ := parameter_second p (zero_lt_one.trans hp) hzA
  let B := digitPoly p w / w^(((p:ℝ)-1)*δ)
  have hB0 : 0 < B := div_pos (digitPoly_pos p (zero_lt_one.trans hp) hw.le)
    (Real.rpow_pos_of_pos hw _)
  refine ⟨δ,A*B,hδ,mul_pos hA0 hB0,hB,?_⟩
  intro u D hD
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.le
  have hN := Nat.div_mul_le_self ((p-1)*u) 3
  have hk1a : ((((p-1)*u/3:ℕ):ℝ)*3) ≤ ((p:ℝ)-1)*u := by
    simpa only [Nat.cast_mul,Nat.cast_sub hp.le,Nat.cast_one,Nat.cast_ofNat] using
      (show ((((p-1)*u/3:ℕ):ℝ)*3) ≤ (((p-1)*u:ℕ):ℝ) by exact_mod_cast hN)
  have hk1 : (((p-1)*u/3:ℕ):ℝ) ≤ v*u := by dsimp only [v]; linarith only [hk1a]
  have hk2 : (((p-1)*D:ℕ):ℝ) ≤ ((p:ℝ)-1)*δ*u := by
    rw [Nat.cast_mul,Nat.cast_sub hp.le,Nat.cast_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hp1)
  have hm1 := monomial_count_cutoff (p := p) hz hz1.le hk1
  have hm2 := monomial_count_cutoff (p := p) hw hw1.le hk2
  have hm2' : (Fintype.card (BoundedCode p u ((p-1)*D)) : ℝ) ≤ B^u := hm2
  have hc1 : Fintype.card (Code p u) = Fintype.card (BoundedCode p u ((p-1)*u/3)) := rfl
  have hmul := mul_le_mul hm1 hm2' (Nat.cast_nonneg _) (pow_nonneg
    (div_nonneg (digitPoly_nonneg p hz.le) (Real.rpow_pos_of_pos hz _).le) _)
  push_cast [progressionCap,hc1]
  calc
    _ ≤ 3*((digitPoly p z / z^v)^u * B^u)/(p:ℝ)^u := by
      rw [mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num))
        (pow_nonneg hp0.le _)
    _ = _ := by
      have hEq : ((digitPoly p z / z^v)*B)/(p:ℝ) = A*B := by
        dsimp only [A]
        field_simp
      rw [mul_div_assoc,← mul_pow,← div_pow,hEq]


/-- The paper's p^{-κu} form of the same uniform exponential loss. -/
theorem progression_cap_p_power (p : ℕ) (hp : 1 < p) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ u D : ℕ, (D:ℝ) ≤ δ*u →
      (progressionCap p u D : ℝ)/(p:ℝ)^u ≤ 3*((p:ℝ)^u)^(-κ) := by
  obtain ⟨δ,ρ,hδ,hρ,hρ1,h⟩ := progression_cap_exponential p hp
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp1
  let κ : ℝ := -(Real.log ρ)/(Real.log p)
  have hlog : 0 < Real.log (p:ℝ) := Real.log_pos hp1
  have hκ : 0 < κ := div_pos (neg_pos.mpr (Real.log_neg hρ hρ1)) hlog
  have hρp : (p:ℝ)^(-κ) = ρ := by
    rw [Real.rpow_def_of_pos hp0]
    have hExp : Real.log p * (-κ) = Real.log ρ := by
      dsimp only [κ]
      field_simp
    rw [hExp,Real.exp_log hρ]
  refine ⟨δ,κ,hδ,hκ,fun u D hD => (h u D hD).trans_eq ?_⟩
  rw [← hρp,← Real.rpow_mul_natCast hp0.le,← Real.rpow_natCast_mul hp0.le,mul_comm (-κ)]

end SemifieldMarkers.Progressions
