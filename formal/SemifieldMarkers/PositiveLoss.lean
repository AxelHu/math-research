import SemifieldMarkers.MonomialLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace SemifieldMarkers.PositiveLoss

open Filter
open scoped Topology

/-- For large q the two scalar losses are uniformly smaller than the
main density, with exactly the exponent conditions in the paper. -/
theorem eventually_positive (c κ C : ℝ) (hκ : 3*c < κ)
    (hc : 3*c < 1/2) :
    ∀ᶠ q : ℝ in atTop,
      ∀ α β ζ L ε τ : ℝ, q^(-c) ≤ α → q^(-c) ≤ β →
        0 ≤ ζ → ζ ≤ q^c → 0 ≤ L → L ≤ q^c → 0 ≤ ε → ε ≤ C*q^(-(1/2:ℝ)) →
        0 ≤ τ → τ ≤ 3*q^(-κ) →
        0 < α*β - Real.sqrt (α*β*ζ*ε) - L*τ := by
  have hT1 : Tendsto (fun q : ℝ => q^(3*c-1/2)) atTop (𝓝 0) := by
    rw [show 3*c-1/2 = -(1/2-3*c) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hc)
  have hT2 : Tendsto (fun q : ℝ => q^(3*c-κ)) atTop (𝓝 0) := by
    rw [show 3*c-κ = -(κ-3*c) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hκ)
  have hT1' : Tendsto (fun q : ℝ => C*q^(3*c-1/2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hT1.const_mul C
  have hB' : Tendsto (fun q : ℝ => 3*q^(3*c-κ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hT2.const_mul (3:ℝ)
  have h1 : ∀ᶠ q : ℝ in atTop, C*q^(3*c-1/2) < 1/9 :=
    (tendsto_order.mp hT1').2 _ (by norm_num)
  have h2 : ∀ᶠ q : ℝ in atTop, 3*q^(3*c-κ) < 1/3 :=
    (tendsto_order.mp hB').2 _ (by norm_num)
  filter_upwards [Ioi_mem_atTop (1:ℝ),h1,h2] with q hq hCq hBq
  intro α β ζ L ε τ hα hβ hζ hζq hL hLq hε hεq hτ hτq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqc (r : ℝ) : 0 < q^r := Real.rpow_pos_of_pos hq0 _
  have hα0 := (hqc (-c)).trans_le hα
  have hβ0 := (hqc (-c)).trans_le hβ
  have hαβ := mul_pos hα0 hβ0
  have hM0 : q^(-2*c) ≤ α*β := by
    have h := mul_le_mul hα hβ (hqc (-c)).le hα0.le
    rwa [← Real.rpow_add hq0,show -c + -c = -2*c by ring] at h
  have hE : ζ*ε ≤ α*β/9 := by
    calc
      _ ≤ q^c*(C*q^(-(1/2:ℝ))) := mul_le_mul hζq hεq hε (hqc c).le
      _ = (C*q^(3*c-1/2))*q^(-2*c) := by
        rw [mul_left_comm,← Real.rpow_add hq0, mul_assoc,← Real.rpow_add hq0]
        ring_nf
      _ ≤ (1/9)*q^(-2*c) := mul_le_mul_of_nonneg_right hCq.le (hqc (-2*c)).le
      _ ≤ _ := by nlinarith only [hM0]
  have hF : L*τ ≤ α*β/3 := by
    calc
      _ ≤ q^c*(3*q^(-κ)) := mul_le_mul hLq hτq hτ (hqc c).le
      _ = (3*q^(3*c-κ))*q^(-2*c) := by
        rw [mul_left_comm,← Real.rpow_add hq0,mul_assoc,← Real.rpow_add hq0]
        ring_nf
      _ ≤ (1/3)*q^(-2*c) := mul_le_mul_of_nonneg_right hBq.le (hqc (-2*c)).le
      _ ≤ _ := by nlinarith only [hM0]
  have hS : Real.sqrt (α*β*ζ*ε) ≤ α*β/3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_assoc (α*β)]
    have hx := mul_le_mul_of_nonneg_left hE hαβ.le
    nlinarith only [hx]
  linarith only [hS,hF,hαβ]


/-- The numerical epsilon in the manuscript has the asserted inverse
square-root upper bound when n grows at most like q^c, c ≤ 1/2. -/
theorem epsilon_bound {q c : ℝ} {n r d : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    (hd : 1 ≤ d) (hc : c ≤ 1/2) (hn : (n:ℝ) ≤ q^c) :
    (d:ℝ)*n*q^(r-1)/(q^r-1) + ((d:ℝ)-1)/Real.sqrt q ≤ (3*(d:ℝ))*q^(-(1/2:ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hq2 : 2 ≤ q^r :=
    hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ r from hr))
  have hqR : 0 < q^r-1 := by linarith
  have hqd : q^(r-1)/(q^r-1) ≤ 2/q := by
    rw [div_le_div_iff₀ hqR hq0]
    have hEq : q^r = q^(r-1)*q := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ r from hr),pow_succ]
    linarith only [hEq,hq2]
  have hleft : (d:ℝ)*n*q^(r-1)/(q^r-1) ≤ 2*(d:ℝ)*q^(-(1/2:ℝ)) := by
    calc
      _ = (d:ℝ)*n*(q^(r-1)/(q^r-1)) := by ring
      _ ≤ (d:ℝ)*n*(2/q) := mul_le_mul_of_nonneg_left hqd (by positivity)
      _ = 2*(d:ℝ)*(n/q) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ q^c/q := div_le_div_of_nonneg_right hn hq0.le
          _ = q^(c-1) := by nth_rw 2 [← Real.rpow_one q]; exact (Real.rpow_sub hq0 _ _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hc])
  have hright : ((d:ℝ)-1)/Real.sqrt q ≤ (d:ℝ)*q^(-(1/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_neg hq0.le,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [hleft,hright]


open SemifieldMarkers.Progressions

/-- The scalar endgame of the main theorem, using the manuscript's
actual epsilon and tau, and the lower bound on beta from retaining
at least one filter outcome. The underlying pencil estimates are a
separate input to the already-formalized finite geometric inequality. -/
theorem manuscript_eventually_positive (p d : ℕ) (hp : 1 < p) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
      ∀ t s L n r B : ℕ, 0 < r → 1 ≤ B →
        (t:ℝ)+s ≤ c*a → (L:ℝ) ≤ ((p:ℝ)^a)^c → (n:ℝ) ≤ ((p:ℝ)^a)^c →
        ∀ α : ℝ, ((p:ℝ)^a)^(-c) ≤ α →
        let q := (p:ℝ)^a
        let β := (B:ℝ)/(p:ℝ)^t
        let ε := (d:ℝ)*n*q^(r-1)/(q^r-1) + ((d:ℝ)-1)/Real.sqrt q
        let τ := (progressionCap p a (d*(2*t+s)) : ℝ)/q
        0 < α*β - Real.sqrt (α*β*(p:ℝ)^t*ε) - (L:ℝ)*τ := by
  obtain ⟨δ,κ,hδ,hκ,hCap⟩ := progression_cap_p_power p hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp1
  let c : ℝ := min (κ/6) (min (1/12) (δ/(4*(d+1:ℝ))))
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hcκ : 3*c < κ := by
    have h := min_le_left (κ/6) (min (1/12) (δ/(4*(d+1:ℝ))))
    change c ≤ κ/6 at h
    linarith only [h,hκ]
  have hc12 : c ≤ 1/12 := (min_le_right _ _).trans (min_le_left _ _)
  have hcδ : c ≤ δ/(4*(d+1:ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have hBudget : 2*(d:ℝ)*c ≤ δ := by
    have h := (le_div_iff₀ (show 0 < (4:ℝ)*(d+1) by positivity)).mp hcδ
    nlinarith only [h,hc0,hd0]
  have hQ : Tendsto (fun a : ℕ => (p:ℝ)^a) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp1
  have hEv := hQ.eventually (eventually_positive c κ (3*d) hcκ (by linarith only [hc12]))
  have hLarge := hQ.eventually (eventually_ge_atTop (2:ℝ))
  refine ⟨c,hc0,?_⟩
  filter_upwards [hEv,hLarge] with a hCoef hq
  intro t s L n r B hr hB ht hL hn α hα
  dsimp only
  let q := (p:ℝ)^a
  let β := (B:ℝ)/(p:ℝ)^t
  let ε := (d:ℝ)*n*q^(r-1)/(q^r-1)+((d:ℝ)-1)/Real.sqrt q
  let τ := (progressionCap p a (d*(2*t+s)) : ℝ)/q
  have hz : (p:ℝ)^t ≤ q^c := by
    change (p:ℝ)^t ≤ ((p:ℝ)^a)^c
    rw [← Real.rpow_natCast (p:ℝ) t,← Real.rpow_natCast_mul hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by nlinarith only [ht,Nat.cast_nonneg (α := ℝ) s])
  have hβ : q^(-c) ≤ β := by
    have hq0 : 0 < q := pow_pos hp0 _
    rw [Real.rpow_neg hq0.le,← one_div]
    calc
      _ ≤ 1/(p:ℝ)^t := one_div_le_one_div_of_le (pow_pos hp0 _) hz
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hp0.le _)
        exact_mod_cast hB
  have hqr : 0 < q^r-1 := by
    have hlarge : 2 ≤ q^r :=
      hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hq]) (show 1 ≤ r from hr))
    linarith only [hlarge]
  have hε0 : 0 ≤ ε := by
    dsimp only [ε]
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact add_nonneg (div_nonneg (by positivity) hqr.le)
      (div_nonneg (sub_nonneg.mpr hd1) (Real.sqrt_nonneg _))
  have hDegree : ((d*(2*t+s):ℕ):ℝ) ≤ δ*a := by
    push_cast
    have h₂ : 2*(t:ℝ)+s ≤ 2*c*a := by nlinarith only [ht,Nat.cast_nonneg (α := ℝ) s]
    exact (mul_le_mul_of_nonneg_left h₂ hd0).trans (by
      rw [show (d:ℝ)*(2*c*a) = (2*d*c)*a by ring]
      exact mul_le_mul_of_nonneg_right hBudget (Nat.cast_nonneg _))
  have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)
  exact hCoef α β ((p:ℝ)^t) (L:ℝ) ε τ hα hβ (pow_nonneg hp0.le _) hz
    (Nat.cast_nonneg _) hL hε0 (epsilon_bound hq hr hd (by linarith only [hc12]) hn)
    hτ0 (hCap a _ hDegree)

end SemifieldMarkers.PositiveLoss
