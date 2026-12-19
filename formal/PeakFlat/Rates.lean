import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The final scalar step of the large-spectrum asymptotic:
optimize the integer Fourier moment and keep the lower-order errors
from covering or thickening. -/

noncomputable section
open Filter Topology Real Set

namespace PeakFlat.Rates

/-- The loss per localized peak, written in the sign convention of the paper. -/
def loss (t : ℝ) : ℝ := -log t

def rate (t : ℝ) : ℝ := (loss t)⁻¹

lemma loss_pos {t : ℝ} (ht : 0<t) (h₁ : t<1) : 0<loss t := by
  exact neg_pos.mpr (log_neg ht h₁)

lemma denominator_pos {δ : ℝ} (hδ : 0<δ) (h₁ : δ<1) : 0<δ*loss δ :=
  mul_pos hδ (loss_pos hδ h₁)

/-- Round up to the next even moment. The power term is at most δ
and rounding costs at most another 2δ. -/
theorem moment_optimized {a c D t δ : ℝ} (ht : 0<t) (h₁ : t<1)
    (hδ : 0<δ) (hδ₁ : δ<1) (hc : 0≤c)
    (m₀ : ℕ) (moments : ∀ m : ℕ, m₀≤m → a ≤ 2*(m:ℝ)*δ + c*t^(2*m) + D*δ) :
    a / (δ*loss δ) ≤ rate t + (2*(m₀:ℝ)+2+c+D)/loss δ := by
  have tL := loss_pos ht h₁
  have δL := loss_pos hδ hδ₁
  let u := loss δ / (2*loss t)
  have u₀ : 0≤u := by dsimp [u]; positivity
  let m := m₀+⌈u⌉₊
  have hm : u≤(m:ℝ) :=
    (Nat.le_ceil u).trans (by exact_mod_cast (Nat.le_add_left ⌈u⌉₊ m₀))
  have hm' : (m:ℝ)<u+(m₀:ℝ)+1 := by
    dsimp [m]
    push_cast
    linarith [Nat.ceil_lt_add_one u₀]
  have e : t^(2*u) = δ := by
    rw [rpow_def_of_pos ht]
    have he : log t * (2*u) = log δ := by
      dsimp [u,loss]
      field_simp [ne_of_lt (log_neg ht h₁)]
    rw [he,exp_log hδ]
  have hpow : t^(2*m) ≤ δ := by
    rw [←rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, ←e]
    apply rpow_le_rpow_of_exponent_ge ht h₁.le
    linarith
  apply (div_le_iff₀ (denominator_pos hδ hδ₁)).mpr
  calc
    a ≤ 2*(m:ℝ)*δ + c*t^(2*m) + D*δ := moments m (Nat.le_add_right _ _)
    _ ≤ 2*(u+(m₀:ℝ)+1)*δ + c*δ + D*δ := by
      have he : (2:ℝ)*(m:ℝ) ≤ 2*(u+(m₀:ℝ)+1) := by linarith
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right he hδ.le)
        (mul_le_mul_of_nonneg_left hpow hc)) le_rfl
    _ = (rate t + (2*(m₀:ℝ)+2+c+D)/loss δ)*(δ*loss δ) := by
      dsimp [rate,u]
      field_simp [tL.ne',δL.ne']
      ring

/-- Isolate the leading coefficient of the lower spectrum estimate.
The amplitude of the binomial family and the volume of the small balls
change only the term of order 1/log(1/δ). -/
theorem lower_normalized {a t δ b D : ℝ} (ht : 0<t) (h₁ : t<1)
    (hδ : 0<δ) (hδ₁ : δ<1) (hb : 0<b)
    (h : (δ/loss t)*log (b*loss t/δ) - D*δ ≤ a) :
    rate t + (rate t*log (b*loss t)-D)/loss δ ≤ a/(δ*loss δ) := by
  have tL := loss_pos ht h₁
  have δL := loss_pos hδ hδ₁
  apply (le_div_iff₀ (denominator_pos hδ hδ₁)).mpr
  convert h using 1
  rw [log_div (mul_ne_zero hb.ne' tL.ne') hδ.ne']
  have hlog : log δ = -loss δ := by simp [loss]
  rw [hlog]
  dsimp [rate]
  field_simp [tL.ne',δL.ne']
  ring

lemma continuousAt_rate {θ : ℝ} (hθ : 0<θ) (h₁ : θ<1) : ContinuousAt rate θ := by
  unfold rate loss
  exact (continuousAt_log hθ.ne').neg.inv₀ (loss_pos hθ h₁).ne'

lemma inv_loss_tends_zero : Tendsto (fun δ => rate δ) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto loss (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  exact tendsto_inv_atTop_zero.comp h

private lemma small_thresholds : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ ∧ δ<1 :=
  (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ from self_mem_nhdsWithin).and
    ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)

private lemma leftChoices {θ : ℝ} (hθ : 0<θ) :
    ∀ᶠ t : ℝ in 𝓝[<] θ, 0<t ∧ t<θ :=
  ((lt_mem_nhds hθ : Ioi (0:ℝ)∈𝓝 θ).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t : ℝ in 𝓝[<] θ, t<θ from self_mem_nhdsWithin)

private lemma rightChoices {θ : ℝ} (h₁ : θ<1) :
    ∀ᶠ t : ℝ in 𝓝[>] θ, θ<t ∧ t<1 :=
    (show ∀ᶠ t : ℝ in 𝓝[>] θ, θ<t from self_mem_nhdsWithin).and
    ((gt_mem_nhds h₁ : Iio (1:ℝ)∈𝓝 θ).filter_mono nhdsWithin_le_nhds)

/-- The exact leading spectrum coefficient, from the two exponent bounds in
the paper. The inputs can be either liminf or limsup exponents, for volume
or for unit covers. In the Rajchman case the lower bound is simply zero. -/
theorem spectrum_rate_of_bounds (a : ℝ → ℝ) {θ : ℝ} (hθ : 0≤θ) (h₁ : θ<1)
    (nonnegA : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0≤a δ)
    (up : ∀ t : ℝ, θ<t → t<1 → ∃ (C D : ℝ) (m₀ : ℕ), 0≤C ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ m : ℕ, m₀≤m →
        a δ ≤ 2*(m:ℝ)*δ + C*t^(2*m) + D*δ)
    (down : ∀ t : ℝ, 0<t → t<θ → ∃ b D : ℝ, 0<b ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, (δ/loss t)*log (b*loss t/δ) - D*δ ≤ a δ) :
    Tendsto (fun δ => a δ/(δ*loss δ)) (𝓝[>] 0) (𝓝 (rate θ)) := by
  have right {b : ℝ} (hb : rate θ < b) :
      ∃ t, θ<t ∧ t<1 ∧ rate t<b := by
    have hl : Tendsto rate (𝓝[>] θ) (𝓝 (rate θ)) := by
      rcases eq_or_lt_of_le hθ with h|h
      · subst θ
        rw [show rate 0=0 by simp [rate,loss]]
        exact inv_loss_tends_zero
      · exact (continuousAt_rate h h₁).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht,htr⟩ := ((rightChoices h₁).and (hl.eventually_lt_const hb)).exists
    exact ⟨t,ht.1,ht.2,htr⟩
  apply tendsto_order.2
  refine ⟨?_,?_⟩
  · intro b hb
    rcases eq_or_lt_of_le hθ with he|hp
    · have h'b : b<0 := by simpa [←he,rate,loss] using hb
      filter_upwards [nonnegA,small_thresholds] with δ hA hdelta
      exact h'b.trans_le (div_nonneg hA (denominator_pos hdelta.1 hdelta.2).le)
    · have h : Tendsto rate (𝓝[<] θ) (𝓝 (rate θ)) :=
        (continuousAt_rate hp h₁).tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨t,ht,htr⟩ := ((leftChoices hp).and (h.eventually_const_lt hb)).exists
      obtain ⟨c,D,hc,H⟩ := down t ht.1 ht.2
      have lowerC : Tendsto (fun δ => rate t + (rate t*log (c*loss t)-D)/loss δ)
          (𝓝[>] (0:ℝ)) (𝓝 (rate t)) := by
        simpa only [rate,div_eq_mul_inv,mul_zero,add_zero] using
          (inv_loss_tends_zero.const_mul (rate t*log (c*loss t)-D)).const_add (rate t)
      filter_upwards [small_thresholds,H,lowerC.eventually_const_lt htr] with δ hδ ha he
      exact he.trans_le (lower_normalized ht.1 (ht.2.trans h₁) hδ.1 hδ.2 hc ha)
  · intro b hb
    obtain ⟨t,ht,h't,hb'⟩ := right hb
    obtain ⟨C,D,m₀,hC,H⟩ := up t ht h't
    have upperC : Tendsto (fun δ => rate t+(2*(m₀:ℝ)+2+C+D)/loss δ) (𝓝[>] (0:ℝ)) (𝓝 (rate t)) := by
      simpa only [rate,div_eq_mul_inv,mul_zero,add_zero] using
        (inv_loss_tends_zero.const_mul (2*(m₀:ℝ)+2+C+D)).const_add (rate t)
    filter_upwards [small_thresholds,H,upperC.eventually_lt_const hb'] with δ hδ hA h
    exact (moment_optimized (hθ.trans_lt ht) h't hδ.1 hδ.2 hC m₀ hA).trans_lt h

private lemma inv_nat_tends_zero : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma nth_root_const {c : ℝ} (hc : 0<c) :
    Tendsto (fun n : ℕ => c^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.rpow inv_nat_tends_zero (Or.inl hc.ne')

private lemma nth_root_nat : Tendsto (fun n : ℕ => (n:ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero
  have he := (continuous_exp.continuousAt (x:=0)).tendsto.comp (h.comp tendsto_natCast_atTop_atTop)
  rw [exp_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change exp (log n / n) = (n:ℝ)^((n:ℝ)⁻¹)
  rw [rpow_def_of_pos (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega)), div_eq_mul_inv]

private lemma pow_nth_root {t : ℝ} (ht : 0≤t) (k n : ℕ) (hn : n≠0) :
    (t^(k*n))^((n:ℝ)⁻¹) = t^k := by
  rw [pow_mul,←rpow_natCast,←rpow_mul (pow_nonneg ht _),
    mul_inv_cancel₀ (by exact_mod_cast hn),rpow_one]

private lemma upper_nth_limit {c t : ℝ} (hc : 0<c) (ht : 0<t) (k : ℕ) :
    Tendsto (fun n : ℕ => (c*t^(k*n))^((n:ℝ)⁻¹)) atTop (𝓝 (t^k)) := by
  have lim := (nth_root_const hc).mul (tendsto_const_nhds (x:=t^k) (f:=atTop (α:=ℕ)))
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [mul_rpow hc.le (pow_nonneg ht.le _),pow_nth_root ht.le k n (by omega)]

private lemma lower_nth_limit {c t : ℝ} (hc : 0<c) (ht : 0<t) (k : ℕ) :
    Tendsto (fun n : ℕ => (c*t^(k*n)/(n:ℝ))^((n:ℝ)⁻¹)) atTop (𝓝 (t^k)) := by
  have lim := (upper_nth_limit hc ht k).div nth_root_nat (one_ne_zero : (1:ℝ)≠0)
  rw [div_one] at lim
  apply lim.congr'
  exact Eventually.of_forall (fun n => (div_rpow (mul_nonneg hc.le (pow_nonneg ht.le _))
    (Nat.cast_nonneg n) ((n:ℝ)⁻¹)).symm)

/-- Obtain the sharp nth-root deficit rate even when the lower bound loses
a factor of n. For the finite-order and largest-cell results in the paper,
take k=2 and k=1 respectively. -/
theorem nth_deficit_rate_of_bounds (a : ℕ → ℝ) {θ : ℝ} (hθ : 0≤θ) (h₁ : θ<1)
    {k : ℕ} (hk : k≠0)
    (nonnegA : ∀ᶠ n in atTop, 0≤a n)
    (up : ∀ t : ℝ, θ<t → t<1 → ∃ C : ℝ, 0<C ∧
      ∀ᶠ n in atTop, a n≤ C*t^(k*n))
    (down : 0<θ → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c*θ^(k*n)/(n:ℝ)≤a n) :
    Tendsto (fun n : ℕ => a n^((n:ℝ)⁻¹)) atTop (𝓝 (θ^k)) := by
  apply tendsto_order.2
  refine ⟨?_,?_⟩
  · intro b hb
    rcases eq_or_lt_of_le hθ with he|ht
    · have h'b : b<0 := by simpa [←he,zero_pow hk] using hb
      filter_upwards [nonnegA] with n hA
      exact h'b.trans_le (rpow_nonneg hA _)
    · obtain ⟨c,hc,hd⟩ := down ht
      have hl := (lower_nth_limit hc ht k).eventually_const_lt hb
      filter_upwards [hl,hd] with n hq ha
      exact hq.trans_le (rpow_le_rpow (div_nonneg (mul_nonneg hc.le (pow_nonneg hθ _))
        (Nat.cast_nonneg n)) ha (inv_nonneg.mpr (Nat.cast_nonneg n)))
  · intro b hb
    have hu : Tendsto (fun x : ℝ => x^k) (𝓝[>] θ) (𝓝 (θ^k)) :=
      (continuousAt_id.pow k).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht,htb⟩ := ((rightChoices h₁).and (hu.eventually_lt_const hb)).exists
    obtain ⟨C,hC,h⟩ := up t ht.1 ht.2
    have ht₀ := hθ.trans_lt ht.1
    have hz := (upper_nth_limit hC ht₀ k).eventually_lt_const htb
    filter_upwards [h,hz,nonnegA] with n hu hu' ha
    exact (rpow_le_rpow ha hu (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_lt hu'

end PeakFlat.Rates
