import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Once finite-grid information converges to the exact stopped-prefix
information, scale-independent increment error and additive exact
information identify the slope and give the upper entropy increment.
The proof needs no differentiability of the entropy in time. -/
noncomputable section
namespace MultiplicativeConvolutions.EntropyInformationRateTelescoping

open Filter Topology

theorem asymptotic_increment_lower (G : ℝ→ℝ) (D k : ℝ)
    (hG : Tendsto (fun t : ℝ=>G t/t) atTop (𝓝 D))
    (b : ℝ) (hb : 0<b)
    (hInc : ∀ᶠ t in atTop,k≤G (t+b)-G t) : k≤b*D := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hInc
  obtain ⟨N,hN⟩ := exists_nat_gt (T/b)
  have hN' : T≤(N:ℝ)*b := ((div_lt_iff₀ hb).mp hN).le
  have hIter (n : ℕ) : G ((N:ℝ)*b)+(n:ℝ)*k≤G (((N+n:ℕ):ℝ)*b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlast : T≤((N+n:ℕ):ℝ)*b :=
        hN'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right N n) hb.le)
      have h := hT (((N+n:ℕ):ℝ)*b) hlast
      push_cast at ih h ⊢
      rw [show ((N:ℝ)+((n:ℝ)+1))*b=((N:ℝ)+(n:ℝ))*b+b by ring]
      nlinarith only [ih,h]
  let t (n : ℕ) : ℝ := ((N+n:ℕ):ℝ)*b
  have ht : Tendsto t atTop atTop := by
    change Tendsto (fun n : ℕ=>((N+n:ℕ):ℝ)*b) atTop atTop
    simp only [Nat.cast_add]
    exact (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_mul_const hb
  have hNdiv : Tendsto (fun n : ℕ=>(N:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ=>t n/(n:ℝ)) atTop (𝓝 b) := by
    have h1 : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (h1.add hNdiv).mul_const b
    simp only [add_zero,one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (1+(N:ℝ)/(n:ℝ))*b=((N+n:ℕ):ℝ)*b/(n:ℝ)
    rw [Nat.cast_add]
    field_simp
    ring
  have hrhs : Tendsto (fun n : ℕ=>G (t n)/(n:ℝ)) atTop (𝓝 (D*b)) := by
    refine ((hG.comp ht).mul hr).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hpos : (0:ℝ)<((N+n:ℕ):ℝ) := by exact_mod_cast (by omega : 0<N+n)
    have ht₀ : t n≠0 := (mul_pos hpos hb).ne'
    change G (t n)/(t n)*(t n/(n:ℝ))=_
    field_simp
  have hlhs : Tendsto (fun n : ℕ=>G ((N:ℝ)*b)/(n:ℝ)+k) atTop (𝓝 k) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ=>k) atTop (𝓝 k)))
  have h : k≤D*b := le_of_tendsto_of_tendsto hlhs hrhs (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have H := div_le_div_of_nonneg_right (hIter n) (show 0≤(n:ℝ) by positivity)
    rwa [add_div,mul_comm (n:ℝ),mul_div_cancel_right₀ _ hn'] at H)
  rwa [mul_comm] at h

theorem asymptotic_increment_upper (G : ℝ→ℝ) (D k : ℝ)
    (hG : Tendsto (fun t : ℝ=>G t/t) atTop (𝓝 D))
    (b : ℝ) (hb : 0<b)
    (hInc : ∀ᶠ t in atTop,G (t+b)-G t≤k) : b*D≤k := by
  have h := asymptotic_increment_lower (fun t=>-G t) (-D) (-k)
    (by simpa only [neg_div] using hG.neg) b hb (hInc.mono fun _ h=>by linarith only [h])
  linarith only [h]

theorem exact_information_slope (G J : ℝ→ℝ) (F : ℝ→ℝ→ℝ) (D K : ℝ)
    (hG : Tendsto (fun t : ℝ=>G t/t) atTop (𝓝 D))
    (hJ : ∀ t u,0≤t→0≤u→J (t+u)=J t+J u)
    (hF : ∀ u≥0,Tendsto (fun t=>F t u) atTop (𝓝 (J u)))
    (hErr : ∀ t u,0≤t→0≤u→|G (t+u)-G t-F t u|≤K) :
    ∀ u≥0,J u=u*D := by
  have hClose (u : ℝ) (hu : 0<u) : |J u-u*D|≤K := by
    have hδ (d : ℝ) (hd : 0<d) : J u-K-d≤u*D ∧ u*D≤J u+K+d := by
      have hNear := (tendsto_order.1 (hF u hu.le))
      have he₁ := hNear.1 (J u-d) (by linarith)
      have he₂ := hNear.2 (J u+d) (by linarith)
      refine ⟨asymptotic_increment_lower G D _ hG u hu ?_,
        asymptotic_increment_upper G D _ hG u hu ?_⟩
      · filter_upwards [he₁,eventually_ge_atTop (0:ℝ)] with t h ht
        linarith only [h,(abs_le.mp (hErr t u ht hu.le)).1]
      · filter_upwards [he₂,eventually_ge_atTop (0:ℝ)] with t h ht
        linarith only [h,(abs_le.mp (hErr t u ht hu.le)).2]
    apply abs_le.mpr
    constructor <;> by_contra! h
    · have H := (hδ ((u*D-K-J u)/2) (by linarith)).2
      linarith only [H,h]
    · have H := (hδ ((J u-u*D-K)/2) (by linarith)).1
      linarith only [H,h]
  intro u hu
  rcases hu.eq_or_lt with h|h
  · have hj0 := hJ 0 0 le_rfl le_rfl
    rw [←h,zero_mul]
    simp only [zero_add] at hj0
    linarith only [hj0]
  have hn (n : ℕ) : J ((n:ℝ)*u)=(n:ℝ)*J u := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul]
      have h0 := hJ 0 0 le_rfl le_rfl
      simp only [zero_add] at h0
      linarith only [h0]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hJ _ _ (by positivity) hu,ih,add_mul,one_mul]
  by_contra hBad
  have hpos : 0 < |J u-u*D| := abs_pos.mpr (sub_ne_zero.mpr hBad)
  obtain ⟨n,hn'⟩ := exists_nat_gt (max 1 (K/|J u-u*D|))
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hn')
  have h' := hClose ((n:ℝ)*u) (mul_pos hn₀ h)
  rw [hn,show (n:ℝ)*J u - (n:ℝ)*u*D = (n:ℝ)*(J u-u*D) by ring,abs_mul,abs_of_pos hn₀] at h'
  exact (not_lt_of_ge h') ((div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hn'))

theorem steady_entropy_upper_increment (G J : ℝ→ℝ) (F : ℝ→ℝ→ℝ) (D K : ℝ)
    (hG : Tendsto (fun t : ℝ=>G t/t) atTop (𝓝 D))
    (hJ : ∀ t u,0≤t→0≤u→J (t+u)=J t+J u)
    (hF : ∀ u≥0,Tendsto (fun t=>F t u) atTop (𝓝 (J u)))
    (hErr : ∀ t u,0≤t→0≤u→|G (t+u)-G t-F t u|≤K)
    (hDPI : ∀ t u,0≤t→0≤u→F t u≤J u) :
    ∀ t u,0≤t→0≤u→G (t+u)-G t≤u*D+K := by
  intro t u ht hu
  have H := exact_information_slope G J F D K hG hJ hF hErr u hu
  linarith only [(abs_le.mp (hErr t u ht hu)).2,hDPI t u ht hu,H]

end MultiplicativeConvolutions.EntropyInformationRateTelescoping
