import MultiplicativeConvolutions.EntropyInformationRateTelescoping
import Mathlib.Algebra.Order.Floor.Ring

/-! Identify the slope from convergence only on a dyadic mesh. Fine
grids at arbitrary real depths need not be nested. Their upper bound
only requires data processing against the exact prefix information. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicLatticeEntropyUpper
open Filter Topology

theorem lattice_asymptotic_increment_lower (G : ℝ→ℝ) (D k δ : ℝ) (hδ : 0<δ)
    (hG : Tendsto (fun t=>G t/t) atTop (𝓝 D))
    (n : ℕ) (hn : 0<n)
    (hInc : ∀ᶠ m : ℤ in atTop,k≤G ((m+n:ℤ)*δ)-G ((m:ℝ)*δ)) :
    k≤(n:ℝ)*δ*D := by
  let F (t : ℝ) := G ((⌊t⌋:ℝ)*δ)
  have hI : Tendsto (fun t : ℝ=>(⌊t⌋:ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with t ht
    linarith only [ht,Int.lt_floor_add_one t]
  have hS : Tendsto (fun t : ℝ=>(⌊t⌋:ℝ)*δ) atTop atTop := hI.atTop_mul_const hδ
  have hRatio : Tendsto (fun t : ℝ=>(⌊t⌋:ℝ)/t) atTop (𝓝 1) := by
    have hL : Tendsto (fun t : ℝ=>1-1/t) atTop (𝓝 1) := by
      have h₁ : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hr : Tendsto (fun t : ℝ=>(1:ℝ)/t) atTop (𝓝 0) := h₁.div_atTop tendsto_id
      simpa only [sub_zero] using h₁.sub hr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [le_div_iff₀ ht,sub_mul,one_mul,div_mul_cancel₀ _ ht.ne']
      linarith only [Int.lt_floor_add_one t]
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [div_le_iff₀ ht,one_mul]
      exact Int.floor_le t
  have hFC : Tendsto (fun t=>F t/t) atTop (𝓝 (D*δ)) := by
    have hh := (hG.comp hS).mul (hRatio.mul_const δ)
    simp only [one_mul] at hh
    apply hh.congr'
    filter_upwards [hI.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with t ht hp
    change G ((⌊t⌋:ℝ)*δ)/((⌊t⌋:ℝ)*δ)*(((⌊t⌋:ℝ)/t)*δ)=G ((⌊t⌋:ℝ)*δ)/t
    field_simp [ht.ne',hδ.ne',hp.ne']
  have hFloor : Tendsto (fun t : ℝ=>⌊t⌋) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b:ℝ)] with t ht
    exact Int.le_floor.mpr ht
  have hl : ∀ᶠ t : ℝ in atTop,k≤F (t+(n:ℝ))-F t := by
    filter_upwards [hFloor.eventually hInc] with t ht
    change k≤G ((⌊t+(n:ℝ)⌋:ℝ)*δ)-G ((⌊t⌋:ℝ)*δ)
    simpa only [Int.floor_add_natCast] using ht
  have H := EntropyInformationRateTelescoping.asymptotic_increment_lower F (D*δ) k hFC
    (n:ℝ) (by exact_mod_cast hn) hl
  convert H using 1; ring

theorem lattice_exact_information_upper (G J : ℝ→ℝ) (K D δ : ℝ) (hδ : 0<δ)
    (hG : Tendsto (fun t=>G t/t) atTop (𝓝 D))
    (hJ : ∀ u v,0≤u→0≤v→J (u+v)=J u+J v)
    (hJ₀ : ∀ u≥0,0≤J u)
    (hApprox : ∀ n : ℕ,∀ ε>0,∀ᶠ m : ℤ in atTop,
      J ((n:ℝ)*δ)-K-ε≤G ((m+n:ℤ)*δ)-G ((m:ℝ)*δ)) :
    ∀ u≥0,J u≤u*D := by
  have hMul (n : ℕ) (u : ℝ) (hu : 0≤u) : J ((n:ℝ)*u)=(n:ℝ)*J u := by
    induction n with
    | zero =>
      have h := hJ 0 0 le_rfl le_rfl
      simp only [zero_add] at h
      simpa only [Nat.cast_zero,zero_mul] using (show J 0=0 by linarith only [h])
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hJ _ _ (mul_nonneg (by positivity) hu) hu,ih,add_mul,one_mul]
  have hMono {u v : ℝ} (hu : 0≤u) (huv : u≤v) : J u≤J v := by
    have h := hJ u (v-u) hu (sub_nonneg.mpr huv)
    rw [add_sub_cancel] at h
    linarith only [h,hJ₀ (v-u) (sub_nonneg.mpr huv)]
  have hδD : J δ≤δ*D := by
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((K+1)/(J δ-δ*D)))
    have hn₀ : 0<n := by
      exact_mod_cast zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
    have hL := lattice_asymptotic_increment_lower G D _ δ hδ hG n hn₀ (hApprox n 1 zero_lt_one)
    rw [hMul n δ hδ.le] at hL
    have hh := (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans_lt hn)
    nlinarith only [hL,hh]
  have hD : 0≤D := nonneg_of_mul_nonneg_right ((hJ₀ δ hδ.le).trans hδD) hδ
  intro u hu
  by_contra! hU
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (δ*D/(J u-u*D)))
  let m := ⌈(n:ℝ)*u/δ⌉₊
  have hle : (n:ℝ)*u≤(m:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hHi : (m:ℝ)*δ≤(n:ℝ)*u+δ := by
    have hh := Nat.ceil_lt_add_one (show 0≤(n:ℝ)*u/δ by positivity)
    change (m:ℝ)<(n:ℝ)*u/δ+1 at hh
    have e := mul_lt_mul_of_pos_right hh hδ
    rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul] at e
    exact e.le
  have h := hMono (mul_nonneg (by positivity) hu) hle
  rw [hMul n u hu,hMul m δ hδ.le] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hδD (by positivity : (0:ℝ)≤m))
  have h'' := (div_lt_iff₀ (sub_pos.mpr hU)).mp ((le_max_right _ _).trans_lt hn)
  nlinarith only [h',mul_le_mul_of_nonneg_right hHi hD,h'']

theorem dyadic_entropy_upper_increment (G J : ℝ→ℝ) (K D δ : ℝ) (hδ : 0<δ)
    (hG : Tendsto (fun t=>G t/t) atTop (𝓝 D))
    (hJ : ∀ u v,0≤u→0≤v→J (u+v)=J u+J v)
    (hJ₀ : ∀ u≥0,0≤J u)
    (hApprox : ∀ n : ℕ,∀ ε>0,∀ᶠ m : ℤ in atTop,
      J ((n:ℝ)*δ)-K-ε≤G ((m+n:ℤ)*δ)-G ((m:ℝ)*δ))
    (hUpper : ∀ t u,0≤t→0≤u→G (t+u)-G t≤J u+K) :
    ∀ t u,0≤t→0≤u→G (t+u)-G t≤u*D+K := by
  intro t u ht hu
  have h := lattice_exact_information_upper G J K D δ hδ hG hJ hJ₀ hApprox u hu
  linarith only [h,hUpper t u ht hu]

end MultiplicativeConvolutions.DyadicLatticeEntropyUpper
