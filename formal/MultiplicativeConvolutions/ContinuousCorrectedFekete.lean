import MultiplicativeConvolutions.EntropyFeketeRate
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic

/-! Extend the corrected Fekete rate from integer blocks to arbitrary
real depths; quasi-superadditivity and nonnegative short remainders
bound each real depth between its two adjacent integer depths. -/
noncomputable section
namespace MultiplicativeConvolutions.ContinuousCorrectedFekete
open Filter Topology
open MultiplicativeConvolutions.EntropyFeketeRate

theorem corrected_entropy_rate_positive (g : ℕ→ℝ) (C U : ℝ) (hC : 0≤C)
    (hs : ∀ m n,g m+g n-C≤g (m+n)) (hb : ∀ n : ℕ,0<n→g n≤U*n+C) :
    ∃ D : ℝ, Tendsto (fun n : ℕ=>g n/(n:ℝ)) atTop (𝓝 D) ∧
      (∀ n : ℕ,0<n→(g n-C)/(n:ℝ)≤D) ∧
      ∀ u : ℝ,u<D→∃ n : ℕ,0<n ∧ u<(g n-C)/(n:ℝ) := by
  let g' (n : ℕ) := if n=0 then 0 else g n
  have hS (m n : ℕ) : g' m+g' n-C≤g' (m+n) := by
    rcases Nat.eq_zero_or_pos m with hm|hm
    · subst m
      simpa only [g',if_pos rfl,zero_add,sub_le_self_iff] using hC
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst n
      rw [show g' 0=0 by simp [g'],add_zero,Nat.add_zero]
      exact sub_le_self _ hC
    simpa only [g',if_neg hm.ne',if_neg hn.ne',if_neg (by omega : m+n≠0)] using hs m n
  have hB (n : ℕ) : g' n≤U*n+C := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simpa only [g',if_pos rfl,Nat.cast_zero,mul_zero,zero_add] using hC
    · simpa only [g',if_neg hn.ne'] using hb n hn
  obtain ⟨D,hD,h1,h2⟩ := corrected_entropy_rate g' C U hS hB
  refine ⟨D,hD.congr' ?_,fun n hn=>?_,fun u hu=>?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [g',if_neg (Nat.ne_of_gt hn)]
  · simpa only [g',if_neg hn.ne'] using h1 n hn
  · obtain ⟨n,hn,h⟩ := h2 u hu
    exact ⟨n,hn,by simpa only [g',if_neg hn.ne'] using h⟩

theorem real_rate_from_integer_limits (G : ℝ→ℝ) (C D : ℝ)
    (hn : ∀ t≥0,0≤G t) (hs : ∀ t u,0≤t→0≤u→G t+G u-C≤G (t+u))
    (hint : Tendsto (fun n : ℕ=>G n/(n:ℝ)) atTop (𝓝 D)) :
    Tendsto (fun t : ℝ=>G t/t) atTop (𝓝 D) := by
  have hFloor : Tendsto (fun t : ℝ=>⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hCeil : Tendsto (fun t : ℝ=>⌈t⌉₊) atTop atTop := tendsto_nat_ceil_atTop
  have hSmall : Tendsto (fun t : ℝ=>1/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hRatioF : Tendsto (fun t : ℝ=>(⌊t⌋₊:ℝ)/t) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun t : ℝ=>1-1/t) (h:=fun _=>1)
      (by simpa using tendsto_const_nhds.sub hSmall) tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (le_div_iff₀ ht).mpr (by
        rw [sub_mul,one_mul,div_mul_cancel₀ _ ht.ne']
        have h := Nat.lt_floor_add_one t
        linarith)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (div_le_iff₀ ht).mpr (by simpa only [one_mul] using Nat.floor_le ht.le)
  have hRatioC : Tendsto (fun t : ℝ=>(⌈t⌉₊:ℝ)/t) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _=>1) (h:=fun t : ℝ=>1+1/t)
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add hSmall)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (le_div_iff₀ ht).mpr (by simpa only [one_mul] using Nat.le_ceil t)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (div_le_iff₀ ht).mpr (by
        rw [add_mul,one_mul,div_mul_cancel₀ _ ht.ne']
        exact (Nat.ceil_lt_add_one ht.le).le)
  have hE : Tendsto (fun t : ℝ=>C/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hFL : Tendsto (fun t : ℝ=>(G ⌊t⌋₊-C)/t) atTop (𝓝 D) := by
    have h := ((hint.comp hFloor).mul hRatioF).sub hE
    simp only [mul_one,sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    have hN : (⌊t⌋₊:ℝ)≠0 := by
      have : 1≤⌊t⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast ht.le)
      exact_mod_cast (by omega : ⌊t⌋₊≠0)
    change (G ⌊t⌋₊/(⌊t⌋₊:ℝ))*((⌊t⌋₊:ℝ)/t)-C/t=_
    field_simp
  have hCL : Tendsto (fun t : ℝ=>(G ⌈t⌉₊+C)/t) atTop (𝓝 D) := by
    have h := ((hint.comp hCeil).mul hRatioC).add hE
    simp only [mul_one,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hN : (⌈t⌉₊:ℝ)≠0 := (ht.trans_le (Nat.le_ceil t)).ne'
    change (G ⌈t⌉₊/(⌈t⌉₊:ℝ))*((⌈t⌉₊:ℝ)/t)+C/t=_
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hFL hCL
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    apply div_le_div_of_nonneg_right _ ht.le
    have hδ : 0≤t-(⌊t⌋₊:ℝ) := sub_nonneg.mpr (Nat.floor_le ht.le)
    have h := hs (⌊t⌋₊:ℝ) (t-(⌊t⌋₊:ℝ)) (by positivity) hδ
    rw [add_sub_cancel] at h
    linarith only [h,hn _ hδ]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    apply div_le_div_of_nonneg_right _ ht.le
    have hδ : 0≤(⌈t⌉₊:ℝ)-t := sub_nonneg.mpr (Nat.le_ceil t)
    have h := hs t ((⌈t⌉₊:ℝ)-t) ht.le hδ
    rw [add_sub_cancel] at h
    linarith only [h,hn _ hδ]

end MultiplicativeConvolutions.ContinuousCorrectedFekete
