import PeakCoeff.Digits.UnitShell

/-! A compactness argument gives the exact limsup at infinity, with no
equidistribution hypothesis. It also produces uniform gaps on closed
parts of the fundamental shell missing the extremal orbit. -/

noncomputable section
namespace PeakDigits.Law
open MeasureTheory PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate Set Filter Topology

variable {s : ℕ} {p : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s p ν)
include H

theorem uniform_drop {K : Set ℝ} (hK : IsCompact K) {t : ℝ}
    (ht : ∀ x∈K, ∃ n : ℕ, ‖fourier ν ((s:ℝ)^n*x)‖<t) :
    ∃ N : ℕ, ∀ n≥N, ∀ x∈K, ‖fourier ν ((s:ℝ)^n*x)‖<t := by
  let U := fun n : ℕ => {x : ℝ | ‖fourier ν ((s:ℝ)^n*x)‖<t}
  have ho (n : ℕ) : IsOpen (U n) := isOpen_lt
    ((fourier_continuous ν).comp (continuous_const.mul continuous_id)).norm continuous_const
  have hm : Monotone U := by
    intro n m hnm x hx
    exact (H.antitone_orbit x hnm).trans_lt hx
  have hs : K ⊆ ⋃ n,U n := fun x hx => mem_iUnion.mpr (ht x hx)
  obtain ⟨N,hN⟩ := hK.elim_directed_cover U ho hs hm.directed_le
  exact ⟨N, fun _ hn _ hx => hm hn (hN hx)⟩

theorem shell_gap {a : ℝ} (ha : 1/(s:ℝ)<a) (ha' : a<1)
    {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Icc a ((s:ℝ)*a)) (h1 : 1∉K) :
    ∃ t : ℝ, t<‖fourier ν 1‖ ∧ ∃ N : ℕ, ∀ n≥N, ∀ x∈K, ‖fourier ν ((s:ℝ)^n*x)‖≤t := by
  obtain ⟨N,hN⟩ := H.uniform_drop hK (t:=‖fourier ν 1‖) (by
    intro x hx
    by_contra! h
    exact h1 (((H.shell_pos ha ha' (hs hx)).mp h) ▸ hx))
  rcases K.eq_empty_or_nonempty with he|hne
  · exact ⟨0,H.height_pos,0,by simp [he]⟩
  have hc : Continuous (fun x : ℝ => ‖fourier ν ((s:ℝ)^N*x)‖) :=
    ((fourier_continuous ν).comp (continuous_const.mul continuous_id)).norm
  obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn hne hc.continuousOn
  exact ⟨_,hN N le_rfl x hx,N,fun n hn y hy => (H.antitone_orbit y hn).trans (hm hy)⟩

theorem tail {t : ℝ} (ht : ‖fourier ν 1‖<t) :
    ∀ᶠ x in infinity ℝ, ‖fourier ν x‖<t := by
  have hs := H.pos
  have ha : 1/(s:ℝ)<1/2 := by
    simpa only [zero_add,pow_one] using (lt_of_le_of_lt (le_abs_self _) (H.inverse_small 0))
  have ha' : (1:ℝ)/2<1 := by norm_num
  obtain ⟨N,hN⟩ := H.uniform_drop (isCompact_Icc (a:=(1:ℝ)/2) (b:=(s:ℝ)*(1/2))) (t:=t)
    (by
      intro x hx
      by_contra! h
      have he := (H.shell_pos ha ha' hx).mp (fun n => ht.le.trans (h n))
      subst x
      exact ht.not_ge (by simpa using h 0))
  apply eventually_comap.mpr
  filter_upwards [eventually_ge_atTop ((s:ℝ)^N*(1/2))] with r hr x hx
  rw [←hx,Real.norm_eq_abs] at hr
  have hq := (le_div_iff₀ (by norm_num : (0:ℝ)<1/2)).2 hr
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    ((one_le_pow₀ H.large.le (n:=N)).trans hq) H.large
  have hNn : N ≤ n := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ H.large).1 (hq.trans_lt hn'))
  have hm : |x|/(s:ℝ)^n ∈ Icc (1/2) ((s:ℝ)*(1/2)) := by
    constructor
    · rw [le_div_iff₀' (by positivity : 0<(s:ℝ)^n)]
      exact (le_div_iff₀ (by norm_num : (0:ℝ)<1/2)).1 hn
    · rw [div_le_iff₀' (by positivity : 0<(s:ℝ)^n),←mul_assoc,←pow_succ]
      exact ((div_lt_iff₀ (by norm_num : (0:ℝ)<1/2)).1 hn').le
  have hfinal := hN n hNn _ hm
  rw [mul_div_cancel₀ _ (by positivity : (s:ℝ)^n≠0),modulus_abs] at hfinal
  exact hfinal

theorem height : peakHeight ν=‖fourier ν 1‖ := by
  apply le_antisymm
  · apply le_of_forall_gt
    intro t ht
    obtain ⟨r,h1,h2⟩ := exists_between ht
    exact lt_of_le_of_lt (limsup_le_of_le (isCoboundedUnder_le_of_le _ fun _ => norm_nonneg _)
      ((H.tail h1).mono fun _ he => he.le)) h2
  · apply le_limsup_of_frequently_le _
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (fourier_norm_le_one ν)))
    have hm : Tendsto (fun n : ℕ => (s:ℝ)^n) atTop (infinity ℝ) := by
      rw [infinity,tendsto_comap_iff]
      simpa only [Function.comp_def,Real.norm_eq_abs,abs_pow,abs_of_pos H.pos] using
          tendsto_pow_atTop_atTop_of_one_lt H.large
    exact hm.frequently (Eventually.frequently (Eventually.of_forall
      (fun n => le_of_eq (congrArg norm (H.at_powers n).symm))))

end PeakDigits.Law
