import MultiplicativeConvolutions.SingleArmSparseExceptional

/-! The exceptional-set estimate (Lemma 5.1) for a single actual sparse arm,
including the probability exponent and the exact R^gamma covering count. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace MultiplicativeConvolutions.SparseExceptionalLemma
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.SparseCalendarGroups
open MultiplicativeConvolutions.EmptyGroupConcentration
open MultiplicativeConvolutions.OriginalCalendarEmptyGroups
open MultiplicativeConvolutions.OrderedSparseRepresentatives
open MultiplicativeConvolutions.SparseAsymptoticBudget
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.SingleArmSparseExceptional

theorem measurableSet_empty_calendar {r : ℕ} (active : Set (Fin r))
    (m n : ℕ) (u : ℝ) :
    MeasurableSet {x : ℕ→Fin r | u≤((emptyGroups (fun i=>x i∈active) m n).card:ℝ)} := by
  let H (x : ℕ→Fin r) (g : Fin n) (j : Fin m) := x (g.1*m+j.1)
  have hMeas : Measurable H := measurable_pi_lambda _ fun _=>
    measurable_pi_lambda _ fun _=>measurable_pi_apply _
  let f (x : Fin n→Fin m→Fin r) := markerCount (fun i=>emptyMarker activeᶜ m (x i))
  have hf : Measurable f := measurable_of_countable f
  have hEq : {x : ℕ→Fin r | u≤((emptyGroups (fun i=>x i∈active) m n).card:ℝ)} = (f ∘ H) ⁻¹' Ici u := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Function.comp_apply,Set.mem_Ici,f,H,
      empty_marker_count_original]
  rw [hEq]
  exact (hf.comp hMeas) measurableSet_Ici

theorem sparse_exceptional_single_arm {r : ℕ}
    (μ : Measure (Fin r)) [IsProbabilityMeasure μ]
    (s : Fin r→ℝ) (hs : ∀ j,0 < |s j|)
    {a b : ℝ} (ha : 0<a) (hA : ∀ j,a≤clockDuration s j)
    (hb : 0≤b) (hB : ∀ j,clockDuration s j≤b)
    (active : Set (Fin r)) (hi : μ.real activeᶜ<1)
    {Δ γ : ℝ} (hΔ : Δ≠0) (hγ : 0<γ) (A : ℝ) :
    ∃ δ c R₀ : ℝ,0<δ ∧ 0<c ∧ 1≤R₀ ∧ ∀ R≥R₀,
      ∃ E : Set (ℕ→Fin r), MeasurableSet E ∧ (law μ).real E≤R^(-c) ∧
        ∀ x∉E, ∃ starts : Finset ℝ,(starts.card:ℝ)≤R^γ ∧
          ∀ ξ, |ξ|≤A*R →
            R^(-δ)<‖infiniteFourier (sparseWeights s x Δ {i | x i∈active}) ξ‖ →
            ∃ y∈starts,ξ∈Set.Icc y (y+1) := by
  obtain ⟨θ,τ,hθ0,hθ1,hτ0,hτ1,hRate⟩ := choose_small_cover_rate
    ha (show 0≤2*b by positivity) (Real.log_nonneg (show (1:ℝ)≤6 by norm_num)) (half_pos hγ)
  let κ := τ/4
  have hκ : 0<κ := by dsimp [κ]; positivity
  obtain ⟨m,hm,hmProb⟩ := small_group_empty_probability μ activeᶜ hi hκ
  obtain ⟨δ,C,hδ,hC,hMain⟩ := sparse_cover_at_good_calendar s hs ha hA hb hB active
    (A:=A) hΔ hθ0 hθ1 hτ0 hτ1 hRate hm
  let a' := (m:ℝ)*a
  have hm0 : 0<(m:ℝ) := by exact_mod_cast hm
  have ha' : 0<a' := mul_pos hm0 ha
  let c := κ/(2*a')
  have hc : 0<c := by dsimp [c]; positivity
  let R₀ := max (Real.exp (16*a')) (Real.exp (Real.log C/(γ/2)))
  have hR₀ : 1≤R₀ := (Real.one_le_exp (by positivity : 0≤16*a')).trans (le_max_left _ _)
  refine ⟨δ,c,R₀,hδ,hc,hR₀,?_⟩
  intro R hR
  have hR1 := hR₀.trans hR
  have hRPos : 0<R := zero_lt_one.trans_le hR1
  let n := ⌈Real.log R/a'⌉₊
  have hBig : 16*a'≤Real.log R := by
    have H := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hR)
    rw [Real.log_exp] at H
    exact H
  have hn16 : 16≤n := by
    have H : 16≤Real.log R/a' := (le_div_iff₀ ha').mpr hBig
    exact_mod_cast H.trans (Nat.le_ceil (Real.log R/a'))
  have hnA : Real.log R≤(n:ℝ)*a' := (div_le_iff₀ ha').mp (Nat.le_ceil _)
  have hCR : C≤R^(γ/2:ℝ) := by
    have H := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hR)
    rw [Real.log_exp] at H
    rw [Real.rpow_def_of_pos hRPos,←Real.exp_log hC]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ (half_pos hγ)).mp H)
  let E := {x : ℕ→Fin r | κ*(n:ℝ)≤((emptyGroups (fun i=>x i∈active) m n).card:ℝ)}
  refine ⟨E,measurableSet_empty_calendar active m n _,?_ ,?_⟩
  · refine (original_calendar_empty_bound μ active m n hmProb).trans ?_
    rw [Real.rpow_def_of_pos hRPos]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hnA hc.le
    have HE : (n:ℝ)*a'*c=κ*(n:ℝ)/2 := by dsimp [c]; field_simp
    rw [HE] at H
    linarith only [H]
  · intro x hx
    have hx0 : ((emptyGroups (fun i=>x i∈active) m n).card:ℝ)<κ*(n:ℝ) := lt_of_not_ge hx
    obtain ⟨starts,hS,hCover⟩ := hMain x R hR1 hn16 hx0
    refine ⟨starts,hS.trans ?_,hCover⟩
    calc
      C*R^(γ/2:ℝ) ≤ R^(γ/2:ℝ)*R^(γ/2:ℝ) := mul_le_mul_of_nonneg_right hCR (by positivity)
      _ = R^γ := by rw [←Real.rpow_add hRPos]; congr 1; ring

end MultiplicativeConvolutions.SparseExceptionalLemma
