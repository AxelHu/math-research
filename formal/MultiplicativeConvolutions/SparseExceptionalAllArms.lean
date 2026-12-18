import MultiplicativeConvolutions.SparseExceptionalLemma

/-! Simultaneous large-spectrum control on the actual product calendar:
the uniform exponents are the minima over the finitely many arms. -/
noncomputable section
namespace MultiplicativeConvolutions.SparseExceptionalAllArms
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.SparseExceptionalLemma

theorem sparse_exceptional_all_arms {I : Type*} [Fintype I] [Nonempty I] (r : I→ℕ)
    (μ : ∀ i, Measure (Fin (r i))) [∀ i,IsProbabilityMeasure (μ i)]
    (s : ∀ i,Fin (r i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a b : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hb : 0≤b) (hB : ∀ i j,clockDuration (s i) j≤b)
    (active : ∀ i,Set (Fin (r i))) (hi : ∀ i,(μ i).real (active i)ᶜ<1)
    (Δ : I→ℝ) (hΔ : ∀ i,Δ i≠0) {γ : ℝ} (hγ : 0<γ) (A : ℝ) :
    ∃ δ c R₀ : ℝ,0<δ ∧ 0<c ∧ 1≤R₀ ∧ ∀ R≥R₀,
      ∃ E : Set (∀ i,ℕ→Fin (r i)), MeasurableSet E ∧
        (Measure.pi (fun i=>law (μ i))).real E≤(Fintype.card I:ℝ)*R^(-c) ∧
        ∀ x∉E, ∀ i, ∃ starts : Finset ℝ,(starts.card:ℝ)≤R^γ ∧
          ∀ ξ, |ξ|≤A*R →
            R^(-δ)<‖infiniteFourier (sparseWeights (s i) (x i) (Δ i) {j | x i j∈active i}) ξ‖ →
            ∃ y∈starts,ξ∈Set.Icc y (y+1) := by
  classical
  have H (i : I) := sparse_exceptional_single_arm (μ i) (s i) (hs i) ha (hA i)
    hb (hB i) (active i) (hi i) (hΔ i) hγ A
  choose d c R' hd hc hR h using H
  have hu : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  let d₀ := Finset.univ.inf' hu d
  let c₀ := Finset.univ.inf' hu c
  let R₀ := Finset.univ.sup' hu R'
  have hd0 : 0<d₀ := (Finset.lt_inf'_iff _).mpr (fun i _=>hd i)
  have hc0 : 0<c₀ := (Finset.lt_inf'_iff _).mpr (fun i _=>hc i)
  have hR' (i : I) : R' i≤R₀ := Finset.le_sup' _ (Finset.mem_univ i)
  have hR0 : 1≤R₀ := (hR (Classical.choice inferInstance)).trans (hR' _)
  refine ⟨d₀,c₀,R₀,hd0,hc0,hR0,?_⟩
  intro R hBig
  have hR1 := hR0.trans hBig
  choose E hE hProb hCover using fun i=>h i R ((hR' i).trans hBig)
  let E₀ := ⋃ i, Function.eval i ⁻¹' E i
  let ν := Measure.pi (fun i=>law (μ i))
  have hMap (i : I) : ν.map (Function.eval i)=law (μ i) := by
    dsimp [ν]
    rw [Measure.pi_map_eval]
    simp
  have he (i : I) : ν.real (Function.eval i ⁻¹' E i)=(law (μ i)).real (E i) := by
    rw [←hMap i,measureReal_def,measureReal_def,Measure.map_apply (show Measurable (Function.eval i : (∀ j,ℕ→Fin (r j))→ℕ→Fin (r i)) from measurable_pi_apply i) (hE i)]
  refine ⟨E₀,MeasurableSet.iUnion (fun i=>measurable_pi_apply i (hE i)),?_ ,?_⟩
  · calc
      ν.real E₀ ≤ ∑ i,ν.real (Function.eval i ⁻¹' E i) := measureReal_iUnion_fintype_le (μ:=ν) _
      _ ≤ ∑ _i : I, R^(-c₀) := by
        apply Finset.sum_le_sum
        intro i _
        rw [he]
        refine (hProb i).trans (Real.rpow_le_rpow_of_exponent_le hR1 ?_)
        have h' : c₀≤c i := Finset.inf'_le _ (Finset.mem_univ i)
        linarith only [h']
      _ = _ := by simp
  · intro x hx i
    have hxi : x i∉E i := fun he' => hx (Set.mem_iUnion.mpr ⟨i,he'⟩)
    obtain ⟨starts,hS,hS'⟩ := hCover i (x i) hxi
    refine ⟨starts,hS,fun ξ hξ hf=>hS' ξ hξ (lt_of_le_of_lt ?_ hf)⟩
    apply Real.rpow_le_rpow_of_exponent_le hR1
    exact neg_le_neg (Finset.inf'_le _ (Finset.mem_univ i))

end MultiplicativeConvolutions.SparseExceptionalAllArms
