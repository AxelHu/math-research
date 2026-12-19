import MultiplicativeConvolutions.DisplacementEntropy

/-! Conditioning on the whole finite path cannot increase the entropy
of its observed coordinates at a uniformly random time. -/
noncomputable section
namespace MultiplicativeConvolutions.FinitePathEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.DisplacementEntropy
open scoped Classical BigOperators

variable {A F W : Type*} [Fintype A] [Fintype F] [Fintype W]

theorem conditional_entropy_scale (j : A→F→ℝ) (w : ℝ) (hw : 0≤w) :
    conditionalEntropy (fun a f=>w*j a f)=w*conditionalEntropy j := by
  rcases hw.eq_or_lt with h|h
  · simp [←h,conditionalEntropy,marginal]
  · have hM (a : A) : marginal (fun a f=>w*j a f) a=w*marginal j a := by
      simp only [marginal,Finset.mul_sum]
    have hC (a : A) : FiniteEntropyChain.cond (fun a f=>w*j a f) a=FiniteEntropyChain.cond j a := by
      funext f
      simp only [FiniteEntropyChain.cond,hM]
      exact mul_div_mul_left _ _ h.ne'
    unfold conditionalEntropy
    simp only [hM,hC, Finset.mul_sum,mul_assoc]

theorem average_conditional_entropy_le_mixture (p : W→ℝ) (hp : ∀ w,0≤p w)
    (j : W→A→F→ℝ) (hj : ∀ w a f,0≤j w a f) :
    ∑ w,p w * conditionalEntropy (j w) ≤ conditionalEntropy (fun a f=>∑ w,p w * j w a f) := by
  let L (a : A) (w : W) (f : F) := p w * j w a f
  have h := conditioning_on_extra_reduces L (fun a w f=>mul_nonneg (hp w) (hj w a f))
  have hFlip : conditionalEntropy (fun aw : A×W=>L aw.1 aw.2)=
      conditionalEntropy (fun wa : W×A=>L wa.2 wa.1) := by
    unfold conditionalEntropy
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hFlip] at h
  have hSep : conditionalEntropy (fun wa : W×A=>L wa.2 wa.1)=
      ∑ w,conditionalEntropy (fun a f=>L a w f) := by
    unfold conditionalEntropy
    rw [Fintype.sum_prod_type]
    rfl
  rw [hSep] at h
  simpa only [L,conditional_entropy_scale _ _ (hp _),column] using h

theorem mixed_path_lower_bound
    (p : W→ℝ) (hp : ∀ w,0≤p w) (j : W→A→F→ℝ) (hj : ∀ w a f,0≤j w a f)
    (hSum : ∀ w,∑ a,marginal (j w) a=1) (G : Finset W)
    (L D : ℝ) (hD : 0<D) (K : ℕ) (_hK : 0<K)
    (hLists : ∀ w∈G, ∃ S : Finset A,S.card≤K ∧ ∀ a,a∉S→marginal (j w) a=0)
    (hCap : ∀ w∈G,∀ f,column (j w) f≤D) (hL : L≤-Real.log D-Real.log K) :
    (∑ w∈G,p w)*L≤conditionalEntropy (fun a f=>∑ w,p w*j w a f) := by
  have hN (w : W) : 0≤conditionalEntropy (j w) := by
    unfold conditionalEntropy
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (marginal_nonneg _ (hj w) a) (Finset.sum_nonneg
      (fun f _=>entropyTerm_nonneg (cond_nonneg _ (hj w) a f) (cond_le_one _ (hj w) a f)))
  calc
    _ = ∑ w∈G,p w*L := Finset.sum_mul _ _ _
    _ ≤ ∑ w∈G,p w*conditionalEntropy (j w) := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨S,hSK,hSL⟩ := hLists w hw
      have hSPos : 0<S.card := by
        by_contra! hh
        have hSe : S=∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hh)
        have h0 : (∑ a,marginal (j w) a)=0 :=
          Finset.sum_eq_zero fun a _=>hSL a (by simp [hSe])
        rw [hSum w] at h0
        norm_num at h0
      have hLog := Real.log_le_log (by exact_mod_cast hSPos) (show (S.card:ℝ)≤K by exact_mod_cast hSK)
      have H := conditionalEntropy_lower_of_atom_cap (j w) (hj w) (hSum w) S hSL D hD (hCap w hw)
      exact mul_le_mul_of_nonneg_left (by linarith only [H,hLog,hL]) (hp w)
    _ ≤ ∑ w,p w*conditionalEntropy (j w) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _=>mul_nonneg (hp w) (hN w))
    _ ≤ _ := average_conditional_entropy_le_mixture p hp j hj

end MultiplicativeConvolutions.FinitePathEntropy
