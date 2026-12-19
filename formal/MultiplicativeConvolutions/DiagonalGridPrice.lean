import MultiplicativeConvolutions.SameKernelGridEntropy

/-! A uniformly invertible diagonal state cannot lower the original
grid entropy by more than an additive constant, independently of its
signs, translations, grid depth, and probability law. -/
noncomputable section
namespace MultiplicativeConvolutions.DiagonalGridPrice
open Set Filter MeasureTheory
open MultiplicativeConvolutions.ObservationKernelAmbiguity
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity
open MultiplicativeConvolutions.ActualGridEntropyComparison
open scoped Classical
variable {X I : Type*} [MeasurableSpace X] [Fintype I]

theorem input_grid_le_diagonal (Q : Measure X) [IsProbabilityMeasure Q] (F : X→I→ℝ) (hF : Measurable F)
    (d c : I→ℝ) (D : ℕ) (hd : ∀ i,1≤(D:ℝ)*|d i|) (r : ℝ) (K L : ℕ)
    (hK : ∀ᵐ x ∂Q,∀ i,|r*F x i|≤K) (hL : ∀ᵐ x ∂Q,∀ i,|r*(d i*(F x i-c i))|≤L) :
    obsEntropy Q (fun x=>floorWord K (fun i=>r*F x i))≤
      obsEntropy Q (fun x=>floorWord L (fun i=>r*(d i*(F x i-c i))))+
        Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ) := by
  let G (x : X) (i : I) := d i*(F x i-c i)
  have hG : Measurable G := measurable_pi_lambda _ fun i=>measurable_const.mul (((measurable_pi_apply i).comp hF).sub_const _)
  have hc (x y : X) (he : shiftedIndex r 0 (G x)=shiftedIndex r 0 (G y)) (i : I) : |r*F x i-r*F y i|≤D := by
    have hh := (same_cell_implies_bound (0:I→ℝ) (G x) (G y) he i).le
    rw [show r*G x i-r*G y i=d i*(r*F x i-r*F y i) by dsimp [G];ring,abs_mul] at hh
    have hi := mul_le_mul_of_nonneg_right (hd i) (abs_nonneg (r*F x i-r*F y i))
    rw [one_mul,mul_assoc] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg D)).trans_eq (mul_one _))
  obtain ⟨T,hT,hMem⟩ := observation_lists_from_fibers F G D r 0 0 hc
  let f (x : X) := floorWord K (fun i=>r*F x i)
  let g (x : X) := floorWord L (fun i=>r*G x i)
  have hf : Measurable f := (measurable_floorWord _).comp (measurable_pi_lambda _ fun i=>measurable_const.mul ((measurable_pi_apply i).comp hF))
  have hg : Measurable g := (measurable_floorWord _).comp (measurable_pi_lambda _ fun i=>measurable_const.mul ((measurable_pi_apply i).comp hG))
  let U := fun b : GridWord I L=>pullList K (T (integerWord b))
  have ht : ∀ᵐ x ∂Q,f x∈U (g x) := by
    filter_upwards [hK,hL] with x hx hy
    apply pullList_mem.mpr
    have he₁ : integerWord (f x)=shiftedIndex r 0 (F x) := funext fun i=>by
      simpa only [integerWord,f,shiftedIndex,Pi.zero_apply,add_zero] using clipped_grid_matches K _ (fun j=>abs_le.mp (hx j)) i
    have he₂ : integerWord (g x)=shiftedIndex r 0 (G x) := funext fun i=>by
      simpa only [integerWord,g,shiftedIndex,Pi.zero_apply,add_zero] using clipped_grid_matches L (fun j=>r*G x j) (fun j=>abs_le.mp (hy j)) i
    rw [he₁,he₂];exact hMem x
  exact (actual_entropy_two_lists Q f g hf hg (fun _=>Finset.univ) U
    (Eventually.of_forall fun _=>Finset.mem_univ _) ht (fun _=>le_rfl)
    (fun a=>(pullList_card _ _).trans (hT (integerWord a)))).2
end MultiplicativeConvolutions.DiagonalGridPrice
