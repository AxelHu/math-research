import MultiplicativeConvolutions.CompactSubsystemDimension

/-! The uniform code is an actual invariant similarity measure, proved
from finite-coordinate product laws rather than an assumed coding law. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformSubsystemLaw
open MeasureTheory MeasureTheory.Measure Set Finset
open MultiplicativeConvolutions.PrefixFrostmanMass MultiplicativeConvolutions.CompactSubsystemCoding
  MultiplicativeConvolutions.CompactSubsystemDimension
open scoped ENNReal

variable {m : ℕ} [NeZero m]

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def prepend (j : Fin m) (w : ℕ→Fin m) : ℕ→Fin m :=
  fun n=>Nat.casesOn n j w

omit [NeZero m] in
theorem prepend_measurable (j : Fin m) : Measurable (prepend j) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

def tailIndices (S : Finset ℕ) : Finset ℕ := (S.erase 0).image Nat.pred

theorem mem_tailIndices (S : Finset ℕ) (n : ℕ) :
    n∈tailIndices S ↔ n+1∈S := by
  constructor
  · intro h
    obtain ⟨j,hj,hEq⟩ := mem_image.mp h
    have he := (mem_erase.mp hj).1
    have hs := (mem_erase.mp hj).2
    have E : n+1=j := hEq.symm ▸ Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero he)
    rwa [E]
  · intro h
    exact mem_image.mpr ⟨n+1,mem_erase.mpr ⟨by omega,h⟩,Nat.pred_succ n⟩

omit [NeZero m] in
theorem preimage_prepend_pi (j : Fin m) (S : Finset ℕ) (T : ℕ→Set (Fin m)) :
    prepend j ⁻¹' (Set.pi (S:Set ℕ) T) =
      if 0∈S → j∈T 0 then Set.pi (tailIndices S:Set ℕ) (fun n=>T (n+1)) else ∅ := by
  classical
  by_cases hd : 0∈S → j∈T 0
  · rw [if_pos hd]
    ext x
    constructor
    · intro hx n hn
      exact hx _ ((mem_tailIndices S n).mp hn)
    · intro hx n hn
      cases n with
      | zero => exact hd hn
      | succ n => exact hx n ((mem_tailIndices S n).mpr hn)
  · rw [if_neg hd]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hd (fun h=>hx 0 h)

theorem tail_prod (S : Finset ℕ) (f : ℕ→ℝ≥0∞) :
    ∏ n∈tailIndices S,f (n+1) = ∏ n∈S.erase 0,f n := by
  unfold tailIndices
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro j hj
    have h : j.pred+1=j := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)
    rw [h]
  · intro i hi j hj h
    have h₁ := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (mem_erase.mp hi).1)
    have h₂ := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (mem_erase.mp hj).1)
    rw [←h₁,←h₂,h]

theorem uniform_mixture_mass (T : Set (Fin m)) :
    ∑ j : Fin m,(if j∈T then symbol m {j} else 0)=symbol m T := by
  classical
  rw [←Finset.sum_filter]
  apply (sum_measure_singleton (μ:=symbol m) (s:=univ.filter fun j=>j∈T)).trans
  congr 1
  ext j
  simp

theorem productLaw_head_tail :
    productLaw m=∑ j : Fin m,symbol m {j} • (productLaw m).map (prepend j) := by
  classical
  symm
  apply eq_infinitePi
  intro S T hT
  have hMeas : MeasurableSet (Set.pi (S:Set ℕ) T) :=
    MeasurableSet.pi (Finset.countable_toSet S) (fun i _=>hT i)
  rw [Measure.finset_sum_apply _ _]
  let B := ∏ n∈S.erase 0,symbol m (T n)
  have H (j : Fin m) :
      (symbol m {j} • (productLaw m).map (prepend j)) (Set.pi (S:Set ℕ) T) =
      (if 0∈S → j∈T 0 then symbol m {j} else 0)*B := by
    rw [smul_apply,smul_eq_mul,map_apply (prepend_measurable j) hMeas,preimage_prepend_pi]
    by_cases hd : 0∈S → j∈T 0
    · rw [if_pos hd,if_pos hd,infinitePi_pi _ (fun n _=>hT (n+1)),tail_prod S (fun n=>symbol m (T n))]
    · rw [if_neg hd,if_neg hd,measure_empty,mul_zero,zero_mul]
  simp only [H,←Finset.sum_mul]
  by_cases H0 : 0∈S
  · simp only [H0,true_implies,uniform_mixture_mass,B]
    exact Finset.mul_prod_erase S (fun n=>symbol m (T n)) H0
  · simp only [H0,false_implies,if_true,Finset.erase_eq_of_notMem H0,B]
    have hSum : ∑ j : Fin m,symbol m {j}=1 := by
      simpa only [Set.mem_univ,if_true,measure_univ] using
        uniform_mixture_mass (m:=m) (univ:Set (Fin m))
    rw [hSum,one_mul]

theorem codedLaw_selfsimilar {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {E : Set V}
    (C : CodingData E m) :
    codedLaw C = ∑ j : Fin m,symbol m {j} • (codedLaw C).map (C.S j).map := by
  let M := Measure.mapₗ C.code
  have hc := C.code_measurable
  have H (j : Fin m) : M ((productLaw m).map (prepend j)) =
      (codedLaw C).map (C.S j).map := by
    change Measure.mapₗ C.code ((productLaw m).map (prepend j))=_
    rw [Measure.mapₗ_apply_of_measurable hc,Measure.map_map hc (prepend_measurable j),codedLaw,
      Measure.map_map (C.stepContinuous j).measurable hc]
    congr 1
    funext w
    have hT : tail (prepend j w)=w := rfl
    exact (C.code_shift (prepend j w)).trans (by rw [hT]; rfl)
  calc
    _ = M (productLaw m) := (Measure.mapₗ_apply_of_measurable hc _).symm
    _ = M (∑ j : Fin m,symbol m {j} • (productLaw m).map (prepend j)) :=
      congrArg M productLaw_head_tail
    _ = _ := by simp only [_root_.map_sum,map_smul,H]

end MultiplicativeConvolutions.UniformSubsystemLaw
