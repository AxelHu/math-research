import PeakFlat.DifferenceArrayLaw
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The difference vector of ℓ independent samples is assembled by
ℓ linear blocks, and every nonzero dual vector has at least two
nonzero pullbacks. This is the strength-two assumption for the
integer Rényi collision estimate. -/
noncomputable section
namespace PeakFlat.MultiCollisionBlocks
open Finset
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

abbrev Output (k : ℕ) (V : Type*) := PiLp 2 (fun _ : Fin k=>V)

def collProject (k : ℕ) (i : Fin k) : Output k V→L[ℝ] V := PiLp.proj _ _ i

def collInsert (k : ℕ) (i : Fin k) : V→L[ℝ] Output k V := (collProject k i).adjoint

def collBlock (k : ℕ) : Option (Fin k)→V→L[ℝ] Output k V
  | none => -(∑ i,collInsert k i)
  | some i => collInsert k i

theorem collBlock_adjoint_some (k : ℕ) (i : Fin k) (x : Output k V) :
    (collBlock k (some i)).adjoint x=x.ofLp i := by
  simp only [collBlock,collInsert,ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem collBlock_adjoint_none (k : ℕ) (x : Output k V) :
    (collBlock k none).adjoint x=-(∑ i,x.ofLp i) := by
  simp only [collBlock,map_neg,map_sum,collInsert,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.sum_apply]
  rfl

theorem collBlock_two_nonzero (k : ℕ) (x : Output k V) (hx : x≠0) :
    ∃ G : Finset (Option (Fin k)),2≤G.card ∧ ∀ i∈G,(collBlock k i).adjoint x≠0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,x.ofLp i≠0 := by
    by_contra! h
    apply hx
    ext j
    exact h j
  by_cases hOther : ∃ j,j≠i ∧ x.ofLp j≠0
  · obtain ⟨j,hji,hj⟩ := hOther
    refine ⟨{some i,some j},by simp [Ne.symm hji],?_⟩
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · simpa only [collBlock_adjoint_some] using hi
    · simpa only [collBlock_adjoint_some] using hj
  · have hZero (j : Fin k) (hj : j≠i) : x.ofLp j=0 := by
      by_contra h
      exact hOther ⟨j,hj,h⟩
    refine ⟨{some i,none},by simp,?_⟩
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · simpa only [collBlock_adjoint_some] using hi
    · rw [collBlock_adjoint_none,sum_eq_single i (fun j _ hj=>hZero j hj)
        (fun h=>False.elim (h (mem_univ _))),neg_ne_zero]
      exact hi

theorem collInsert_apply (k : ℕ) (i : Fin k) (v : V) :
    collInsert k i v=PiLp.single 2 i v := by
  apply ext_inner_right ℝ
  intro x
  rw [collInsert,ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply]
  rw [sum_eq_single i]
  · simp only [PiLp.single_eq_same]
    rfl
  · intro j _ hj
    simp [hj]
  · intro h
    exact False.elim (h (mem_univ _))

theorem collBlock_sum_apply (k : ℕ) (x : Option (Fin k)→V) (i : Fin k) :
    (∑ j,collBlock k j (x j)).ofLp i=x (some i)-x none := by
  classical
  rw [Fintype.sum_option,collBlock,ContinuousLinearMap.neg_apply,ContinuousLinearMap.sum_apply]
  simp only [collBlock,collInsert_apply]
  have H (f : Fin k→V) : (∑ j,PiLp.single 2 j (f j)).ofLp i=f i := by
    rw [show (∑ j,PiLp.single 2 j (f j)).ofLp i=∑ j,(PiLp.single 2 j (f j)).ofLp i by
      exact map_sum (PiLp.projₗ (𝕜:=ℝ) 2 (fun _ : Fin k=>V) i) _ _]
    rw [sum_eq_single i (fun j _ hj=>PiLp.single_eq_of_ne 2 (Ne.symm hj) _) (fun h=>False.elim (h (mem_univ _)))]
    exact PiLp.single_eq_same _ _ _
  change -(∑ j,PiLp.single 2 j (x none)).ofLp i+
    (∑ j,PiLp.single 2 j (x (some j))).ofLp i=x (some i)-x none
  rw [H,H]
  abel

theorem collBlock_ball_of_pair_gaps (k : ℕ) (x : Option (Fin k)→V) (r : ℝ)
    (h : ∀ i,‖x (some i)-x none‖≤r) :
    ‖∑ j,collBlock k j (x j)‖≤(k:ℝ)*r := by
  classical
  have he : ∑ j,collBlock k j (x j) =
      ∑ i,PiLp.single 2 i (x (some i)-x none) := by
    ext i
    rw [collBlock_sum_apply]
    rw [show (∑ j,PiLp.single 2 j (x (some j)-x none)).ofLp i=
        ∑ j,(PiLp.single 2 j (x (some j)-x none)).ofLp i by
      exact map_sum (PiLp.projₗ (𝕜:=ℝ) 2 (fun _ : Fin k=>V) i) _ _]
    rw [sum_eq_single i (fun j _ hj=>PiLp.single_eq_of_ne 2 (Ne.symm hj) _) (fun h=>False.elim (h (mem_univ _)))]
    simp only [PiLp.single_eq_same]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [PiLp.norm_single]
  exact (sum_le_sum (fun i _=>h i)).trans_eq (by simp [Finset.sum_const,nsmul_eq_mul])

#print axioms collBlock_two_nonzero
#print axioms collBlock_ball_of_pair_gaps
end PeakFlat.MultiCollisionBlocks
