import PeakFlat.Bridge.Hankel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A finite span of translates yields a minimal recurrence, and the
inverse leading Hankel matrix reconstructs every translate of the sequence. -/

noncomputable section
namespace PeakBridge
open Finset Matrix Filter Module

def translateSeq (f : ℕ → ℝ) (n k : ℕ) : ℝ := f (k+n)

def FiniteShifts (f : ℕ → ℝ) : Prop :=
  ∃ S : Submodule ℝ (ℕ → ℝ), FiniteDimensional ℝ S ∧ ∀ n, translateSeq f n ∈ S

theorem FiniteShifts.sub {f g : ℕ → ℝ} (hf : FiniteShifts f) (hg : FiniteShifts g) :
    FiniteShifts (fun n => f n-g n) := by
  obtain ⟨S,hS,hs⟩ := hf
  obtain ⟨T,hT,ht⟩ := hg
  refine ⟨S ⊔ T,Submodule.finiteDimensional_sup S T,fun n => ?_⟩
  exact Submodule.mem_sup.mpr ⟨_,hs n,_,T.neg_mem (ht n), by
    funext k
    exact (sub_eq_add_neg _ _).symm⟩

theorem FiniteShifts.shift {f : ℕ → ℝ} (hf : FiniteShifts f) (k : ℕ) :
    FiniteShifts (translateSeq f k) := by
  obtain ⟨S,hS,hs⟩ := hf
  refine ⟨S,hS,fun n => ?_⟩
  have h : translateSeq (translateSeq f k) n = translateSeq f (n+k) := by
    funext i
    simp only [translateSeq,Nat.add_assoc]
  rw [h]
  exact hs _

theorem solution_shift {f : ℕ → ℝ} {E : LinearRecurrence ℝ}
    (hf : E.IsSolution f) (k : ℕ) : E.IsSolution (translateSeq f k) := by
  intro n
  simpa only [translateSeq,Nat.add_right_comm n k] using hf (n+k)

theorem solution_finite_shifts {f : ℕ → ℝ} {E : LinearRecurrence ℝ}
    (hf : E.IsSolution f) : FiniteShifts f :=
  ⟨E.solSpace,E.toInit.symm.finiteDimensional,fun n =>
    (E.is_sol_iff_mem_solSpace _).mp (solution_shift hf n)⟩

theorem solution_combine {f : ℕ → ℝ} {E : LinearRecurrence ℝ}
    (hf : E.IsSolution f) {d : ℕ} (c : Fin d → ℝ) : E.IsSolution (combine f c) := by
  rw [E.is_sol_iff_mem_solSpace]
  have h : combine f c = ∑ i, c i • translateSeq f i.val := by
    funext n
    rw [Finset.sum_apply]
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  rw [h]
  exact E.solSpace.sum_mem (fun i _ => E.solSpace.smul_mem (c i)
    ((E.is_sol_iff_mem_solSpace _).mp (solution_shift hf i.val)))

theorem FiniteShifts.hankel_zero {f : ℕ → ℝ} (hf : FiniteShifts f) :
    ∀ᶠ n : ℕ in atTop, (hankel f n).det = 0 := by
  obtain ⟨S,hS,hs⟩ := hf
  filter_upwards [eventually_gt_atTop (finrank ℝ S)] with n hn
  by_contra hd
  let v : Fin n → S := fun i => ⟨translateSeq f i.val,hs i.val⟩
  let F : S →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i : Fin n => (LinearMap.proj (R:=ℝ) i.val).comp S.subtype)
  have hi : LinearIndependent ℝ (F ∘ v) := by
    change LinearIndependent ℝ (hankel f n).col
    exact Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)))
  have h := (LinearIndependent.of_comp F hi).fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact hn.not_ge h

theorem FiniteShifts.recurrence {f : ℕ → ℝ} (hf : FiniteShifts f) :
    ∃ E : LinearRecurrence ℝ, E.IsSolution f := by
  obtain ⟨d,_,h⟩ := hankel_recurrence hf.hankel_zero
  exact ⟨_,h⟩

theorem FiniteShifts.reconstruct {f : ℕ → ℝ} (hf : FiniteShifts f) :
    ∃ d : ℕ, ∀ k n, f (n+k) = combine f (fit f d k) n := by
  obtain ⟨d,hd,hs⟩ := hankel_recurrence hf.hankel_zero
  refine ⟨d,fun k n => ?_⟩
  let E := LinearRecurrence.mk d (fit f d d)
  have h : translateSeq f k = combine f (fit f d k) := by
    apply (E.sol_eq_of_eq_init _ _ (solution_shift hs k) (solution_combine hs _)).mpr
    intro i hi
    exact (fit_initial hd k i (mem_range.mp hi)).symm
  exact congrFun h n

end PeakBridge
