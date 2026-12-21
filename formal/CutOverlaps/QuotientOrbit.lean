import CutOverlaps.QuotientPlane
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The orbit span of a normal is invariant. Pick an actual
finite prefix for each member of a basis, with exactly as many
members as the real dimension of the span. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Submodule
variable {A K : Type*} [Fintype K] {s : A → RatioMark K}

abbrev Prefix (A : Type*) := ℕ × Path A

def turn (s : A → RatioMark K) (w : Prefix A) : Rotation K :=
  (multiply s w.1 w.2).unitaryPart.symm

def orbit (s : A → RatioMark K) (u : Axis K) : Set (Space K) :=
  Set.range fun w : Prefix A => turn s w u.val

def plane (s : A → RatioMark K) (u : Axis K) := span ℝ (orbit s u)

theorem compose_unitary (L R : RatioMark K) (x : Space K) :
    (L*R).unitaryPart x = L.unitaryPart (R.unitaryPart x) := by
  have e : (L*R).act x = L.act (R.act x) := rfl
  rw [RatioMark.act_unitary,L.act_unitary,R.act_unitary,map_smul,smul_smul] at e
  exact (smul_right_injective _ (L*R).pos.ne') e

theorem unitary_id (x : Space K) : (1 : RatioMark K).unitaryPart x = x := by
  have e := (1 : RatioMark K).act_unitary x
  change x = (1:ℝ) • (1 : RatioMark K).unitaryPart x at e
  rw [one_smul] at e
  exact e.symm

theorem plane_ne [Nonempty A] (s : A → RatioMark K) (u : Axis K) :
    plane s u ≠ ⊥ := by
  have mem : u.val ∈ plane s u := by
    apply subset_span
    refine ⟨(0,Classical.ofNonempty),?_⟩
    change (1 : RatioMark K).unitaryPart.symm u.val = u.val
    exact (1 : RatioMark K).unitaryPart.symm_apply_eq.mpr (unitary_id _).symm
  intro e
  rw [e,Submodule.mem_bot] at mem
  have h := u.property
  rw [mem,norm_zero] at h
  exact zero_ne_one h

theorem preserve_orbit (s : A → RatioMark K) (u : Axis K) (a : A)
    {v : Space K} (inside : v ∈ orbit s u) :
    (s a).unitaryPart.symm v ∈ orbit s u := by
  obtain ⟨⟨j,x⟩,rfl⟩ := inside
  let y := Function.update x (j:ℤ) a
  have e : block 0 j y = block 0 j x := by
    funext i
    exact Function.update_of_ne (show (0:ℕ)+(i.val:ℤ) ≠ j by omega) _ _
  have eq : multiply s (j+1) y = multiply s j x * s a := by
    rw [multiply,multiply_depends s _ e]
    simp [y]
  refine ⟨(j+1,y),?_⟩
  change (multiply s (j+1) y).unitaryPart.symm u.val =
    (s a).unitaryPart.symm ((multiply s j x).unitaryPart.symm u.val)
  rw [eq]
  apply (multiply s j x * s a).unitaryPart.injective
  rw [LinearIsometryEquiv.apply_symm_apply,compose_unitary,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem plane_invariant (s : A → RatioMark K) (u : Axis K) :
    invariant s (plane s u) := by
  intro a
  let U := (s a).unitaryPart.symm
  have h : ∀ x ∈ plane s u, U x ∈ plane s u := by
    have le := (Submodule.map_span_le U.toLinearEquiv.toLinearMap (orbit s u) (plane s u)).mpr
      (fun _ h => subset_span (preserve_orbit s u a h))
    exact fun x hx => le ⟨x,hx,rfl⟩
  exact reverse_inclusion (plane s u) U h

open Module
theorem orbit_basis (s : A → RatioMark K) (u : Axis K) :
    ∃ f : Fin (finrank ℝ (plane s u)) → Prefix A,
      let v := fun i => turn s (f i) u.val
      span ℝ (Set.range v) = plane s u ∧ LinearIndependent ℝ v := by
  unfold plane
  obtain ⟨v,read,eq,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (orbit s u)
  choose f hf using read
  refine ⟨f,?_⟩
  have e : (fun i => turn s (f i) u.val) = v := funext hf
  dsimp only
  rw [e]
  exact ⟨eq,ind⟩

end CutOverlaps.Dictionary.Past.Quotient
