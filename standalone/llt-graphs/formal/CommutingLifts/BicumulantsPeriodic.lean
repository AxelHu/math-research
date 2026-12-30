module
public import CommutingLifts.BicumulantsLifts
public import CommutingLifts.BicumulantsPeriods

/-!
# Constructing a simultaneous specialization from the counts on both axes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Cycles MvPolynomial Scale
namespace Node
variable {s : ℕ} {K : Type*} [Field K]

theorem scale (t : Fin s → K) (c : Clr s) (z : K) :
    dilate t (loc c z) = loc c (root t c * z) := by
  cases c with
  | none => simp [loc,value]
  | some i =>
    simp only [loc,value,dilate,map_mul,aeval_C,aeval_X,root]
    change C z * _ = _
    ring

theorem col_scale {h v} (W : Wedge h v s) (d e hd he) (a b : K) (c : Clr h) (z : K) :
    C a * loc (W.col c) z =
      dilate ((W.periods d e hd he).axes a b) (loc (W.col c) z) := by
  rw [scale]
  cases c <;> simp [loc,Wedge.col,value,root,axes,Wedge.periods,mul_assoc]

theorem row_scale {h v} (W : Wedge h v s) (d e hd he) (a b : K) (c : Clr v) (z : K) :
    C b * loc (W.row c) z =
      dilate ((W.periods d e hd he).axes a b) (loc (W.row c) z) := by
  rw [scale]
  cases c <;> simp [loc,Wedge.row,value,root,axes,Wedge.periods,mul_assoc]

end Node

namespace Painted
open Restrictions MvPolynomial

variable {B C H K : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h v : ℕ} (S : Painted B C H h v)

variable {I : Type*} [Field K] [Fintype I] [Fintype B] (T : Filtered B I K)

variable (J : S.Minors T) {s : ℕ} (W : Wedge h v s) (u : C → K) (w : H → K)
open Node Coordinate

theorem periodic (d e hd he) (hc : Wedge.allowed S.horizontal S.height d)
    (hr : Wedge.allowed S.vertical S.width e)
    (ζ : Fin s → K) (hz : ∀ i, IsPrimitiveRoot (ζ i) ((W.periods d e hd he).order i)) :
    ∃ u : C → K, ∃ w : H → K, (∀ i, u i ≠ 0) ∧ (∀ j, w j ≠ 0) ∧
      (S.system T J W).Periodic (S.subst W u w) (W.periods d e hd he) ζ := by
  obtain ⟨u,hu,hu'⟩ := Cycles.individual _ _ _ (W.col_allowed d e hd he hc) ζ hz
  obtain ⟨w,hw,hw'⟩ := Cycles.individual _ _ _ (W.row_allowed d e hd he hr) ζ hz
  refine ⟨u,w,hu,hw,hz,fun a b => ?_,fun k => ?_⟩
  · apply S.lifts T J W u w a b _ (Equiv.refl C) (Equiv.refl H)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · exact fun i => col_scale W d e hd he a b (S.horizontal i) (u i)
    · exact fun j => row_scale W d e hd he a b (S.vertical j) (w j)
  · obtain ⟨π,hπ,hπ',hπ''⟩ := hu' k
    obtain ⟨ρ,hρ,hρ',hρ''⟩ := hw' k
    apply S.lifts T J W u w 1 1 _ π ρ (fun i => W.col_inj (hπ i))
      (fun j => W.row_inj (hρ j)) hπ' hρ'
    · intro i
      rw [map_one,one_mul,Node.scale,hπ'']
      rfl
    · intro j
      rw [map_one,one_mul,Node.scale,hρ'']
      rfl

end Painted

end Bicumulants

end
end CommutingLifts
