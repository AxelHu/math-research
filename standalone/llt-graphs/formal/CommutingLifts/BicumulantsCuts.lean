module
public import CommutingLifts.BicumulantsShape

/-!
# Factors for newly separated columns and rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Line
variable {C L : Type*} (c d : C → L)

def finer := ∀ ⦃i j⦄, c i = c j → d i = d j

theorem factor (h : finer c d) : ∃ f : L → L, ∀ i, d i = f (c i) := by
  let f (u : L) := if hu : ∃ i, c i = u then d hu.choose else u
  refine ⟨f,fun i => ?_⟩
  have he : ∃ j, c j = c i := ⟨i,rfl⟩
  simpa only [f,dite_eq_left he] using (h he.choose_spec).symm

variable [LinearOrder C] [Fintype C] {R : Type*} [CommRing R] (x : C → R)

def removed (i : C) := ∏ j ∈ earlier d i \ earlier c i, (x i - x j)

theorem ratio (h : finer c d) (i : C) :
    (∏ j ∈ earlier d i, (x i - x j)) =
      removed c d x i * ∏ j ∈ earlier c i, (x i - x j) := by
  symm
  apply prod_sdiff
  intro j hj
  obtain ⟨he,hl⟩ := (earlier_iff c _ _).mp hj
  exact (earlier_iff d _ _).mpr ⟨h he,hl⟩

def separated (U : Submonoid R) :=
  ∀ i j, d i = d j → c i ≠ c j → x i - x j ∈ U

theorem removed_mem {U : Submonoid R} (hs : separated c d x U) (i : C) :
    removed c d x i ∈ U := by
  apply U.prod_mem
  intro j hj
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
  obtain ⟨he,hl⟩ := (earlier_iff d _ _).mp ha
  exact hs i j he.symm (fun h => hb ((earlier_iff c _ _).mpr ⟨h.symm,hl⟩))

theorem factor_ne [IsDomain R] (hx : Function.Injective x) (i : C) :
    (∏ j ∈ earlier c i, (x i - x j)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (hx.ne ((earlier_iff c _ _).mp hj).2.ne')

end Line

namespace Shape
open Line
variable {B C H L M R : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  (S : Shape B C H) (c : C → L) (r : H → M)
  [CommRing R] (x : C → R) (y : H → R)

variable (d : C → L) (e : H → M)

theorem refines (hc : finer c d) (hr : finer r e) :
    (S.board c r x y).Refines (S.board d e x y) := by
  obtain ⟨f,hf⟩ := Line.factor _ _ hc
  obtain ⟨g,hg⟩ := Line.factor _ _ hr
  refine ⟨by ext; simp,by ext; simp,Prod.map f g,fun i => ?_⟩
  exact Prod.ext (hf _) (hg _)

variable [Fintype B]

theorem nonzero [IsDomain R] (hx : Function.Injective x) (hy : Function.Injective y) :
    (S.board c r x y).denom ≠ 0 := by
  rw [formula]
  exact prod_ne_zero_iff.mpr fun _ _ =>
    mul_ne_zero (factor_ne _ _ hx _) (factor_ne _ _ hy _)

theorem change_ratio (hc : finer c d) (hr : finer r e) (U : Submonoid R)
    (hx : separated c d x U) (hy : separated r e y U) :
    ∃ t : R, (S.board d e x y).denom = t * (S.board c r x y).denom ∧ t ∈ U := by
  refine ⟨∏ i, removed c d x (S.col i) * removed r e y (S.row i),?_,?_⟩
  · rw [formula,formula,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [Line.ratio c d x hc,Line.ratio r e y hr]
    ring
  · exact U.prod_mem fun _ _ =>
      U.mul_mem (removed_mem _ _ _ hx _) (removed_mem _ _ _ hy _)

end Shape

end Bicumulants

end
end CommutingLifts
