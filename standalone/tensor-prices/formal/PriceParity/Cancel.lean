module
public import PriceParity.Prepared

@[expose] public section

/-!
# Repeated factors and quadratics

The only independent cancellation input below is cancellation of
a common hyperbolic plane. All reductions take place in the
monoid of actual affine phase classes.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def hyp (L : J → I → K) (a : Code K I) : States L :=
  code L ⟨a.space × a.space,plane a.phase⟩

def HyperCancel (L : J → I → K) : Prop :=
  ∀ a : Code K I, Quadratic L a.phase →
    ∀ x y : States L, hyp L a + x = hyp L a + y → x = y

variable {x y z : States L} {a : Code K I}

theorem Nonlinear.cancel (ha : Nonlinear L a)
    (h : x + code L a + code L a = y + code L a) : x + code L a = y := by
  induction x using state_induction with
  | h b =>
    induction y using state_induction with
    | h c =>
      simp only [code_sum,code_eq] at h ⊢
      exact cancel_repeated ha.1 ha.2 h

theorem Nonlinear.cancel_of_le (ha : Nonlinear L a)
    (hx : ∃ w, x = w + code L a) (h : x + code L a = y + code L a) : x = y := by
  obtain ⟨w,rfl⟩ := hx
  exact ha.cancel h

lemma cancel_family {ι : Type*} (s : Finset ι) (f : ι → Code K I)
    (hf : ∀ i, Nonlinear L (f i))
    (hx : ∃ w, x = w + ∑ i ∈ s, code L (f i))
    (h : x + ∑ i ∈ s, code L (f i) = y + ∑ i ∈ s, code L (f i)) : x = y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    obtain ⟨w,hw⟩ := hx
    rw [sum_insert hi,← add_assoc] at hw
    rw [sum_insert hi,add_comm (code L (f i)),← add_assoc,← add_assoc] at h
    apply ih ⟨_,hw⟩
    apply (hf i).cancel_of_le _ h
    exact ⟨w + ∑ j ∈ s, code L (f j) + ∑ j ∈ s, code L (f j),by rw [hw]; ac_rfl⟩

lemma cancel_nonlinear (p : Presentation z) (h : x+z+z = y+z) :
    x+z+code L p.quad = y+code L p.quad := by
  apply cancel_family univ p.part p.atom
  · refine ⟨x+code L p.quad+code L p.quad,?_⟩
    conv_lhs => lhs; rhs; rw [p.total]
    ac_rfl
  rw [add_assoc (x+z),add_assoc y,← p.total]
  exact h

variable [CharP K 2]

theorem absorb_state (hd : ScalarDetection L) (ha : Quadratic L a.phase)
    (hu : Under (code L a) x) : 2 • code L a + x = hyp L a + x := by
  induction x using state_induction with
  | h c =>
    rw [two_nsmul,hyp,code_sum,code_sum,code_sum,code_eq]
    exact absorption hd ha hu

theorem cancel_quad (hd : ScalarDetection L) (hc : HyperCancel L)
    (ha : Quadratic L a.phase) (hx : Under (code L a) x) (hy : Under (code L a) y)
    (h : x + code L a = y + code L a) : x = y := by
  apply hc a ha
  rw [← absorb_state hd ha hx,← absorb_state hd ha hy,two_nsmul]
  calc
    _ = code L a + (x + code L a) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

/-- A one-sided repetition suffices when the other side contains
the required partial norms. -/
theorem cancel_context (hd : ScalarDetection L) (hc : HyperCancel L)
    (hy : Under z y) (h : x+z+z = y+z) : x+z = y := by
  obtain ⟨p⟩ := present z
  have hu : Under (code L p.quad) z := by
    conv_rhs => rw [p.total]
    exact .left _ _
  apply cancel_quad hd hc p.hq (hu.trans (.right _ _)) (hu.trans hy)
  exact cancel_nonlinear p h

theorem cancel_twice (hd : ScalarDetection L) (hc : HyperCancel L)
    (h : x+z+z = y+z+z) : x+z = y+z :=
  cancel_context hd hc (.right _ _) h


end
end PhasePrices.Parity
