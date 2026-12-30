module

public import OrderedPhases.Depth
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Multiplicative circle formulation

The phase on each challenge is an arbitrary complex number of modulus
one. In particular, no polynomial or finite-order condition is used.
-/

noncomputable section

namespace OrderedPhases

variable {J X D : Type*}

def angle (z : Circle) : UnitAddCircle :=
  (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm z

theorem angle_exp (t : UnitAddCircle) : angle t.toCircle = t := by
  rw [angle,← AddCircle.homeomorphCircle_apply one_ne_zero,Homeomorph.symm_apply_apply]

theorem exp_angle (z : Circle) : (angle z).toCircle = z := by
  rw [angle,← AddCircle.homeomorphCircle_apply one_ne_zero,Homeomorph.apply_symm_apply]

theorem exp_sum {K : Type*} (s : Finset K) (f : K → UnitAddCircle) :
    AddCircle.toCircle (∑ k ∈ s, f k) = ∏ k ∈ s, (f k).toCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk,Finset.prod_insert hk,AddCircle.toCircle_add,ih]

theorem exp_word (q : X → UnitAddCircle) (w : Word X) :
    (signed q w).toCircle = readWord (fun x => (q x).toCircle) w := by
  induction w with
  | nil => simp [signed,readWord]
  | cons a w ih =>
    change AddCircle.toCircle (q a.1 - q a.2 + signed q w) =
      (q a.1).toCircle * (q a.2).toCircle⁻¹ * readWord (fun x => (q x).toCircle) w
    rw [sub_eq_add_neg,AddCircle.toCircle_add,AddCircle.toCircle_add,AddCircle.toCircle_neg,ih]

variable (L : J → X → D)

/-- All column words freely cancel and the phase product is tested
in the same alternating order. -/
def Tests (q : X → Circle) (d : ℕ) : Prop :=
  ∀ w : Word X, w.length ≤ d → Cancels L w → readWord q w = 1

def Factors [Fintype J] (q : X → Circle) : Prop :=
  ∃ h : J → D → Circle, ∀ x, q x = ∏ j, h j (L j x)

theorem tests_iff (q : X → Circle) (d : ℕ) :
    Tests L q d ↔ Passes L (angle ∘ q) d := by
  have he (w : Word X) : (signed (angle ∘ q) w).toCircle = readWord q w := by
    simp only [exp_word,Function.comp_apply,exp_angle]
  constructor
  · intro h w hw hc
    apply AddCircle.injective_toCircle one_ne_zero
    rw [he,h w hw hc,AddCircle.toCircle_zero]
  intro h w hw hc
  rw [← he,h w hw hc,AddCircle.toCircle_zero]

theorem factors_iff [Fintype J] (q : X → Circle) : Factors L q ↔ Local L (angle ∘ q) := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨fun j s => angle (u j s),fun x => ?_⟩
    apply AddCircle.injective_toCircle one_ne_zero
    simp only [Function.comp_apply,exp_angle,exp_sum,hu]
  rintro ⟨u,hu⟩
  refine ⟨fun j s => (u j s).toCircle,fun x => ?_⟩
  simpa only [exp_sum,Function.comp_apply,exp_angle] using congrArg AddCircle.toCircle (hu x)

variable [Fintype X] [Fintype J] [Fintype D] [DecidableEq X] [DecidableEq D]

theorem finite_criterion (d : ℕ) :
    Complete L d ↔ ∀ q : X → Circle, Tests L q d ↔ Factors L q := by
  rw [complete_iff]
  refine ⟨fun h q => by rw [tests_iff,factors_iff,h],fun h q => ?_⟩
  have he := h (fun x => (q x).toCircle)
  simpa only [tests_iff,factors_iff,Function.comp_def,angle_exp] using he

theorem finite_iff_lifts :
    (∃ d, ∀ q : X → Circle, Tests L q d ↔ Factors L q) ↔ Lifts L := by
  simp_rw [← finite_criterion,lifts_iff]

theorem depth_criterion (h : Lifts L) (q : X → Circle) :
    Factors L q ↔ Tests L q (depth L) :=
  (((finite_criterion L _).mp (depth_complete L h)) q).symm

theorem shortest_criterion (h : Lifts L) (d : ℕ) :
    (∀ q : X → Circle, Tests L q d ↔ Factors L q) ↔ depth L ≤ d := by
  rw [← finite_criterion,depth_le_iff L h]

theorem worst_phase (h : Lifts L) (hn : relations L ≠ ⊥) :
    ∃ q : X → Circle, ¬ Factors L q ∧ (∀ e < depth L, Tests L q e) ∧
      ∃ w : Word X, w.length = depth L ∧ Cancels L w ∧ readWord q w ≠ 1 := by
  obtain ⟨q,hq,hh,⟨w,hw,hc,he⟩⟩ := sharp L h hn
  refine ⟨fun x => (q x).toCircle,?_,?_,w,hw,hc,?_⟩
  · simpa only [factors_iff,Function.comp_def,angle_exp] using hq
  · simpa only [tests_iff,Function.comp_def,angle_exp] using hh
  intro hz
  apply he
  apply AddCircle.injective_toCircle one_ne_zero
  rw [exp_word,hz,AddCircle.toCircle_zero]

theorem nonlift_witness (hn : ¬ Lifts L) :
    ∃ q : X → Circle, ¬ Factors L q ∧ ∀ d, Tests L q d := by
  obtain ⟨q,hq,hh⟩ := no_lift_witness L hn
  refine ⟨fun x => (q x).toCircle,?_,?_⟩
  · simpa only [factors_iff,Function.comp_def,angle_exp] using hq
  simpa only [tests_iff,Function.comp_def,angle_exp] using hh

end OrderedPhases
