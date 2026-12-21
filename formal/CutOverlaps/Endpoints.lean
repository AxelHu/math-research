import CutOverlaps.Crossing
import CutOverlaps.Experiment

/-! The exceptional sets in the two-sided argument. The same
two sets work at all lengths and are measurable from the respective
half-lines. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]

def leftReading (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] :
    Reading (Path A) A where
  read := block 0
  measurable := fun _ w => word_measurable w
  nested := fun _ _ h _ _ e => shorter_prefix h e

def rightReading (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] :
    Reading (Path A) A where
  read b x := block 0 b (shift (-(b : ℤ)) x)
  measurable b w := (word_measurable w).preimage (measurable_shift _)
  nested := by
    intro m n h x y e
    funext i
    have u := congrFun e ⟨n-m+i.val,by omega⟩
    simp only [block,shift,Nat.cast_zero,zero_add] at u ⊢
    rw [show ((n-m+i.val : ℕ) : ℤ) + -(n:ℤ) = (i.val:ℤ) + -(m:ℤ) by omega] at u
    exact u

variable (p : Process A)

def cost (D : ℝ) : Set (Path A) := high p.law (joint p.law 0) D

def endSet (r : Reading (Path A) A) (D θ : ℝ) : Set (Path A) :=
  r.exceptional p.law (joint p.law 0) (cost p D) θ

omit [MeasurableSingletonClass A] in
theorem end_measurable [Countable A] (r : Reading (Path A) A) (D θ : ℝ) :
    MeasurableSet (endSet p r D θ) := r.exceptional_measurable _ _ _ _

theorem left_only (D θ : ℝ) {x y : Path A} (h : ∀ j, 0 ≤ j → x j = y j) :
    x ∈ endSet p (leftReading A) D θ ↔ y ∈ endSet p (leftReading A) D θ := by
  apply exists_congr
  intro b
  have e : (leftReading A).read b x = (leftReading A).read b y :=
    funext fun i => h ((0:ℤ)+i.val) (by omega)
  rw [e]

theorem right_only (D θ : ℝ) {x y : Path A} (h : ∀ j, j < 0 → x j = y j) :
    x ∈ endSet p (rightReading A) D θ ↔ y ∈ endSet p (rightReading A) D θ := by
  apply exists_congr
  intro b
  have e : (rightReading A).read b x = (rightReading A).read b y :=
    funext fun i => h ((0:ℤ)+i.val + -(b:ℤ)) (by omega)
  rw [e]

omit [MeasurableSingletonClass A] in
theorem choose_end [Countable A] (r : Reading (Path A) A) {θ η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ p.law.real (endSet p r D θ) < η := by
  obtain ⟨D,hD,small⟩ := choose_high p.cut (mul_pos hθ hη)
  refine ⟨D,hD,?_⟩
  exact (mul_lt_mul_iff_right₀ hθ).mp
    ((r.weak p.law (joint p.law 0) (cost p D) θ (high_measurable _ _ _) hθ.le).trans_lt small)

theorem left_cost {b : ℕ} {w : Word A b} {x : Path A} (hx : x ∈ wordEvent w)
    {D θ : ℝ} (good : x ∉ endSet p (leftReading A) D θ) :
    (joint p.law 0).real (cost p D ∩ wordEvent w) ≤ θ * p.law.real (wordEvent w) := by
  apply le_of_not_gt
  intro hit
  apply good
  refine ⟨b,?_⟩
  rw [show (leftReading A).read b x = w from hx]
  exact hit

theorem right_cost {b : ℕ} {w : Word A b} {x : Path A} (hx : x ∈ wordEvent w)
    {D θ : ℝ} (good : shift b x ∉ endSet p (rightReading A) D θ) :
    (joint p.law 0).real (cost p D ∩ (shift (-(b:ℤ)) ⁻¹' wordEvent w)) ≤
      θ * p.law.real (wordEvent w) := by
  have e : (rightReading A).read b (shift b x) = w := by
    change block 0 b (shift (-(b:ℤ)) (shift b x)) = w
    have a : shift (-(b:ℤ)) (shift b x) = x := by
      funext i
      simp [shift]
    rw [a]
    exact hx
  rw [←p.shift_measure (word_measurable w) (-(b:ℤ))]
  apply le_of_not_gt
  intro hit
  apply good
  refine ⟨b,?_⟩
  rw [e]
  exact hit

end CutOverlaps
