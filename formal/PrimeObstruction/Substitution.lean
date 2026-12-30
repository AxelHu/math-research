import PrimeObstruction.Convolution
import CayleyGame.Padding

/-!
# Substitution converting a signed word to an alternating list

The substitution is Xᵢ ↦ (Xᵢ−X_b)(1+X_b)⁻¹ at the level of
increments. The auxiliary recursion accounts for the possible final
run of the denominator. No divisibility or field assumption is needed.
-/

noncomputable section
namespace PrimeObstruction.Series.Word

open CayleyGame (pad)
variable {ι : Type*}

def offset (b : ι) (v : ι → ℤ) (x : ι) := v x - v b

def tailSub (b : ι) (F : Coeff ι) : Coeff ι
  | [] => F []
  | v::L => tailSub b (fun l => F (offset b v :: l)) L - v b * tailSub b F L

def substSeries (b : ι) (F : Coeff ι) : Coeff ι
  | [] => F []
  | v::L => tailSub b (fun l => F (offset b v :: l)) L

lemma tailSub_linear (b : ι) (F G : Coeff ι) (a : ℤ) (L : Tests ι) :
    tailSub b (fun l => F l + a * G l) L = tailSub b F L + a * tailSub b G L := by
  induction L generalizing F G with
  | nil => rfl
  | cons v L ih =>
    rw [tailSub, ih, ih, tailSub.eq_2 b F, tailSub.eq_2 b G]
    ring

lemma step_tailSub (b : ι) (F : Coeff ι) :
    Step (substSeries b F) (tailSub b F) b := by
  intro v L
  rw [substSeries, tailSub, sub_add_cancel]

lemma step_subst {x : ι} {F G : Coeff ι} (h : Step F G x) (b : ι) :
    Step (substSeries b F) (tailSub b G) x := by
  intro v L
  have h' : (fun s => F (offset b v :: s)) =
      fun s => G (offset b v :: s) + offset b v x * G s := funext (h _)
  rw [substSeries, h', tailSub_linear, tailSub.eq_2 b G]
  unfold offset
  ring

lemma tailSub_zero (b : ι) (L : Tests ι) : tailSub b (fun _ => 0) L = 0 := by
  induction L with
  | nil => rfl
  | cons v L ih => rw [tailSub, ih]; simp

lemma subst_empty (b : ι) : substSeries b (series []) = series [] := by
  funext L
  cases L with
  | nil => rfl
  | cons v L => rw [substSeries]; simp only [series_empty, tailSub_zero]

theorem substitute (b : ι) (w : Signed ι) :
    substSeries b (series w) = series (signed true (pad b w)) := by
  induction w with
  | nil => exact subst_empty _
  | cons i w ih =>
    rcases i with ⟨x,t⟩
    let u := signed true (pad b w)
    cases t
    · have ht := ((step_subst (backward x w) b).congr (backward x u) rfl rfl).mp ih
      exact ((step_tailSub b (series ((x,false)::w))).congr
        (forward b ((x,false)::u)) rfl rfl).mpr ht
    · have ht := ((step_tailSub b (series w)).congr (backward b u) rfl rfl).mp ih
      exact ((step_subst (forward x w) b).congr
        (forward x ((b,false)::u)) rfl rfl).mpr ht

variable {Q : Type*}

lemma on_tests (π : ι → Q) (b : ι) (L : List (Q → ℤ)) (F : Coeff ι)
    (h : ∀ T : List (Q → ℤ), T.length ≤ L.length → F (Integral.pull π T) = 0) :
    tailSub b F (Integral.pull π L) = 0 := by
  induction L generalizing F with
  | nil => exact h [] le_rfl
  | cons v L ih =>
    change tailSub b F ((v ∘ π) :: Integral.pull π L) = 0
    have hv : offset b (v ∘ π) = offset (π b) v ∘ π := rfl
    rw [tailSub, hv, ih, ih, mul_zero, sub_zero]
    · exact fun T ht => h T (by simp; omega)
    · exact fun T ht => h (offset (π b) v :: T) (by simpa)

theorem pad_passes {π : ι → Q} {w : Signed ι} {c : ℕ} (b : ι)
    (h : Integral.Passes ℤ c π w) : Integral.Passes ℤ c π (signed true (pad b w)) := by
  intro L hn hl
  change series _ _ = 0
  rw [← substitute]
  cases L with
  | nil => exact (hn rfl).elim
  | cons v L =>
    change tailSub b (fun l => series w (offset b (v ∘ π) :: l)) (Integral.pull π L) = 0
    apply on_tests
    intro T hT
    exact h (offset (π b) v :: T) (by simp) (by simp only [List.length_cons] at hl ⊢; omega)

end PrimeObstruction.Series.Word
