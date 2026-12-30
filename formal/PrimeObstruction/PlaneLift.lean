import PrimeObstruction.Combination
import PrimeObstruction.Cayley
import CayleyGame.Odd

/-! # Integral sharpness on the prime plane -/

noncomputable section
namespace PrimeObstruction

open Finset Integral

variable {p : ℕ} [hp : Fact p.Prime]

def planeRelation (f : Row p → ℤ) : ℤ :=
  ∑ x : Point p, (f (.inl x) - f (.inr x))

def rename : CayleyGame.Row (Multiplicative (Point p)) → Row p
  | .E x => .inl x.toAdd
  | .O y => .inr y.toAdd

lemma rename_questions (a : Point p) (i : CayleyGame.Row (Multiplicative (Point p))) :
    question a (rename i) =
      (CayleyGame.question (Multiplicative.ofAdd a) i).toAdd := by
  cases i <;> rfl

lemma plane_power (c : ℕ) :
    ∃ j : ℕ, ((p^(2*j) : ℕ) : ℤ) ∈ multiples c question (@planeRelation p _) := by
  obtain ⟨j,l,h,hk⟩ := CayleyGame.order_power (H := Multiplicative (Point p))
  refine ⟨j, signed true (l.map rename), fun f => ?_, fun a => ?_⟩
  · have hs : Fintype.card (Multiplicative (Point p)) = p^2 := by
      rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Point p) ≃ Point p)]
      change Fintype.card (ZMod p × ZMod p) = _
      rw [Fintype.card_prod, ZMod.card, sq]
    rw [alternating_score, CayleyGame.alternating_map, hk, hs, pow_mul]
    exact congrArg (_ * ·) (Equiv.sum_comp Multiplicative.toAdd
      (fun x : Point p => f (.inl x) - f (.inr x)))
  · apply erased_passes
    have hh := (h (Multiplicative.ofAdd a)).map Multiplicative.toAdd (fun _ _ e => congrArg _ e)
      (S := Eq)
    simpa only [List.map_map, Function.comp_def, rename_questions] using hh

lemma plane_multiplier {c : ℕ} (hc : 0 < c) :
    (multiplier c : ℤ) ∈ multiples c question (@planeRelation p _) := by
  obtain ⟨w,hw,h⟩ := universal hc (fun i : Row p => sign i)
  refine ⟨w, fun f => ?_, fun a => h (question a) ?_⟩
  · rw [hw, Fintype.sum_sum_type]
    simp [planeRelation, sign, sum_add_distrib, sub_eq_add_neg]
  · intro v
    rw [Fintype.sum_sum_type]
    have e : ∑ x : Point p, v (x+a) = ∑ x : Point p, v x :=
      Equiv.sum_comp (Equiv.addRight a) v
    simp [sign, question, e]

theorem plane_below :
    ∃ l : List (Row p), Even l.length ∧
      (∀ f : Row p → ℤ, CayleyGame.alternating f l = planeRelation f) ∧
      ∀ a : Point p, Passes ℤ (p-1) (question a) (signed true l) := by
  have hp' := hp.out.two_le
  obtain ⟨j,h⟩ := plane_power (p := p) (p-1)
  have hn := below_prime (c := p-1) hp.out (by omega)
  have hc := (hp.out.coprime_iff_not_dvd.mpr hn).pow_left (2*j)
  obtain ⟨w,hw,hπ⟩ := coprime_one _ h (plane_multiplier (by omega)) hc
  let b : Row p := .inl 0
  refine ⟨CayleyGame.pad b w, pad_even _ _, fun f => ?_, ?_⟩
  · rw [← alternating_score, pad_score, hw, one_mul]
    simp [planeRelation]
  · exact fun a => Series.Word.pad_passes b (hπ a)

end PrimeObstruction
