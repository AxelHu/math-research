import SpreadProjections.Schedules

/-! Independent copies and the actual product law after conditioning on a label vector. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


namespace Law

variable {Ω H : Type*} [Fintype Ω] {m : ℕ}

def tensor (ν : Fin m → Law Ω) : Law (Fin m → Ω) where
  w x := ∏ a, (ν a).w (x a)
  nonneg x := prod_nonneg fun a _ => (ν a).nonneg (x a)
  total := by
    rw [← Fintype.prod_sum (fun a => (ν a).w)]
    simp [Law.total]

def copies (μ : Law Ω) (m : ℕ) := tensor (fun _ : Fin m => μ)

theorem tensor_rectangle (ν : Fin m → Law Ω) (E : Fin m → Ω → Prop) :
    (tensor ν).mass (fun x => ∀ a, E a (x a)) = ∏ a, (ν a).mass (E a) := by
  unfold mass
  rw [Fintype.prod_sum (fun a x => if E a x then (ν a).w x else 0)]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : ∀ a, E a (x a)
  · rw [if_pos he]
    change (∏ a, (ν a).w (x a)) = _
    exact prod_congr rfl fun a _ => (if_pos (he a)).symm
  · rw [if_neg he]
    obtain ⟨a,ha⟩ := not_forall.mp he
    exact (prod_eq_zero (mem_univ a) (if_neg ha)).symm

variable (μ : Law Ω)

theorem copies_schedule (E : Ω → Prop) (s : Finset (Fin m)) :
    (μ.copies m).mass (fun x => ∀ a ∈ s, E (x a)) = μ.mass E ^ s.card := by
  rw [copies, tensor_rectangle _ (fun a x => a ∈ s → E x)]
  calc
    _ = ∏ a, if a ∈ s then μ.mass E else 1 := by
      refine prod_congr rfl fun a _ => ?_
      by_cases ha : a ∈ s <;> simp [ha,μ.mass_true]
    _ = _ := by rw [prod_ite_mem]; simp

theorem exceptional_copies (E : Ω → Prop) {h : ℝ} (hp : 0 < h) (hle : h ≤ 1)
    (hE : μ.mass E ≤ h) (m : ℕ) (t : ℝ) :
    (μ.copies m).mass (fun x => t ≤ count univ (fun a => E (x a))) ≤ 2 ^ m * h ^ t := by
  simpa only [card_univ, Fintype.card_fin] using
    (μ.copies m).schedule_union univ (fun a x => E (x a)) hp hle t
      (fun s _ => (μ.copies_schedule E s).le.trans (pow_le_pow_left₀ (μ.mass_nonneg E) hE _))

def posterior (E : Ω → Prop) : Law Ω :=
  if h : 0 < μ.mass E then
    { w := fun x => (if E x then μ.w x else 0) / μ.mass E
      nonneg := fun x => div_nonneg (by split; exact μ.nonneg x; exact le_rfl) h.le
      total := by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ h.ne' }
  else μ

theorem posterior_weight (E : Ω → Prop) (x : Ω) :
    μ.mass E * (μ.posterior E).w x = if E x then μ.w x else 0 := by
  unfold posterior
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    have hz := le_antisymm (le_of_not_gt h) (μ.mass_nonneg E)
    have hn (y) (_ : y ∈ (univ : Finset Ω)) : 0 ≤ if E y then μ.w y else 0 := by
      split
      · exact μ.nonneg y
      · exact le_rfl
    rw [hz, zero_mul]
    exact le_antisymm (hn x (mem_univ x)) ((single_le_sum hn (mem_univ x)).trans hz.le)

def vectorLabel (ℓ : Ω → H) (x : Fin m → Ω) (a : Fin m) : H := ℓ (x a)

def given (ℓ : Ω → H) (z : Fin m → H) : Law (Fin m → Ω) :=
  tensor (fun a => μ.posterior (fun x => ℓ x = z a))

theorem given_mass (ℓ : Ω → H) (z : Fin m → H) (A : (Fin m → Ω) → Prop) :
    (μ.copies m).mass (fun x => vectorLabel ℓ x = z ∧ A x) =
      (μ.copies m).mass (fun x => vectorLabel ℓ x = z) * (μ.given ℓ z).mass A := by
  have hr : (μ.copies m).mass (fun x => vectorLabel ℓ x = z) =
      ∏ a, μ.mass (fun x => ℓ x = z a) := by
    rw [copies, ← tensor_rectangle (fun _ : Fin m => μ) (fun a x => ℓ x = z a)]
    exact mass_congr _ fun x => funext_iff
  rw [hr]
  rw [mass, show (μ.given ℓ z).mass A = ∑ x, if A x then (μ.given ℓ z).w x else 0 from rfl]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hA : A x
  · simp only [hA, and_true, if_true, given, tensor, ← prod_mul_distrib, posterior_weight]
    by_cases hx : vectorLabel ℓ x = z
    · rw [if_pos hx]
      change (∏ a, μ.w (x a)) = _
      exact prod_congr rfl fun a _ => (if_pos (congrFun hx a)).symm
    · rw [if_neg hx]
      obtain ⟨a,ha⟩ := not_forall.mp (mt funext hx)
      exact (prod_eq_zero (mem_univ a) (if_neg ha)).symm
  · simp [hA]

theorem given_le (ℓ : Ω → H) (z : Fin m → H) (A : (Fin m → Ω) → Prop) (c : ℝ)
    (ha : 0 < (μ.copies m).mass (fun x => vectorLabel ℓ x = z) → (μ.given ℓ z).mass A ≤ c) :
    (μ.copies m).mass (fun x => vectorLabel ℓ x = z ∧ A x) ≤
      c * (μ.copies m).mass (fun x => vectorLabel ℓ x = z) := by
  rw [μ.given_mass, mul_comm c]
  rcases ((μ.copies m).mass_nonneg (fun x => vectorLabel ℓ x = z)).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (ha h) h.le

end Law

end SpreadProjections
