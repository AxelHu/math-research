import CayleyGame.Certificate
import CayleyGame.Classification
import CayleyGame.Pauli

/-! # An odd quadratic defect excludes every odd multiple -/

namespace CayleyGame

open Row

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

def PassesMod (H : Type*) [Group H] [DecidableEq H] (m k : ℤ) : Prop :=
  ∃ v : List (Row H), Even v.length ∧ Counts v k ∧
    ∀ a t u, t ≠ u → m ∣ mixed (delta t) (delta u) (v.map (question a))

omit [Fintype H] in
lemma Passes.modular {k : ℤ} (h : Passes H k) (m : ℤ) : PassesMod H m k := by
  obtain ⟨v, hv, hc, hm⟩ := h
  exact ⟨v, hv, hc, fun a t u htu => by rw [hm _ _ _ htu]; exact dvd_zero _⟩

theorem binary_iff : BinaryPass H ↔ ∃ k : ℤ, Odd k ∧ PassesMod H 2 k := by
  constructor
  · rintro ⟨v, k, hk, hv, hc, h⟩
    exact ⟨k, hk, v, hv, hc, fun a t u htu => even_iff_two_dvd.mp (h a t u htu)⟩
  · rintro ⟨k, hk, v, hv, hc, h⟩
    exact ⟨v, k, hk, hv, hc, fun a t u htu => even_iff_two_dvd.mpr (h a t u htu)⟩

omit [Group H] in
lemma Counts.weight {v : List (Row H)} {k : ℤ} (h : Counts v k) : Weight v k := by
  intro f
  have hf : f = fun x => (∑ i, f (E i) * delta (E i) x) + (∑ i, f (O i) * delta (O i) x) := by
    funext x
    cases x <;> simp [delta]
  conv_lhs => rw [hf]
  rw [alternating_add, alt_sum (fun i x => f (E i) * delta (E i) x),
    alt_sum (fun i x => f (O i) * delta (O i) x)]
  simp only [alt_mul, h.1, h.2, ← Finset.sum_mul, Finset.sum_sub_distrib]
  ring

namespace Certificate

variable {m : ℤ} (c : Certificate (question (H := H)) m)

def OddDefect : Prop :=
  2*m ∣ (∑ i, (c.w (E i) ^ 2 - c.w (O i) ^ 2)) - m

theorem no_pass (hm : Even m) (hp : 0 < m) (hd : c.OddDefect) {k : ℤ} (hk : Odd k) :
    ¬ PassesMod H m k := by
  rintro ⟨v, _, hc, h⟩
  have ho := c.obstruction hc.first hm h
  rw [hc.weight] at ho
  have he := dvd_sub ho (hd.mul_left k)
  rw [← mul_sub, sub_sub_cancel, mul_dvd_mul_iff_right hp.ne'] at he
  exact (Int.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr he)

end Certificate
end CayleyGame
