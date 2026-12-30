module
public import CommutingLifts.JetTopMatching

/-!
# Connectivity of all forward perfect matchings by allowed swaps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Match
open Equiv
variable {ι : Type*} [Fintype ι] {x y : ι → ℕ}

def bad (σ τ : Perm ι) := univ.filter fun i => σ i ≠ τ i

@[simp] lemma mem_bad {σ τ : Perm ι} {i : ι} :
    i ∈ bad σ τ ↔ σ i ≠ τ i := by simp [bad]

lemma improves {σ τ : Perm ι} (hσ : Fits x y σ) (hτ : Fits x y τ) (ne : σ ≠ τ) :
    ∃ a b : ι, a ≠ b ∧ x a ≤ x b ∧ Fits x y (σ * swap a b) ∧
      (bad (σ * swap a b) τ).card < (bad σ τ).card := by
  have hn : (bad σ τ).Nonempty := by
    by_contra hem
    apply ne
    apply Perm.ext
    intro i
    by_contra hi
    exact hem ⟨i, mem_bad.mpr hi⟩
  obtain ⟨b, hb, high⟩ := (bad σ τ).exists_max_image x hn
  let a := σ.symm (τ b)
  have same : σ a = τ b := σ.apply_symm_apply _
  have hab : a ≠ b := by
    intro eq
    rw [eq] at same
    exact mem_bad.mp hb same
  have ha : a ∈ bad σ τ := by
    apply mem_bad.mpr
    exact fun e => hab (τ.injective (e.symm.trans same))
  have le := high a ha
  refine ⟨a, b, hab, le, ?_, card_lt_card ?_⟩
  · intro i
    by_cases hia : i = a
    · subst i
      rw [Perm.mul_apply, swap_apply_left]
      exact lt_of_le_of_lt le (hσ b)
    by_cases hib : i = b
    · subst i
      rw [Perm.mul_apply, swap_apply_right, same]
      exact hτ b
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hia hib]
    exact hσ i
  · constructor
    · intro i hi
      by_cases hia : i = a
      · rw [hia]
        exact ha
      by_cases hib : i = b
      · rw [hib]
        exact hb
      rw [mem_bad, Perm.mul_apply, swap_apply_of_ne_of_ne hia hib] at hi
      exact mem_bad.mpr hi
    · intro e
      have hn := mem_bad.mp (e hb)
      exact hn (by rw [Perm.mul_apply, swap_apply_right, same])

theorem propagate {C : Type*} (q : Perm ι → C)
    (step : ∀ σ, Fits x y σ → ∀ a b, a ≠ b → x a ≤ x b →
       Fits x y (σ * swap a b) → q σ = q (σ * swap a b))
    {σ τ : Perm ι} (hσ : Fits x y σ) (hτ : Fits x y τ) : q σ = q τ := by
  suffices ∀ n, ∀ u : Perm ι, Fits x y u → (bad u τ).card = n →
      q u = q τ from this _ _ hσ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hs
    by_cases he : u = τ
    · rw [he]
    obtain ⟨a, b, hab, hle, hnew, lt⟩ := improves hu hτ he
    rw [step u hu a b hab hle hnew]
    exact ih _ (lt.trans_eq hs) _ hnew rfl
end Match

end JetTop

end
end CommutingLifts
