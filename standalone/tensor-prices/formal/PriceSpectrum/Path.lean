module

public import PriceSpectrum.Missing

/-! A simultaneous path witness at every admissible scalar degree. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {n : ℕ}

theorem path_arrays (hp : 1 < p) (hd : 0 < d) (hl : d ≤ n)
    (hm : n ≡ d [MOD p-1]) (hu : n ≤ upper p a d) :
    ∃ r : Fin a → Fin n → ℕ,
      (∀ i t, r i t < a) ∧
      (∀ i, PosEq p a (∑ t, p ^ r i t) (∑ t, p ^ r 0 t)) ∧
      (∀ k : Fin (d+1) → ℕ, ∃ i : Fin a, ∀ u : Fin n → Fin (d+1), ¬ ∀ j,
        PosEq p a (∑ t, if u t = j then p^(r i t) else 0) (k j)) := by
  let M := evenMarks a d
  have he : size M = d := size_even
  choose X hx hs hv using fun i : Fin a => at_length hp M i
    (he.le.trans hl) (by rw [he]; exact hm.symm) (hu.trans (even_value hp.le i))
  choose R hr using fun i => enumerate_marks (hx i)
  refine ⟨fun i t => (R i t).val,fun i t => (R i t).isLt,?_,?_⟩
  · intro i
    have hw (j : Fin a) : 0 < value p (X j) 0 :=
      lt_of_lt_of_le (by rw [hx]; omega) (value_ge hp.le _ _)
    rw [← value_digits,← value_digits,← hr,← hr]
    exact ⟨hw i,hw 0,(hs i).symm.trans (hs 0)⟩
  · exact missing hp M he R (fun i => by rw [← hr]; exact hv i)

end PhasePrices.Spectrum
