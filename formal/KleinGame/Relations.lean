import KleinGame.Words

/-!
# Commutation relations for products of involutions
-/

noncomputable section
namespace KleinGame.Lower

variable {G : Type} [Monoid G] (A : Q → G) (hA : ∀ s, A s * A s = 1)
include hA

theorem reverse_read (l : List Q) : read A l.reverse * read A l = 1 := by
  simpa only [List.reverse_reverse] using read_reverse A hA l.reverse

theorem twisted_pair (u v : List Q) :
    read A u * read A v = read A (comm u v) * (read A v * read A u) := by
  simp only [comm, read_append]
  rw [← mul_assoc _ (read A v), mul_assoc _ (read A v.reverse), reverse_read A hA,
    mul_one, mul_assoc, reverse_read A hA, mul_one]

theorem commutes (u v : List Q) (he : read A (comm u v) = 1) :
    Commute (read A u) (read A v) := by
  exact (twisted_pair A hA u v).trans (by rw [he, one_mul])

omit hA in
theorem read_injective {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : Q → Module.End ℂ V) (hf : ∀ s, F s * F s = 1) (w : List Q) :
    Function.Injective (fun x : V => read F w x) := by
  have hl : Function.LeftInverse (fun y : V => read F w.reverse y) (fun x : V => read F w x) := by
    intro v
    change (read F w.reverse * read F w) v = _
    rw [reverse_read F hf]
    rfl
  exact hl.injective

end KleinGame.Lower
