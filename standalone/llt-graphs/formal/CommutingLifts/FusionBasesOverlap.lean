module
public import CommutingLifts.FusionBasesPaths

/-!
# Choosing the same graft for every terminal fiber
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace Fiber

variable {ι τ : Type*}

/-- One common initial path for every external parameter. -/
structure Selection (s : ι → ι → ℤ) (L U : τ → ι → ℤ)
    (q : ι) (a : ℤ) (b : τ → ℤ) : Prop where
  range : 0 ≤ a ∧ a ≤ s q q
  lower (t : τ) (i : ι) : L t i - b t ≤ min a (s i q)
  upper (t : τ) (j : ι) : b t + a - U t j ≤ min a (s q j)
  anchored : 0 < a → ∀ t, b t = U t q
  minimum (t : τ) : ∃ j, b t = U t j

variable {s : ι → ι → ℤ} {L U : τ → ι → ℤ}

theorem positive_choice [Fintype ι] [Nonempty ι]
    (bound : ∀ t i j, L t i - U t j ≤ s i j)
    (fixed : ∀ i j, 0 < s i j → ∀ t t', L t i - U t j = L t' i - U t' j)
    {t₀ : τ} {i₀ j₀ : ι} (w : 0 < L t₀ i₀ - U t₀ j₀) :
    ∃ p q a, 0 < a ∧ a ≤ s p q ∧
      ∀ t, L t p - U t q = a ∧ ∀ i j, L t i - U t j ≤ a := by
  obtain ⟨p, _, hp⟩ := univ.exists_max_image (L t₀) univ_nonempty
  obtain ⟨q, _, hq⟩ := univ.exists_min_image (U t₀) univ_nonempty
  have max0 (i j) : L t₀ i - U t₀ j ≤ L t₀ p - U t₀ q := by
    have := hp i (mem_univ _)
    have := hq j (mem_univ _)
    omega
  have pos := w.trans_le (max0 i₀ j₀)
  refine ⟨p, q, _, pos, bound t₀ p q, fun t => ⟨?_, ?_⟩⟩
  · exact fixed p q (pos.trans_le (bound t₀ p q)) t t₀
  · intro i j
    by_cases h : 0 < s i j
    · rw [fixed i j h t t₀]
      exact max0 i j
    · exact (bound t i j).trans ((not_lt.mp h).trans pos.le)

theorem select [Fintype ι] [Nonempty ι] (hs : Paths s)
    (bound : ∀ t i j, L t i - U t j ≤ s i j)
    (fixed : ∀ i j, 0 < s i j → ∀ t t', L t i - U t j = L t' i - U t' j) :
    ∃ q a b, Selection s L U q a b := by
  by_cases h : ∃ t i j, 0 < L t i - U t j
  · obtain ⟨t, i, j, h⟩ := h
    obtain ⟨p, q, a, pos, pq, best⟩ := positive_choice bound fixed h
    have qq := hs.bound q p
    rw [hs.symm q p] at qq
    refine ⟨q, a, fun z => U z q, ⟨pos.le, pq.trans qq⟩,
      fun z r => le_min ((best z).2 r q) (bound z r q), ?_, fun _ _ => rfl,
      fun _ => ⟨q, rfl⟩⟩
    intro z l
    have eq := (best z).1
    have low := (best z).2 p l
    have b := bound z p l
    rw [← hs.prefix (i := l) pq]
    omega
  · obtain ⟨q⟩ := ‹Nonempty ι›
    have hmin (t : τ) : ∃ j, ∀ i, U t j ≤ U t i := by
      obtain ⟨j, _, hj⟩ := univ.exists_min_image (U t) univ_nonempty
      exact ⟨j, fun i => hj i (mem_univ _)⟩
    choose f hf using hmin
    refine ⟨q, 0, fun t => U t (f t), ⟨le_rfl, hs.nonneg _ _⟩, ?_, ?_,
      fun hn => (lt_irrefl _ hn).elim, fun t => ⟨f t, rfl⟩⟩
    · intro z i
      have l : L z i - U z (f z) ≤ 0 := le_of_not_gt fun p => h ⟨z, i, f z, p⟩
      exact le_min l (l.trans (hs.nonneg _ _))
    · intro z j
      have : U z (f z) + 0 - U z j ≤ 0 := by
        have := hf z j
        omega
      exact le_min this (this.trans (hs.nonneg _ _))

end Fiber

end FusionBases

end
end CommutingLifts
