module

public import PriceWitt.Expansion

/-! Locality of the minimum digit slice, including reciprocal factorials. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

open scoped Classical

variable {I J H : Type*} [Fintype I] [Fintype J] [Monoid H]

namespace DigitArray

variable {A B U : Type*} [AddCommGroup A] [IsDivisibleBy A ℕ]
  [AddCommGroup B] [Fintype U]

/-- An actual readout list may contain more observations or omit projectively
redundant ones. One observation suffices to recover each requested readout. -/
def Reads (L : U → (J → I → K) →+ B) (c : I → H →* K) : Prop :=
  ∀ h, ∃ (u : U) (g : B → J → K), ∀ z, joint c h z = g (L u z)

omit [Fintype K] [Fintype J] [Fintype U] [CharP K p] hp in
theorem Reads.kills {L : U → (J → I → K) →+ B} {c : I → H →* K}
    (hr : Reads L c) (x : Table ℤ (J → I → K)) (hx : ∀ u, push ℤ (L u) x = 0) (h : H) :
    push ℤ (joint c h) x = 0 := by
  obtain ⟨u, g, hg⟩ := hr h
  suffices ∀ y, push ℤ (joint c h) y = eval (fun t => pt ℤ (g t)) (push ℤ (L u) y) by
    rw [this x, hx, map_zero]
  intro y
  induction y using table_ind with
  | point z => rw [push_pt, push_pt, eval_pt, hg]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | smul b x hx => rw [push_scale, hx, push_scale, map_smul]

omit [Fintype K] [Fintype J] [CharP K p] hp in
theorem reads_joint (c : I → H →* K) : Reads (joint (J := J) c) c :=
  fun h => ⟨h, id, fun _ => rfl⟩

omit [Fintype K] [Fintype I] [Fintype J] [CharP K p] hp [IsDivisibleBy A ℕ] in
private theorem eval_character (φ : K →+ A) (f : (J → I → K) → K) (x : Table ℤ (J → I → K)) :
    eval (fun z => φ (f z)) x = φ (eval f x) := by
  induction x using table_ind with
  | point z => rw [eval_pt, eval_pt]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | smul b x hx => rw [map_smul, hx, map_smul, map_zsmul]

variable {L : U → (J → I → K) →+ B} {c : I → H →* K}
  (τ : H →* K) (k : J → ℕ)

/-- Weighted digit-locality lemma. This applies to any additive character
with values in a divisible group, in particular the additive circle. -/
theorem digit_local {a n : ℕ} (ha : Fintype.card K = p^a) (hr : Reads L c)
    (hl : ∀ e : DigitArray K I J, e.Admissible c τ k → n ≤ e.length p a) (φ : K →+ A) :
    Local L (fun z => φ (polynomial c τ k p a n z)) := by
  apply local_of_kills
  intro x hx
  rw [eval_character, shortest_sum c τ k ha hl x (hr.kills x hx), map_zero]

/-- Unweighted version when the entries of minimum arrays are zero or single
Frobenius powers. No restrictions are imposed on other arrays. -/
theorem digit_local_atoms {a n : ℕ} (ha : Fintype.card K = p^a) (hr : Reads L c)
    (hl : ∀ e : DigitArray K I J, e.Admissible c τ k → n ≤ e.length p a)
    (hs : ∀ e : DigitArray K I J, e.Admissible c τ k → e.length p a = n →
      ∀ u, (e u).val = 0 ∨ ∃ j : ℕ, (e u).val = p ^ j) (φ : K →+ A) :
    Local L (fun z => φ (∑ e ∈ shortest c τ k p a n, e.value z)) := by
  have hh (z : J → I → K) :
      (∑ e ∈ shortest c τ k p a n, e.value z) = polynomial c τ k p a n z := by
    apply sum_congr rfl
    intro e he
    obtain ⟨he, hn⟩ := (e.mem_shortest c τ k p a n).mp he
    suffices e.reciprocal p a = 1 by rw [this, mul_one]
    apply prod_eq_one
    intro u _
    rcases hs e he hn u with h | ⟨j,h⟩
    · simp [h]
    simp [h, digitFactorial_atom]
  simp_rw [hh]
  exact digit_local τ k ha hr hl φ

theorem digit_local_joint [Fintype H] (c : I → H →* K) {a n : ℕ}
    (ha : Fintype.card K = p^a)
    (hl : ∀ e : DigitArray K I J, e.Admissible c τ k → n ≤ e.length p a) (φ : K →+ A) :
    Local (joint c) (fun z => φ (polynomial c τ k p a n z)) :=
  digit_local τ k ha (reads_joint c) hl φ

end DigitArray

end PhasePrices.Witt
