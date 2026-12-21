import IrregularPins.Readings

/-! Partition the initial energy by a class known at the root. The transition recursion is unchanged. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω I J : Type*} [Fintype Ω] {n : ℕ} (T : Tilt Ω I n)

def part (a : Ω → J) (ha : Known (T.cell 0) a) (j : J) : Tilt Ω I n :=
  { T with
    E := fun x => T.E x ∧ a x = j
    initial := fun x y he => by simp only [T.initial x y he,ha x y he] }

theorem part_sum [Fintype J] (a : Ω → J) (ha : Known (T.cell 0) a) :
    T.delta = ∑ j, (part T a ha j).delta := by
  change T.μ.ev T.start = ∑ j, T.μ.ev (part T a ha j).start
  rw [← Law.ev_sum]
  apply Law.ev_congr
  intro x _
  by_cases h : T.E x <;> simp [Tilt.start,part,h]

theorem part_bound [Fintype J] (a : Ω → J) (ha : Known (T.cell 0) a) {b : ℝ}
    (hb : ∀ j, (part T a ha j).delta ≤ b) : T.delta ≤ Fintype.card J * b := by
  rw [part_sum T a ha]
  exact (sum_le_sum (s:=univ) (fun j _ => hb j)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

theorem positive_sample (hd : 0 < T.delta) : ∃ x, 0 < T.μ.w x ∧ T.E x := by
  by_contra! hh
  have he : T.delta = 0 := by
    have hh' : T.μ.ev T.start = T.μ.ev (fun _ => 0) :=
      T.μ.ev_congr fun x hx => if_neg (hh x hx)
    exact hh'.trans (T.μ.ev_const 0)
  exact hd.ne' he

variable {X Θ : Type*} [Fintype X] [Fintype Θ]
  (U : Tilt (X × Θ) I n) {ρ : Law X} {κ : Law Θ}

theorem class_active (hμ : U.μ = ρ.pair κ) (a : Θ → J) (ha : Known (U.cell 0) (pin a))
    (j : J) (hd : 0 < (part U (pin a) ha j).delta) : ∃ θ, 0 < κ.w θ ∧ a θ = j := by
  obtain ⟨x,hx,he⟩ := positive_sample _ hd
  change 0 < U.μ.w x at hx
  rw [hμ] at hx
  exact ⟨x.2,lt_of_le_of_ne (κ.nonneg x.2) (fun h => by simp [Law.pair,← h] at hx),he.2⟩

end IrregularPins
