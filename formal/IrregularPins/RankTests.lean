import IrregularPins.RankWitness

/-! The parent test has slack β, while the descendant test is charged at the coarser tolerance. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {Ω I V : Type*} [Fintype Ω] [Fintype I] {d : ℕ}
  (A : Tubes Ω V d) (Q : Law Ω) (f : ℕ → Ω → I)
  (i : ℕ) (lost : ℕ → Ω → Prop)

def retained (j : ℕ) (x : Ω) := inside A Q f i j x ∧ ¬ lost j x

def parentFail (j : ℕ) (x : Ω) :=
  2*A.β (i+1) ≤ miss (posterior Q f j x) (retained A Q f i lost j)

def childFail (j : ℕ) (x : Ω) :=
  A.β i ≤ miss (posterior Q f (A.step i+j) x) (retained A Q f i lost j)

omit [Fintype I] in
theorem prune (P : Law Ω) (j : ℕ) :
    miss P (retained A Q f i lost j) ≤ miss P (inside A Q f i j) + P.mass (lost j) := by
  apply le_trans _ (P.mass_or (fun x => ¬inside A Q f i j x) (lost j))
  refine P.mass_mono fun x hx => ?_
  by_cases h : lost j x
  · exact Or.inr h
  exact Or.inl (fun he => hx ⟨he,h⟩)

theorem avg_lost (j : ℕ) :
    Q.ev (fun x => (posterior Q f j x).mass (lost j)) = Q.mass (lost j) := by
  have he := Q.ev_conditional (f j) (fun x => mark (lost j x))
  unfold Law.conditional at he
  simpa only [Law.ev_indicator] using he

theorem parent_charge (J : ℕ) :
    A.β (i+1) * Q.tally J (parentFail A Q f i lost) ≤ Q.tally J lost := by
  rw [Law.tally,Law.tally,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←Law.ev_indicator,←Law.ev_scale,←avg_lost Q f lost j]
  apply Q.ev_mono
  intro x hx
  rw [mark]
  split
  next h =>
    unfold parentFail at h
    linarith only [h,inside_test A Q f i j hx,prune A Q f i lost (posterior Q f j x) j]
  · rw [mul_zero]
    exact Law.mass_nonneg _ _

theorem child_charge (J : ℕ) :
    A.β i * Q.tally J (childFail A Q f i lost) ≤ J*A.β (i+1) + Q.tally J lost := by
  have he (j) (_ : j ∈ range J) :
      A.β i * Q.mass (childFail A Q f i lost j) ≤
        miss Q (inside A Q f i j) + Q.mass (lost j) := by
    apply le_trans _ (prune A Q f i lost Q j)
    rw [←Law.ev_indicator,←Law.ev_scale,←avg_miss Q f (A.step i+j)]
    apply Q.ev_mono
    intro x _
    rw [mark]
    split
    next h => rw [mul_one]; exact h
    · rw [mul_zero]
      exact Law.mass_nonneg _ _
  have hh := sum_le_sum he
  rw [←mul_sum,sum_add_distrib] at hh
  exact hh.trans (add_le_add (near_sum A Q f i J) le_rfl)

end IrregularPins.Persist
