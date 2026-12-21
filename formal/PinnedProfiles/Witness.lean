import PinnedProfiles.TiltBound

/-! Test geometry only at positive tilted paths. Conditional versions on null histories are arbitrary. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles

open Real

variable {Ω I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype Γ] [Fintype H] [Fintype K]
  {J b : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J b) (hd : 0 < T.delta)

def active (admissible : Ω → Prop) (x : Ω) :=
  T.E x ∧ admissible x ∧ 0 < (T.law hd).w x

theorem witness_energy {B ε a u p η G V W : ℝ}
    {admissible : Ω → Prop} {mid : ℕ → Ω → Prop}
    (hj : 0 < J) (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (he : 0 < ε) (ha : 0 < a) (hu : 0 < u) (hη : 0 < η) (hh : η ≤ 1)
    (hm : ∀ x, T.E x → admissible x →
      count (range J) (fun i => ¬mid i x) ≤ η/3 * J)
    (hg : T.μ.mass (discarded T.E admissible) ≤ G)
    (hv : T.μ.mass (manyLight T.μ T.cell J p (η/3*J)) ≤ V)
    (hw : T.μ.mass (few (active T hd admissible) (eligible T R hd mid p ε a u) J (η * J)) ≤ W) :
    T.delta ≤ max (4*B*(G+V+W)/(η/3)) (B * exp (-(loss Γ b ε a u η) * J)) := by
  let Q := T.law hd
  let A x := admissible x ∧ 0 < Q.w x
  have ht (x) (he : T.E x) (ha : A x) := hm x he ha.1
  have h₀ := expectation_alternative T R hd (ε:=ε) (a:=a) (u:=u) (p:=p) hh ht
  have hsame : Q.mass (discarded T.E A) = Q.mass (discarded T.E admissible) := by
    rw [← Law.ev_indicator,← Law.ev_indicator]
    exact Q.ev_congr fun x hx => by simp [discarded,A,hx]
  rw [hsame] at h₀
  have hc := unreliable_tally T R hd hb he ha hu
  have hν (S : Ω → Prop) {v : ℝ} (hs : T.μ.mass S ≤ v) : Q.mass S ≤ B/T.delta * v :=
    (T.mass_control hd hb S).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hs := add_le_add (add_le_add (hν _ hg) (hν _ hv)) (hν _ hw)
  apply separate_cost hj (by positivity : 0 < η/3) hB (price_pos Γ b (a:=a) he hu) hd
  exact h₀.trans ((add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg J)) hc).trans
    (by rw [← mul_add, ← mul_add]; exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl))

end PinnedProfiles
