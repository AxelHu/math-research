import PairedEntropy.Lower

/-! Reverse conditioning fixes the source and noise, with the target observation allowed to vary. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {X Θ G K : Type*} [Fintype X] [Fintype Θ]
  (ρ : Law X) (κ : Law Θ)

/-- X can be a pair (source, noise). This prior does not condition on
the output observation as a separate field. -/
def pinPrior (V : Θ → G) (x : X × Θ) := (x.1,V x.2)

def pinMass (V : Θ → G) (g : X × Θ → K) (x : X × Θ) :=
  (κ.fibre V (V x.2)).massAt (fun t => g (x.1,t)) x.2

theorem pair_posterior (V : Θ → G) (g : X × Θ → K)
    {x : X × Θ} (hx : 0 < (ρ.pair κ).w x) :
    ((ρ.pair κ).fibre (pinPrior V) (pinPrior V x)).massAt g x = pinMass κ V g x := by
  obtain ⟨a,t⟩ := x
  let Q := (ρ.pair κ).fibre (pinPrior V) (pinPrior V (a,t))
  have h : Q.massAt g (a,t) = Q.mass (fun y => g (a,y.2) = g (a,t)) := by
    rw [Law.massAt,← Law.ev_indicator, ← Law.ev_indicator]
    apply Q.ev_congr
    rintro ⟨z,u⟩ hy
    have he : z = a := congrArg Prod.fst ((ρ.pair κ).in_fibre (pinPrior V) hx hy).1
    rw [he]
  exact h.trans (ρ.pair_fibre κ V hx (fun u => g (a,u) = g (a,t)))

def collision (E : X × Θ → Prop) (V : Θ → G) (g : X × Θ → K) :=
  (ρ.pair κ).ev (fun x => if E x then pinMass κ V g x else 0)

theorem pin_exception (E : X × Θ → Prop) (V : Θ → G) (g : X × Θ → K) (Z : ℝ) :
    (ρ.pair κ).mass (over (ρ.pair κ) E (pinPrior V) g Z) ≤ exp Z * collision ρ κ E V g := by
  rw [collision,← Law.ev_indicator, ← Law.ev_scale]
  apply Law.ev_mono
  intro x hx
  have hm : 0 ≤ pinMass κ V g x := Law.mass_nonneg _ _
  by_cases h : over (ρ.pair κ) E (pinPrior V) g Z x
  · rw [mark,if_pos h,if_pos h.1]
    have hp := h.2
    rw [pair_posterior ρ κ V g hx, exp_neg] at hp
    rw [mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ (exp_pos Z)).mp hp |>.le
  rw [mark,if_neg h]
  split <;> positivity

variable [Fintype K]

theorem angular_terminal {E : X × Θ → Prop} {V : Θ → G}
    {f : ℕ → X × Θ → K} {m : ℕ} {t Z e : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ Z)
    (hf : Refines (pinPrior V) (f 0)) (hb : branching (pinPrior V) (f 0) t)
    (hc : collision ρ κ E V (f m) ≤ exp (-Z)*e) :
    Terminal (ρ.pair κ) E (pinPrior V) f m t Z e := by
  refine ⟨ht,hz,hf,hb,(pin_exception ρ κ E V (f m) Z).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans_eq
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

end PairedEntropy
