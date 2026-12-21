import PairedEntropy.Pin

/-! A finite Fubini identity turns the prior collision into a reverse cap average. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {X Θ G K : Type*} [Fintype X] [Fintype Θ]

theorem pair_ev (ρ : Law X) (κ : Law Θ) (f : X × Θ → ℝ) :
    (ρ.pair κ).ev f = κ.ev (fun t => ρ.ev (fun x => f (x,t))) := by
  simp only [Law.ev,Fintype.sum_prod_type,Law.pair,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem commute (ρ : Law X) (κ : Law Θ) (f : X → Θ → ℝ) :
    ρ.ev (fun x => κ.ev (f x)) = κ.ev (fun t => ρ.ev (fun x => f x t)) := by
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def cap (ρ : Law X) (E : X × Θ → Prop) (g : X × Θ → K) (t u : Θ) :=
  ρ.mass (fun x => E (x,t) ∧ g (x,u) = g (x,t))

theorem collision_eq (ρ : Law X) (κ : Law Θ) (E : X × Θ → Prop) (V : Θ → G) (g : X × Θ → K) :
    collision ρ κ E V g =
      κ.ev (fun t => (κ.fibre V (V t)).ev (cap ρ E g t)) := by
  rw [collision, pair_ev]
  apply κ.ev_congr
  intro t _
  let F x u := mark (E (x,t) ∧ g (x,u) = g (x,t))
  rw [show cap ρ E g t = fun u => ρ.ev (fun x => F x u)
    from funext fun u => (ρ.ev_indicator _).symm, ← commute _ _ F]
  apply ρ.ev_congr
  intro x _
  by_cases he : E (x,t)
  · simp only [he, if_true,pinMass,Law.massAt,F,true_and]
    exact (Law.ev_indicator _ _).symm
  · simp [he,F,mark,Law.ev_const]

theorem zero_cap (ρ : Law X) (κ : Law Θ) (E : X × Θ → Prop) (g : X × Θ → K)
    (t : Θ) (ht : ¬∃ x, E (x,t)) :
    κ.ev (cap ρ E g t) = 0 := by
  rw [← κ.ev_const 0]
  apply κ.ev_congr
  intro u _
  simp [cap,Law.mass,not_exists.mp ht]

end PairedEntropy
