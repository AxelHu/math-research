import SpreadProjections.FixedSource

/-! Realize the obstruction with an angular tree, a fixed source and fixed noise. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


namespace ReverseTree

variable {X Θ H K : Type*} {J b : ℕ} (R : ReverseTree Θ H K J b)

def fixFirst (X : Type*) : ReverseTree (X × Θ) (X × H) (X × K) J b where
  level i y := (y.1, R.level i y.2)
  cut i d y := (y.1, R.cut i d y.2)
  above i hi d _ _ h := Prod.ext (congrArg (fun p : X × K => p.1) h)
    (R.above i hi d _ _ (congrArg Prod.snd h))
  below i hi d _ _ h := Prod.ext (congrArg (fun p : X × H => p.1) h)
    (R.below i hi d _ _ (congrArg Prod.snd h))

variable [Fintype X] [Fintype Θ] (ρ : Law X) (κ : Law Θ)

/-- Angular geometry at fixed x,z. No move is required to preserve the noisy
observation t or to preserve membership of the initial spatial event. -/
def AngleWitness (useful : ℕ → X × Θ → Prop) (marked : ℕ → Θ → Prop)
    (bad : ℕ → X × Θ → Prop) : Prop :=
  ∀ i < J, ∀ x a, 0 < (ρ.pair κ).w (x,a) → useful i (x,a) → ¬marked i a → ¬bad i (x,a) →
    ∃ d : Fin (b+1), ∃ A : H → Prop,
      1/4 ≤ (κ.fibre (R.cut i d) (R.cut i d a)).mass (fun t => A (R.level i t)) ∧
      ∀ t, R.cut i d t = R.cut i d a → A (R.level i t) → bad i (x,t)

theorem lift_witness {useful bad : ℕ → X × Θ → Prop} {marked : ℕ → Θ → Prop}
    (hw : R.AngleWitness ρ κ useful marked bad) :
    (R.fixFirst X).Obstruction (ρ.pair κ) (ρ.pair κ) useful (fun i y => marked i y.2) bad := by
  intro i hi y hy hu hm hb
  obtain ⟨x,a⟩ := y
  obtain ⟨d,A,hp,ha⟩ := hw i hi x a hy hu hm hb
  refine ⟨d, fun h => A h.2, ?_, ?_⟩
  · exact hp.trans_eq (ρ.pair_fibre κ (R.cut i d) hy (fun t => A (R.level i t))).symm
  · intro y he hA
    obtain ⟨u,t⟩ := y
    have hx : u = x := congrArg Prod.fst he
    subst u
    exact ha t (congrArg Prod.snd he) hA

end ReverseTree

namespace Tilt

variable {X Θ H F G : Type*} [Fintype X] [Fintype Θ] [Fintype H] [Fintype F] [Fintype G]
  {J b : ℕ} (D : Tilt (X × Θ) H J) (R : ReverseTree Θ F G J b)
  (ρ : Law X) (κ : Law Θ)

theorem independent_bound (hμ : D.μ = ρ.pair κ)
    {B ε α : ℝ} (hj : 0 < J) (hp : 0 < B) (hb : ∀ x, D.A J x ≤ B)
    (he : 0 < ε) (hα : 0 < α) (ha : α ≤ 1)
    (useful : ℕ → X × Θ → Prop) (marked : ℕ → Θ → Prop)
    (ho : R.AngleWitness ρ κ useful marked (D.unstable ε)) :
    D.delta ≤ max (4*B*(κ.mass (tooMarked J α marked) +
      D.μ.mass (tooFew J α D.E useful)) / α)
      (B * Real.exp (-(α / (2*rateCost b ε)) * J)) := by
  have hw := R.lift_witness ρ κ ho
  rw [← hμ] at hw
  have hm : D.μ.mass (tooMarked J α (fun i y => marked i y.2)) =
      κ.mass (tooMarked J α marked) := by
    rw [hμ]
    exact ρ.pair_snd κ (tooMarked J α marked)
  have hf := D.terminal_bound (R.fixFirst X) hj hp hb he hα ha _ _ hw
  rw [exceptionalMass, hm] at hf
  exact hf

end Tilt

end SpreadProjections
