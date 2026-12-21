import IrregularPins.RankSupply

/-! The uniform theorem from the per-scale tube and branch data, with no mean loss assumption. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


open Filter

variable (X Θ F I U B O V : Type*) [Fintype X] [Fintype Θ] [Fintype F] [Fintype I]
  [Fintype U] [Fintype B] [Fintype O]

structure RankModel (n d : ℕ) (s t q ζ β η k C C₀ b : ℝ) where
  ρ : Law X
  κ : Law Θ
  steps : ℕ
  T : Tilt (X × Θ) O steps
  product : T.μ = ρ.pair κ
  terminal : ∀ x, T.A steps x ≤ b
  Y : ℕ → X × Θ → U
  W : ℕ → Θ → B
  e : ℝ
  view : Readings ρ κ T.E Y W (n/2) (3*n/4) (bits n) d q ζ β e
    (exp (k*bits n)) (η*bits n) (η*bits n) C
  known : Refines Prod.snd (T.cell 0)
  charts :
    let a := bucket κ W q ζ (bits n) (n/2)
    let hk : Known (T.cell 0) (pin a) := fun _ _ h => congrArg a (known _ _ h)
    ∀ j : Option (Fin (n/2+1)),
      let T₀ := part T (pin a) hk j
      ∀ h₀ : 0 < T₀.delta, log (b/T₀.delta) ≤ k*bits n →
        Nonempty (Geometry F I V h₀ ρ κ (Y (n/2)) (Y (3*n/4)) (W (n/2))
          d n b (k*bits n) ((d:ℝ)-1) s t η C₀)

variable {X Θ F I U B O V} {n d : ℕ} {s t q ζ β η k C C₀ b : ℝ}

def RankModel.toModel (M : RankModel X Θ F I U B O V n d s t q ζ β η k C C₀ b)
    (hb : 0 < b) : Model X Θ F I U B O n d s t q ζ β η k C C₀ b where
  ρ := M.ρ
  κ := M.κ
  steps := M.steps
  T := M.T
  product := M.product
  terminal := M.terminal
  Y := M.Y
  V := M.W
  e := M.e
  view := M.view
  known := M.known
  provide := by
    intro a hk j T₀ hd hc
    obtain ⟨G⟩ := M.charts j hd hc
    exact G.provide hb M.terminal hc

def RankBand (d : ℕ) (s t q ζ β η k C C₀ b : ℝ) :=
  ∀ᶠ n : ℕ in atTop,
    ∀ (X Θ F I U B O V : Type*) [Fintype X] [Fintype Θ] [Fintype F] [Fintype I]
      [Fintype U] [Fintype B] [Fintype O]
      (M : RankModel X Θ F I U B O V n d s t q ζ β η k C C₀ b),
      M.T.delta ≤ b*two (-(k/2)*n) ∧
      ∀ (L : ℝ), 0 ≤ L → ∀ f : X × Θ → ℝ, (∀ x, M.T.E x → (f x)^2 ≤ L^2*M.T.A 0 x) →
        M.T.μ.ev (fun x => if M.T.E x then |f x| else 0) ≤ L * √b * two (-(k/4)*n)

theorem strict_persistent (P : Surface d s t q) (hf : (⌊q⌋₊:ℝ) < q)
    (hb : 0 < β) (hz : 0 < ζ) (hz₀ : ζ < (1-weight ((d:ℝ)-1))*q/16) :
    ∃ η r : ℝ, 0 < η ∧ 0 < r ∧ 8*r < η ∧
      d < (s-2*r)+(t-2*r) ∧ (⌊q⌋₊:ℝ) < q-3*r ∧
      8*r < β*zoomFraction d ζ ∧ 0 < s-2*r ∧ 0 < t-2*r ∧
      ∀ k C C₀ b : ℝ, 0 < k → k ≤ η → 0 ≤ C → 0 ≤ C₀ → 0 < b →
        RankBand d (s-2*r) (t-2*r) q ζ β η k C C₀ b := by
  obtain ⟨η,r,hη,hr,hr',hd,hq,hrb,hs,ht,hu⟩ := strict_improvement P hf hb hz hz₀
  refine ⟨η,r,hη,hr,hr',hd,hq,hrb,hs,ht,?_⟩
  intro k C C₀ b hk hk' hc hc₀ hb'
  filter_upwards [hu k C C₀ b hk hk' hc hc₀ hb'] with n hn
  intro X Θ F I U B O V i₁ i₂ i₃ i₄ i₅ i₆ i₇ M
  exact hn X Θ F I U B O (M.toModel hb')

end IrregularPins.Persist
