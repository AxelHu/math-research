module

public import OrderedGluing.Tests
public import OrderedGluing.Schur
public import OrderedGluing.Sample

@[expose] public section

/-!
# A stronger estimate when the tests split into two groups

The split is required only after conditioning on a command.
Even the law of that command may depend on the input.
-/

noncomputable section
namespace OrderedPhases.Power

open Link

variable {X C T J D I : Type} (L : J → X → D) (S : J → Prop)
  (R : C → T → T → X) (b : T)

structure Splits : Prop where
  first : ∀ j, S j → ∀ c t u, L j (R c t u) = L j (R c t b)
  second : ∀ j, ¬ S j → ∀ c t u, L j (R c t u) = L j (R c b u)

def matrix (q : X → Circle) (c : C) (t u : T) := (q (R c t u) : ℂ)

variable [Fintype J] [Fintype I] [DecidableEq I] [Fintype T]
  (σ : Law T) (q : I → X → Circle) (a : I → C → ℝ)

def game (f : J → (I → D) → Ball) (x : I → X) : ℂ :=
  (jointPhase q x : ℂ) * ∏ j, (f j (jointReadouts L j x)).val

private theorem fixed_bound (hs : Splits L S R b)
    (ha : ∀ i c, 0 ≤ a i c)
    (he : ∀ i c, energy σ σ (matrix R (q i) c) ≤ (a i c)^2)
    (f : J → (I → D) → Ball) (c : I → C) :
    ‖average (jointLaw fun _ : I => σ) (fun t => average (jointLaw fun _ : I => σ)
      (fun u => game L q f (fun i => R (c i) (t i) (u i))))‖ ≤ ∏ i, a i (c i) := by
  classical
  let ρ := fun _ : I => σ
  let F := fun t : I → T => deleted L S f (fun i => R (c i) (t i) b)
  let G := fun u : I → T => kept L S f (fun i => R (c i) b (u i))
  let B := fun i => matrix R (q i) (c i)
  have hf : ∀ t, ‖F t‖ ≤ 1 := fun _ => deleted_bound _ _ _ _
  have hg (u : I → T) : ‖G u‖ ≤ 1 := by
    unfold G kept
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (f j.val _).property)
  have identity (t u : I → T) :
      game L q f (fun i => R (c i) (t i) (u i)) =
        F t * (G u * ∏ i, B i (t i) (u i)) := by
    let x := fun i => R (c i) (t i) (u i)
    have hF : deleted L S f x = F t := by
      apply Finset.prod_congr rfl
      intro j _
      have hj : jointReadouts L j.val x =
          jointReadouts L j.val (fun i => R (c i) (t i) b) :=
        funext fun i => hs.first j.val j.property _ _ _
      rw [hj]
    have hG : kept L S f x = G u := by
      apply Finset.prod_congr rfl
      intro j _
      have hj : jointReadouts L j.val x =
          jointReadouts L j.val (fun i => R (c i) b (u i)) :=
        funext fun i => hs.second j.val j.property _ _ _
      rw [hj]
    have hB : (jointPhase q x : ℂ) = ∏ i, B i (t i) (u i) :=
      map_prod Circle.coeHom (fun i => q i (x i)) _
    change game L q f x = _
    rw [game, hB, ← Fintype.prod_subtype_mul_prod_subtype S
      (fun j => (f j (jointReadouts L j x)).val), ← hF, ← hG]
    unfold deleted kept
    ring
  simp_rw [identity, ← mul_average]
  have ht := two_block (jointLaw ρ) (jointLaw ρ) (fun t u => ∏ i, B i (t i) (u i)) F G hf hg
  rw [energy_product ρ ρ B] at ht
  have hh : (∏ i, energy σ σ (B i)) ≤ (∏ i, a i (c i))^2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun i _ => energy_nonneg _ _ _) (fun i _ => he _ _)
  exact le_of_sq_le_sq (ht.trans hh) (Finset.prod_nonneg fun i _ => ha _ _)

variable [Fintype C] [Fintype X] (μ : I → Law X) (κ : I → Law C)

theorem block_bound (hs : Splits L S R b)
    (hm : ∀ i, Samples R σ (μ i) (κ i)) (ha : ∀ i c, 0 ≤ a i c)
    (he : ∀ i c, energy σ σ (matrix R (q i) c) ≤ (a i c)^2) :
    joint L μ q ≤ ∏ i, avg (κ i) (a i) := by
  have : Nonempty (J → (I → D) → Ball) := ⟨fun _ _ => neutral⟩
  apply ciSup_le
  intro f
  have hp : payoff (jointReadouts L) (jointLaw μ) (jointPhase q) f =
      average (jointLaw μ) (game L q f) := by
    simp only [payoff, average, game, mul_assoc]
  rw [hp, Samples.product hm (game L q f), ← avg_prod κ a]
  exact (average_norm _ _).trans (avg_mono _ (fixed_bound L S R b σ q a hs ha he f))

end OrderedPhases.Power
