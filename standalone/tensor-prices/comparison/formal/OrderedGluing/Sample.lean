module

public import OrderedGluing.Averages

@[expose] public section

/-!
# Sampling representations of product laws

A single challenge can be drawn by first choosing a command c, then
two independent indices. Such a representation tensors for arbitrary
observables on all the inputs at once.
-/

noncomputable section
namespace OrderedPhases.Power

variable {X C T I : Type} [Fintype X] [Fintype C] [Fintype T]

def Samples (R : C → T → T → X) (σ : Law T) (μ : Law X) (κ : Law C) : Prop :=
  ∀ g : X → ℂ, average μ g =
    average κ (fun c => average σ (fun t => average σ (fun u => g (R c t u))))

theorem average_sum {Y : Type} [Fintype Y] (μ : Law X) (f : X → Y → ℂ) :
    average μ (fun x => ∑ y, f x y) = ∑ y, average μ (fun x => f x y) := by
  simp only [average, Finset.mul_sum]
  exact Finset.sum_comm

private def delta [DecidableEq X] (x y : X) : ℂ := if x = y then 1 else 0

omit [Fintype X] in
private theorem delta_prod [Fintype I] [DecidableEq X] (x y : I → X) :
    (∏ i, delta (x i) (y i)) = delta x y := by
  classical
  by_cases h : x = y
  · simp [h, delta]
  have hn : ¬ ∀ i, x i = y i := mt funext h
  obtain ⟨i, hi⟩ := not_forall.mp hn
  rw [show delta x y = 0 from ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem Samples.product [Fintype I] [DecidableEq I]
    {R : C → T → T → X} {σ : Law T} {μ : I → Law X} {κ : I → Law C}
    (h : ∀ i, Samples R σ (μ i) (κ i)) :
    Samples (fun c t u i => R (c i) (t i) (u i)) (jointLaw (fun _ : I => σ))
      (jointLaw μ) (jointLaw κ) := by
  classical
  let ρ := fun _ : I => σ
  have he (g : I → X → ℂ) :
      average (jointLaw μ) (fun x => ∏ i, g i (x i)) =
      average (jointLaw κ) (fun c => average (jointLaw ρ) (fun t =>
        average (jointLaw ρ) (fun u => ∏ i, g i (R (c i) (t i) (u i))))) := by
    rw [average_prod]
    have h₁ (c : I → C) (t : I → T) :=
      average_prod ρ (fun i u => g i (R (c i) (t i) u))
    have h₂ (c : I → C) :=
      average_prod ρ (fun i t => average σ (fun u => g i (R (c i) t u)))
    have h₃ := average_prod κ
      (fun i c => average σ (fun t => average σ (fun u => g i (R c t u))))
    dsimp only [ρ] at *
    simp_rw [h₁, h₂, h₃]
    exact Finset.prod_congr rfl (fun i _ => h i (g i))
  intro g
  have he' (y : I → X) := he (fun i x => delta x (y i))
  simp_rw [delta_prod] at he'
  have hd (x : I → X) : g x = ∑ y, delta x y * g y := by
    simp [delta]
  have hd' : g = fun x => ∑ y, delta x y * g y := funext hd
  rw [hd']
  simp only [average_sum, ← average_mul]
  exact Finset.sum_congr rfl (fun y _ => congrArg (· * g y) (he' y))

end OrderedPhases.Power
