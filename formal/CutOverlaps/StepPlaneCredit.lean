import CutOverlaps.StepPlanePayment

/-! Total planar information at deterministic prefixes. First encode
the noise and all noisy observations by one finite projection. The
result is an inequality for the original lattice-valued variables. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Step.Plane
open GroupGain GroupGain.Prefix TestGeometry Phase Continuations

variable {A Y : Type*} [Nonempty A] {f : A → ℂ → ℂ} {Z : Set ℂ} {q : Planar f Z}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {x : Y → GridPoint}
    {a h η κ ε : ℝ} {z : ℂ} {b l D L m n u : ℕ} {U : Finset ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] {p : Process A}

theorem credit (inv : ∀ a, MapsTo (f a) Z Z) (hz : z ∈ Z) (hp : p.Positive)
    (pa : 0 < a) (ph : 0 < h) (pos : 0 < η) (M : Settings a h η D)
    {v₀ v₁ v₂ : Word A l} (pair : PlaneBound q a h (M.γ/8) v₀ v₁ v₂) (hκ : 0 < κ)
    (W : Word A b) (room : m+l ≤ b)
    (slow : ∀ w : Path A, Drop (scale f Z w) D)
    (us : U ⊆ Finset.range (L+1))
    (detect : ∀ u ∈ U, M.K ≤ L-u ∧ η ≤ contrast μ x (2^(L-u)))
    (finish : ∀ w : Path A, ∀ u ∈ U, scale f Z w m ≤ M.β * period u)
    (tail : ∀ n, p.law.real (prefixEvent (b := n) (fun v => ¬ p.good l κ v)) ≤ ε)
    (many : 2*η*L ≤ U.card) (err : D*(m*ε) ≤ η*L) (hl : 0 < L) :
    Dictionary.price μ x + income κ M.gain η D l * L ≤
      Dictionary.price (μ.prod (Angles.marginal p b))
        (fun t => x t.1 + observation q L W z t.2) := by
  let obs : Word A b → GridPoint := observation q L W z
  let sum := fun t : Y × Word A b => x t.1 + obs t.2
  obtain ⟨e,inj⟩ := PlaneGain.embed_set ((finite_range x).union (finite_range sum))
  have fit : InjOn e (range sum) := inj.mono subset_union_right
  have cost (j : ℕ) (hj : j < m) :=
    payment inv hz hp pa ph pos M pair hκ W room slow us detect e fit j hj
  have total := GroupGain.Prefix.total p μ (e ∘ x) (e ∘ obs)
    (weight := weight p l κ f Z M.β U) room
    (fun j _ => weight_seen j) (fun j _ => weight_bounds slow M.start.le j) cost
  have old : Dictionary.price μ (e ∘ x) = Dictionary.price μ x :=
    PlaneGain.cost_eq μ e x (inj.mono subset_union_left)
  have new : Dictionary.price (μ.prod (Angles.marginal p b))
      (fun t => (e ∘ x) t.1 + (e ∘ obs) t.2) =
      Dictionary.price (μ.prod (Angles.marginal p b)) sum := by
    simp only [Function.comp_apply,← map_add]
    exact PlaneGain.cost_eq _ e sum fit
  rw [old,new] at total
  refine apply_income hκ M.gain_pos pos hl total ?_
  have initial (w : Path A) (u : ℕ) (_ : u ∈ U) :=
    not_yet ⟨z,hz⟩ f w M.start.le M.early u
  exact le_trans (by linarith only [many,err] : η*L ≤ U.card - D*(m*ε))
    (frequency slow M.start.le initial finish tail)

end CutOverlaps.Step.Plane
