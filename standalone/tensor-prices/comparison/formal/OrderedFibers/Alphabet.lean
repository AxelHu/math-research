module

public import OrderedFibers.Improved

@[expose] public section

/-!
# Only the observed answer alphabet matters

Recoding each player's answers by a finite alphabet preserves tests
on arbitrary tuples and free cancellation. This removes any finiteness
assumption on the ambient answer type.
-/

noncomputable section
namespace OrderedPhases.Power.Fibers

variable {X J D E I : Type} {L : J → X → D} {R : J → X → E}

def Recodes (L : J → X → D) (R : J → X → E) : Prop :=
  ∀ j, ∃ f : D → E, ∀ x, R j x = f (L j x)

theorem Recodes.simulates (h : Recodes L R) : Simulates L R := fun j => ⟨j,h j⟩

theorem Recodes.strings (h : Recodes L R) (I : Type) :
    Recodes (jointReadouts (I := I) L) (jointReadouts R) := by
  intro j
  obtain ⟨f, hf⟩ := h j
  exact ⟨fun z i => f (z i), fun x => funext fun i => hf (x i)⟩

variable [Fintype X] [Fintype J]

theorem Recodes.value_le (h : Recodes L R) (μ : Law X) (q : X → Circle) :
    value R μ q ≤ value L μ q := by
  choose r hr using h
  have : Nonempty (J → E → Ball) := ⟨fun _ _ => neutral⟩
  apply ciSup_le
  intro f
  have he : payoff R μ q f = payoff L μ q (fun j d => f j (r j d)) := by
    simp only [payoff, hr]
  rw [he]
  exact test_le _ _ _ _

theorem Recodes.uniform (h : Recodes L R) (g : Recodes R L) {τ : ℝ}
    (hu : Uniform R τ) : Uniform L τ := by
  obtain ⟨θ, hp, hb, hi⟩ := hu
  refine ⟨θ, hp, hb, ?_⟩
  intro I _ _ μ q hm
  have hv (i : I) : value L (μ i) (q i) = value R (μ i) (q i) :=
    le_antisymm (g.value_le _ _) (h.value_le _ _)
  have hj : joint L μ q = joint R μ q :=
    le_antisymm ((g.strings I).value_le _ _) ((h.strings I).value_le _ _)
  simp only [hv, hj]
  exact hi I μ q hm

omit [Fintype X] [Fintype J] in
theorem finite_alphabet [Nonempty D] (L : J → X → D) :
    ∃ R : J → X → Option X, Recodes L R ∧ Recodes R L := by
  classical
  let encode := fun j d => if h : ∃ x, L j x = d then some h.choose else none
  let R := fun j x => encode j (L j x)
  refine ⟨R, fun j => ⟨encode j, fun _ => rfl⟩, ?_⟩
  intro j
  obtain ⟨d⟩ := ‹Nonempty D›
  refine ⟨fun o => Option.elim o d (L j), fun x => ?_⟩
  have h : ∃ y, L j y = L j x := ⟨x,rfl⟩
  simp only [R, encode, dite_eq_left h, Option.elim_some]
  exact h.choose_spec.symm

theorem uniform_any [DecidableEq X] [DecidableEq D] (hl : Lifts L)
    {τ : ℝ} (ht : 0 < τ) : Uniform L τ := by
  cases isEmpty_or_nonempty D with
  | inl h =>
    let : Fintype D := Fintype.ofIsEmpty
    exact uniform_of_lifts τ L hl ht
  | inr h =>
    obtain ⟨R, hf, hg⟩ := finite_alphabet L
    exact hf.uniform hg (uniform_of_lifts τ R (hf.simulates.lifts hg.simulates hl) ht)

end OrderedPhases.Power.Fibers
