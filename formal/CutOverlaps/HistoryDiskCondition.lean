import CutOverlaps.HistoryDiskPrice

/-! Arbitrary public data c may choose the slot family, label
and suffix. The current marker must be uniform conditionally on
(c,x). The exterior prefix need not be independent of anything. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Disks
open Dictionary Cells Phase Ground
variable {A : Type*} {φ : A → ℂ → ℂ} {I : Set ℂ} {m s b E H F N : ℕ}
    {B : Fin s → List A} {a : List A} {J X : Type} {Y Z : Type*}
    {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]

variable [Finite X]

theorem Window.conditioned (o : Window φ I a B m b E H F)
    (μ : Measure O) [IsProbabilityMeasure μ]
    (j : O → Fin s) (x : O → X) (c : O → Z) (U S : O → List A)
    (W : Z → X → List A) (R : Z → X → J) (P : Cells O)
    (pos : 0 < s) (ge : m ≤ N) (fair : Route.Uniform μ j (fun u => (c u,x u)))
    (len : ∀ z v, (W z v ++ a).length ≤ b*m)
    (lab : ∀ z, Stable φ I a (W z) (R z) (E*m))
    (short : ∀ u, (encoded (U u) a (B (j u)) (W (c u) (x u)) (S u)).length ≤ H*N)
    (known : ∀ u v, v ∈ P.atPoint u → j v = j u ∧ c v = c u ∧ S v = S u)
    (diam : ∀ u v, v ∈ P.atPoint u →
      Close φ I (encoded (U v) a (B (j v)) (W (c v) (x v)) (S v))
        (encoded (U u) a (B (j u)) (W (c u) (x u)) (S u)) (period (F*N))) :
    entropy μ univ (label (fun u => R (c u) (x u))) P ≤
      Dictionary.price μ x / s + feeStamp m := by
  let tag := fun u => o.tag (j u) (W (c u) (x u))
  refine (Route.tagged μ _ P (label tag)).trans (add_le_add ?_ (stamp_cost μ tag))
  rw [le_div_iff₀' (Nat.cast_pos.mpr pos)]
  refine Route.posterior (e := fun z k t v => o.edge k (W z t) (W z v)) (R := R)
    μ fair (fun _ _ _ _ => o.loop _ _) (fun z => o.decoder _ _ (len z) (lab z)) ?_ ?_
  · intro u v h
    obtain ⟨jt,ct,st⟩ := known u v h.1
    have tags : o.tag (j v) (W (c v) (x v)) = o.tag (j u) (W (c u) (x u)) := h.2
    have obs := diam u v h.1
    rw [jt,ct] at tags
    rw [st,jt,ct] at obs
    exact ⟨jt,ct,o.recover N ge _ _ _ _ _ _ (len _ _) (len _ _) (short _) obs tags⟩
  intro u v h eq
  change R (c v) (x v) = R (c u) (x u)
  rw [(known u v h.1).2.1,eq]

end CutOverlaps.History.Disks
