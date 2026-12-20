import HolomorphicOverlaps.PlanePredecessor

/-!
# Converting the input filtration into genuine transitions
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard

variable {ι I U : Type*} [Fintype I] [DecidableEq I] [DecidableEq U]
  {w₀ : I → ℝ} {E : I → Prop} {p q : I → I} {C N : Cut I}

structure Reveal (w₀ : I → ℝ) (p q : I → I) (U : Type*) [DecidableEq U] where
  symbol : I → U
  law : U → ℝ
  positive : ∀ u, 0 < law u
  independent : ∀ u x, joint w₀ symbol p u x = law u * aggregate p w₀ x
  refines : ∀ i j, q i = q j → symbol i = symbol j ∧ p i = p j

theorem Reveal.transition [Nonempty I] (t : Reveal w₀ p q U)
    (hC : C.past = p) (hN : N.past = q)
    (hb : ∀ i, E i → ∀ j, E j → t.symbol i = t.symbol j → N.label i = N.label j →
      C.label i = C.label j) :
    ∃ T : Transition w₀ E C N U, T.symbol = t.symbol ∧ T.q = t.law := by
  have : Nonempty U := Nonempty.map t.symbol inferInstance
  obtain ⟨f, hf⟩ := factor (fun _ => True) q (fun i => (t.symbol i, p i))
    (fun i _ j _ h => Prod.ext (t.refines i j h).1 (t.refines i j h).2)
  obtain ⟨g, hg⟩ := factor E (fun i => (t.symbol i, N.label i)) C.label
    (fun i hi j hj h => hb i hi j hj (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  refine ⟨⟨t.symbol, t.law, t.positive, ?_, ⟨f, ?_⟩, fun u x => g (u, x), hg⟩, rfl, rfl⟩
  · rw [hC]
    exact t.independent
  · rw [hN, hC]
    exact fun i => hf i trivial

end HolomorphicOverlaps.History
