import SharpChain.ProbabilityWitness

/-! Upper bounds on arbitrary finite measures carried by a finite set,
with exact attainment by a probability measure on a finite lattice.
The same least constant works with any total-mass restriction admitting 1. -/

noncomputable section
namespace SharpChain.Profile

open MeasureTheory Sample
open scoped Classical

abbrev Test := ∀ (α : Type) [Lattice α] [OrderBot α] [OrderTop α],
  (α → ℕ) → Finset α → (α → ℝ) → Prop

def LawEstimate (C : Test) (d : ℕ) (mass : ℝ → Prop) (D : ℝ) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] [Lattice α] [OrderBot α] [OrderTop α]
    (r : α → ℕ) (μ : Measure α) [IsFiniteMeasure μ] (S : Finset α),
    MeasurableSet (orderedEvent α) → StrictMono r → r ⊤ - r ⊥ = d →
    mass (μ.real Set.univ) → Carried μ S → C α r S (atom μ) →
    chainDistance μ ^ 2 ≤ D * (μ.prod μ).real (crossings α)

def LawExample (C : Test) (d : ℕ) (D : ℝ) : Prop :=
  ∃ W c, ∃ U : Witness W d c D, U.ProbAttained ∧
    ∀ w, (∀ x ∈ U.S, 0 < w x) → C U.carrier U.r U.S w

def LawSharp (C : Test) (d : ℕ) (D : ℝ) : Prop :=
  0 < D ∧ (∀ mass : ℝ → Prop, mass 1 → IsLeast {z | LawEstimate C d mass z} D) ∧
    LawExample C d D

variable {C : Test} {d c : ℕ} {D z : ℝ} {mass : ℝ → Prop} {W : ℕ → ℕ}

theorem LawExample.lower (e : LawExample C d D) (hm : mass 1)
    (h : LawEstimate C d mass z) : D ≤ z := by
  obtain ⟨W,c,U,he,hc⟩ := e
  letI : MeasurableSpace U.carrier := ⊤
  obtain ⟨μ,ho,hp,hs,hw,hP,hd,_⟩ := he
  haveI : IsProbabilityMeasure μ := hp
  have hr : U.r ⊤ - U.r ⊥ = d := by rw [U.high,U.low,Nat.sub_zero]
  have hb := h U.carrier U.r μ U.S ho U.strict hr (by rwa [probReal_univ]) hs (hc _ hw)
  rw [hd] at hb
  exact le_of_mul_le_mul_right hb hP

theorem LawSharp.of_upper (hp : 0 < D) (e : LawExample C d D)
    (h : LawEstimate C d (fun _ => True) D) : LawSharp C d D := by
  refine ⟨hp,?_,e⟩
  intro mass hm
  refine ⟨?_,fun _ hz => e.lower hm hz⟩
  exact fun α _ _ _ _ r μ _ S ho hr he _ hs hc => h α r μ S ho hr he trivial hs hc

theorem Witness.positive_count (U : Witness W d c D) {w : U.carrier → ℝ}
    (hw : ∀ x ∈ U.S, 0 < w x) : (internalSupport U.S w).card = c := by
  have he : internalSupport U.S w = internalSupport U.S U.w := by
    ext x
    simp only [internalSupport, Finset.mem_filter]
    exact and_congr_right fun hx => by rw [iff_true_intro (hw x hx),iff_true_intro (U.pos x hx)]
  rw [he,U.inside_card]

theorem Witness.level_count (U : Witness W d c D) (w : U.carrier → ℝ)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j < d) :
    (positiveLevel U.S U.r w (U.r ⊥ + j)).card ≤ W j := by
  rw [U.low,Nat.zero_add]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (U.width j hj hj')

end SharpChain.Profile
