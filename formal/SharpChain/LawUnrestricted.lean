import SharpChain.LawAmbient

/-! Sharpness for all finite measures on bounded join semilattices.
The lower witnesses are probability measures on finite lattices. -/

noncomputable section
namespace SharpChain.Profile

open MeasureTheory Sample SharpChain.Separation
open scoped Classical

def UniversalMeasures (d : ℕ) (mass : ℝ → Prop) (D : ℝ) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] [SemilatticeSup α] [OrderBot α] [OrderTop α]
    (r : α → ℕ) (μ : Measure α) [IsFiniteMeasure μ],
    MeasurableSet (orderedEvent α) → StrictMono r → r ⊤ - r ⊥ = d →
    mass (μ.real Set.univ) →
    chainDistance μ ^ 2 ≤ D * (μ.prod μ).real (crossings α)

variable {d : ℕ} {mass : ℝ → Prop} {D : ℝ}

theorem UniversalMeasures.on_finite (h : UniversalMeasures d mass D) (C : Test) :
    LawEstimate C d mass D :=
  fun α _ _ _ _ r μ _ _ ho hr hd hm _ _ => h α r μ ho hr hd hm

theorem measure_sharp_least (hd : 2 ≤ d) (hm : mass 1) :
    IsLeast {z | UniversalMeasures d mass z} (Path.sharp d) := by
  constructor
  · intro α _ _ _ _ r μ _ ho hr he _
    subst d
    exact sharp_measure μ ho hr hd
  intro z hz
  by_contra! h
  obtain ⟨n,c,hle,hs⟩ := approach_sharp hd h
  exact hle.not_ge ((hs.law.2.1 mass hm).2 (UniversalMeasures.on_finite hz _))

theorem measure_sharp_finite (hd : 2 ≤ d) (hm : mass 1) :
    IsLeast {z | LawEstimate (fun _ _ _ _ _ _ _ => True) d mass z} (Path.sharp d) := by
  constructor
  · exact UniversalMeasures.on_finite (measure_sharp_least hd hm).1 (fun _ _ _ _ _ _ _ => True)
  intro z hz
  by_contra! h
  obtain ⟨n,c,hle,hs⟩ := approach_sharp hd h
  apply hle.not_ge
  apply (hs.law.2.1 mass hm).2
  exact fun α _ _ _ _ r μ _ S ho hr he hM hS _ => hz α r μ S ho hr he hM hS trivial

variable {α : Type*} [MeasurableSpace α] [Lattice α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} {μ : Measure α} [IsFiniteMeasure μ] {S : Finset α}

theorem Carried.deficit (h : Carried μ S) (ho : MeasurableSet (orderedEvent α))
    (hr : StrictMono r) (hd : 2 ≤ r ⊤ - r ⊥) :
    chainDistance μ ^ 2 ≤
      (Path.sharp (r ⊤ - r ⊥) - (singleCount (r ⊤ - r ⊥):ℝ)/↑(max 9600 S.card)) *
        (μ.prod μ).real (crossings α) := by
  haveI := singletons ho
  obtain ⟨K,_,hc,_,hb⟩ := finite_deficit hr hd S (atom_nonneg μ)
  exact h.bound hc hb

theorem Carried.strict (h : Carried μ S) (ho : MeasurableSet (orderedEvent α))
    (hr : StrictMono r) (hd : 2 ≤ r ⊤ - r ⊥) (hne : r ⊤ - r ⊥ ≠ 3)
    (hp : 0 < (μ.prod μ).real (crossings α)) :
    chainDistance μ ^ 2 < Path.sharp (r ⊤ - r ⊥) * (μ.prod μ).real (crossings α) := by
  have ha : 0 < singleCount (r ⊤-r ⊥) := by unfold singleCount; omega
  have hn : 0 < max 9600 S.card := by omega
  exact (h.deficit ho hr hd).trans_lt
    (mul_lt_mul_of_pos_right (sub_lt_self _ (by positivity)) hp)

/-- Finite-support attainment of the unrestricted constant at positive
incomparability probability occurs exactly in span three. -/
theorem finite_attainment_iff (hd : 2 ≤ d) :
    (∃ (β : Type) (_ : MeasurableSpace β) (_ : Lattice β) (_ : OrderBot β) (_ : OrderTop β)
      (r : β → ℕ) (μ : Measure β) (T : Finset β),
      StrictMono r ∧ r ⊤ - r ⊥ = d ∧ Reaches μ T (Path.sharp d)) ↔ d = 3 := by
  constructor
  · rintro ⟨β,_,_,_,_,r,μ,T,hr,he,ho,hp,hs,_,hP,hD,_⟩
    haveI : IsProbabilityMeasure μ := hp
    subst d
    by_contra hne
    exact (hs.strict ho hr hd hne hP).ne hD
  rintro rfl
  obtain ⟨W,c,U,hu,_⟩ := rank_three_attained.law.2.2
  letI : MeasurableSpace U.carrier := ⊤
  obtain ⟨μ,hμ⟩ := hu
  exact ⟨U.carrier,_,_,_,_,U.r,μ,U.S,U.strict,by rw [U.high,U.low,Nat.sub_zero],hμ⟩

end SharpChain.Profile
