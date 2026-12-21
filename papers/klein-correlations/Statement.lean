import KleinCorrelations

/-!
# Principal formal statements

The first lower bound takes the antipodal path as input. The game
statements use only local observables and a cancelling certificate.
The final statement concerns subgroups of a four-factor product.
-/

open KleinCorrelations Real

section Abstract

variable {X E : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (U : X → Module.End ℝ E) (hU : ∀ x, Preserves (U x))
    (v : E) (hv : ‖v‖ = 1) (w : List X) (hend : (w.map U).prod v = -v) :
    ∃ d ∈ admissible (fun x => w.count x), cost μ d ≤ opLoss μ U v :=
  angular_lower μ hμ U hU v hv w hend _ (fun _ => rfl)

end Abstract

section Games

variable {X J Q : Type*} [Fintype X] [Fintype J] [DecidableEq X]
    (L : J → X → Q) (b r : X → ℤ) (μ : X → ℝ)

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hμ : ∀ x, 0 ≤ μ x) (S : ComplexStrategy J Q E)
    (w : List X) (hw : OrderedLift L r w) (ho : Odd (∑ x, r x * b x))
    (β : ℝ) (hβ : ∀ x ∈ w, β ≤ μ x) :
    β * sin (π / (2 * (w.length : ℝ))) ^ 2 ≤ complexLoss L b μ S :=
  word_bound L b μ hμ S w hw.erases (hw.odd b ho) β hβ

variable [DecidableEq J] [DecidableEq Q]

example (hμ : ∀ x, 0 ≤ μ x) (hr : Balanced L r)
    (ho : Odd (∑ x, r x * b x)) (θ : J → Q → ℝ)
    (β : ℝ) (hβ : ∀ x, r x ≠ 0 → β ≤ μ x) :
    β * sin (π / (2 * (total (fun x => (r x).natAbs) : ℝ))) ^ 2 ≤ phaseLoss L b μ θ :=
  phase_bound b μ hμ hr ho θ β hβ

example (hμ : ∀ x, 0 ≤ μ x) (hr : IntegralLine L r)
    (ho : Odd (∑ x, r x * b x)) :
    ∃ a : ℝ, IsLeast (cost μ '' admissible (fun x => (r x).natAbs)) a ∧
      IsLeast (Set.range (phaseLoss L b μ)) a :=
  phase_exact b μ hμ hr ho

variable [Nonempty J]

example (θ : J → Q → ℝ) :
    complexLoss L b μ (GHZ.complexStrategy θ) = phaseLoss L b μ θ :=
  GHZ.complex_loss_eq L b μ θ

example (hμ : ∀ x, 0 ≤ μ x) (hr : IntegralLine L r)
    (w : List X) (hw : OrderedLift L r w) (hl : w.length = ∑ x, (r x).natAbs)
    (ho : Odd (∑ x, r x * b x)) :
    ∃ a : ℝ, IsLeast (cost μ '' admissible (fun x => (r x).natAbs)) a ∧
      IsLeast (commutingLosses L b μ) a ∧ IsLeast (Set.range (phaseLoss L b μ)) a ∧
      ∃ θ, complexLoss L b μ (GHZ.complexStrategy θ) = a :=
  weighted_value L b r μ hμ hr w (hw.exactWord hl) ho

example (hr : IntegralLine L r)
    (w : List X) (hw : OrderedLift L r w) (hl : w.length = ∑ x, (r x).natAbs)
    (ho : Odd (∑ x, r x * b x)) :
    CommonMinimum L b (law (fun x => (r x).natAbs))
      (sin (π / (2 * (total (fun x => (r x).natAbs) : ℝ))) ^ 2) :=
  length_value L b r hr w (hw.exactWord hl) ho

end Games

section Groups

open scoped commutatorElement

example {G : Type*} [Group G] {N P : Subgroup G} [N.Normal]
    (join : N ⊔ P = ⊤) (meet : N ⊓ P = ⊥) :
    N ⊓ third (⊤ : Subgroup G) = ⁅⁅N, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ :=
  split_third join meet

example {I : Type*} [Finite I] [DecidableEq I] {F : I → Type*} [∀ i, Group (F i)]
    {H : Subgroup (∀ i, F i)} [Subdirect H] {i j k l : I}
    (cover : ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l)
    (hi : PairConditions H i j k l) (hj : PairConditions H j i k l)
    (hk : PairConditions H k l i j) (hl : PairConditions H l k i j) :
    H ⊓ Subgroup.pi Set.univ (fun t => third (⊤ : Subgroup (F t))) ≤ ⁅H,H⁆ :=
  four_player_removal cover hi hj hk hl

end Groups
