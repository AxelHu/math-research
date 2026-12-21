import FiniteContacts.Cutset
import FiniteContacts.Charges
import Mathlib.MeasureTheory.Measure.Real

/-!
# Almost sure first contacts from the integrated estimates

The distribution charged in every window is that of the earliest equality among
all optimal rays of a single tree. A countable cover of the parameter region
suffices for simultaneous conclusions. There is no selection of a random ray.
-/

namespace FiniteContacts

open MeasureTheory Set

namespace Wall

variable (W : Wall)

/-- Contact at a specified time, without requiring the ray to be unique. -/
def Hit (c : ℝ) (t : ℕ) : Prop :=
  ∃ x, W.Legal c x ∧ W.price x t = c

/-- The earliest time among all contacts of all optimal rays of this tree. -/
def Earliest (t : ℕ) : Prop :=
  ∃ c, W.Optimal c ∧ W.Hit c t ∧ ∀ i < t, ¬ W.Hit c i

theorem exists_earliest_iff :
    (∃ t, W.Earliest t) ↔ ∃ c, W.Optimal c ∧ W.Contact c := by
  classical
  constructor
  · rintro ⟨t, c, hc, ⟨x, hx, he⟩, _⟩
    exact ⟨c, hc, x, hx, t, he⟩
  · rintro ⟨c, hc, x, hx, t, he⟩
    have h : ∃ i, W.Hit c i := ⟨t, x, hx, he⟩
    exact ⟨Nat.find h, c, hc, Nat.find_spec h, fun _ hi => Nat.find_min h hi⟩

theorem Earliest.unique {W : Wall} {s t : ℕ} (hs : W.Earliest s) (ht : W.Earliest t) :
    s = t := by
  obtain ⟨a, ha, hsa, hbefore⟩ := hs
  obtain ⟨b, hb, htb, hearlier⟩ := ht
  obtain rfl := ha.unique hb
  exact le_antisymm (le_of_not_gt fun h => hbefore t h htb)
    (le_of_not_gt fun h => hearlier s h hsa)

end Wall

variable {Ω : Type*} (tree : Ω → Wall)

/-- The finite part of the first-contact time distribution. The missing
mass may include trees without an optimum or without any contact. -/
def firstEvent (t : ℕ) : Set Ω := {ω | (tree ω).Earliest t}

/-- The event B_I in Section 6.2. Only one optimal ray needs to have a hit
to exclude this event. -/
def badEvent (I : Set ℝ) : Set Ω :=
  {ω | ∃ c ∈ I, (tree ω).Optimal c ∧ ¬ (tree ω).Contact c}

theorem firstEvent_disjoint (s : Set ℕ) : s.PairwiseDisjoint (firstEvent tree) := by
  intro i _ j _ hne
  exact Set.disjoint_left.mpr fun _ hi hj => hne (Wall.Earliest.unique hi hj)

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Distinct times cannot charge one tree twice. No assumption of independence
between trials or windows is needed. -/
theorem firstEvent_summable (hm : ∀ t, MeasurableSet (firstEvent tree t)) :
    Summable (fun t => μ.real (firstEvent tree t)) := by
  refine summable_of_sum_le (c := 1) (fun _ => measureReal_nonneg) ?_
  intro s
  rw [← measureReal_biUnion_finset (μ := μ) (s := s)
    (firstEvent_disjoint tree _) (fun t _ => hm t)]
  exact measureReal_le_one

/-- The three integrated estimates on one parameter piece. H and U are
nonnegative scalar integrals. The probabilities on the right of Pay and on
the left of Reduction refer to this same random tree. -/
structure Integrated (I : Set ℝ) (P : Charges) : Prop where
  growth : P.Growth
  pay : P.Pay (fun i => μ.real (⋃ t ∈ P.window i, firstEvent tree t))
  split : P.Split
  reduction : P.Reduction (μ.real (badEvent tree I))

variable {tree μ} {I : Set ℝ} {P : Charges} {upper : ℝ}

/-- No contact has probability zero on the parameter piece. -/
theorem Integrated.bad_null (h : Integrated tree μ I P)
    (hm : ∀ t, MeasurableSet (firstEvent tree t)) :
    μ (badEvent tree I) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  exact Charges.bad_eq_zero h.growth h.pay h.split h.reduction measureReal_nonneg
    (fun _ => measureReal_nonneg) (firstEvent_summable tree μ hm)
    (fun i => measureReal_biUnion_finset_le (P.window i) (firstEvent tree))

/-- The exceptional set is removed on the entire parameter piece at once. -/
theorem Integrated.ae_contact (h : Integrated tree μ I P)
    (hm : ∀ t, MeasurableSet (firstEvent tree t)) :
    ∀ᵐ ω ∂μ, ∀ c ∈ I, (tree ω).Optimal c → (tree ω).Contact c := by
  rw [ae_iff]
  refine measure_mono_null ?_ (h.bad_null hm)
  intro ω hω
  by_contra he
  exact hω fun c hc ho => by_contra fun hn => he ⟨c, hc, ho, hn⟩

/-- Exhaust the open half-line by countably many parameter pieces. Each
piece can use its own constants, good times, and integration interval. -/
theorem ae_interior_contact {pieces : ℕ → Set ℝ}
    (cover : ∀ c < upper, ∃ j, c ∈ pieces j)
    (hm : ∀ t, MeasurableSet (firstEvent tree t))
    (est : ∀ j, ∃ P, Integrated tree μ (pieces j) P) :
    ∀ᵐ ω ∂μ, ∀ c < upper, (tree ω).Optimal c → (tree ω).Contact c := by
  have hall : ∀ᵐ ω ∂μ, ∀ j, ∀ c ∈ pieces j, (tree ω).Optimal c → (tree ω).Contact c := by
    refine ae_all_iff.mpr fun j => ?_
    obtain ⟨_, h⟩ := est j
    exact h.ae_contact hm
  filter_upwards [hall] with ω h
  intro c hc
  obtain ⟨j, hj⟩ := cover c hc
  exact h j c hj

/-- Combine the integrated bounds with the two fixed-parameter implications
on the price lists of each level. Both conclusions hold on the same event. -/
theorem ae_cutset_and_switch {pieces : ℕ → Set ℝ}
    (cover : ∀ c < upper, ∃ j, c ∈ pieces j)
    (hm : ∀ t, MeasurableSet (firstEvent tree t))
    (est : ∀ j, ∃ P, Integrated tree μ (pieces j) P)
    (levels : ∀ᵐ ω ∂μ, (tree ω).LevelInputs upper) :
    ∀ᵐ ω ∂μ,
      (∀ c < upper, (tree ω).Optimal c → (tree ω).Cutset c ∧ (tree ω).Switch upper c) ∧
      (∀ c < upper, (∃ x, (tree ω).Legal c x) → (tree ω).Switch upper c) := by
  filter_upwards [ae_interior_contact cover hm est, levels] with ω hits hl
  exact ⟨fun c hc ho => Wall.from_one_contact ho hc hl (hits c hc ho),
    fun _ hc => Wall.switch_on_survival hl hits hc⟩

end FiniteContacts
