import FiniteContacts.Cutset
import Mathlib.Tactic.Linarith

/-!
# The prefix replacements in Section 6

A success concerns the entire prefix class. The representative need not itself
continue along a surviving ray. Uniqueness is tested against *all* other successful
prefixes, before any height or slack restriction on the chosen one.
-/

namespace FiniteContacts.Wall

open Set

variable (W : Wall)

/-- Continuation probability events at the level of individual trees.
Only generations strictly after n are tested. -/
def Continues (c : ℝ) (n : ℕ) (x : Ray) : Prop :=
  ∃ y ∈ W.rays, Same n x y ∧ W.Tail c n y

def Successful (c : ℝ) (n : ℕ) (x : Ray) : Prop :=
  ∃ y, W.Legal c y ∧ Same n x y

/-- The other prefixes legal at c must fail there, including ties. -/
def RivalsFail (c : ℝ) (n : ℕ) (x : Ray) : Prop :=
  ∀ z, ¬ Same n x z → c ≤ W.ceiling n z → ¬ W.Continues c n z

def UniquePrefix (c : ℝ) (n : ℕ) (x : Ray) : Prop :=
  W.Successful c n x ∧ ∀ z, W.Successful c n z → Same n x z

/-- After replacing the chosen tail by a tail at its prefix ceiling.
The history test excludes equality up to and including b. -/
def Replacement (b n : ℕ) (x : Ray) : Prop :=
  W.Continues (W.ceiling n x) n x ∧ W.RivalsFail (W.ceiling n x) n x ∧
    ∀ i ≤ b, W.ceiling n x < W.price x i

variable {W} {b i n t : ℕ} {c r h : ℝ} {x y : Ray}

theorem Legal.successful (hx : W.Legal c x) (n : ℕ) : W.Successful c n x :=
  ⟨x, hx, Same.refl _ _⟩

theorem Legal.continues (hx : W.Legal c x) (n : ℕ) : W.Continues c n x :=
  ⟨x, hx.1, Same.refl _ _, hx.tail n⟩

theorem successful_iff :
    W.Successful c n x ↔ c ≤ W.ceiling n x ∧ W.Continues c n x := by
  constructor
  · rintro ⟨y, hy, hs⟩
    exact ⟨(hy.le_ceiling n).trans_eq (W.ceiling_same hs.symm),
      y, hy.1, hs, hy.tail n⟩
  · rintro ⟨hp, y, hy, hs, ht⟩
    exact ⟨y, splice hy hs hp ht, hs⟩

theorem unique_iff :
    W.UniquePrefix c n x ↔ W.Successful c n x ∧ W.RivalsFail c n x := by
  constructor
  · rintro ⟨hx, hu⟩
    exact ⟨hx, fun z hz hp ht => hz (hu z (successful_iff.mpr ⟨hp, ht⟩))⟩
  · rintro ⟨hx, hf⟩
    refine ⟨hx, fun z hz => ?_⟩
    by_contra hne
    obtain ⟨hp, ht⟩ := successful_iff.mp hz
    exact hf z hne hp ht

theorem UniquePrefix.through (hu : W.UniquePrefix c n x) (hy : W.Legal c y) :
    Same n x y := hu.2 y (hy.successful n)

/-- Every success at a shorter prefix extends to one at the longer level. -/
theorem UniquePrefix.ancestor (hu : W.UniquePrefix c n x) (hi : i ≤ n) :
    W.UniquePrefix c i x := by
  obtain ⟨y, hy, hs⟩ := hu.1
  refine ⟨⟨y, hy, hs.shorten hi⟩, ?_⟩
  rintro z ⟨a, ha, hza⟩
  exact ((hu.through ha).shorten hi).trans hza.symm

/-- A successful trial in the selected subtree inherits uniqueness on the whole
tree when all its other level-i prefixes fail. -/
theorem UniquePrefix.extend (hu : W.UniquePrefix c i x) (hs : W.Successful c n y)
    (localUnique : ∀ z ∈ W.rays, Same i x z → W.Tail c i z → Same n y z) :
    W.UniquePrefix c n y := by
  refine ⟨hs, ?_⟩
  rintro v ⟨z, hz, hvz⟩
  exact (localUnique z hz.1 (hu.through hz) (hz.tail i)).trans hvz.symm

theorem replacement_iff :
    W.Replacement b n x ↔ W.UniquePrefix (W.ceiling n x) n x ∧
      ∀ i ≤ b, W.ceiling n x < W.price x i := by
  constructor
  · rintro ⟨ht, hf, hp⟩
    exact ⟨unique_iff.mpr ⟨successful_iff.mpr ⟨le_rfl, ht⟩, hf⟩, hp⟩
  · rintro ⟨hu, hp⟩
    exact ⟨(successful_iff.mp hu.1).2, (unique_iff.mp hu).2, hp⟩

/-- A higher feasible ray would have to pass through the same prefix, where
the finite ceiling rules it out. -/
theorem UniquePrefix.optimal_at_ceiling (hu : W.UniquePrefix (W.ceiling n x) n x) :
    W.Optimal (W.ceiling n x) := by
  obtain ⟨z, hz, _⟩ := hu.1
  refine ⟨⟨z, hz⟩, fun r y hy => ?_⟩
  by_contra! hr
  have hs := hu.through (hy.lower hr.le)
  exact hr.not_ge ((hy.le_ceiling n).trans_eq (W.ceiling_same hs.symm))

theorem Replacement.optimal (hx : W.Replacement b n x) : W.Optimal (W.ceiling n x) :=
  (replacement_iff.mp hx).1.optimal_at_ceiling

/-- Every optimal ray passes through the replaced prefix and has the same
first equality in the indicated time interval. -/
theorem Replacement.locate (hx : W.Replacement b n x) :
    W.Optimal (W.ceiling n x) ∧
      ∃ t, b < t ∧ t ≤ n ∧ ∀ y, W.Legal (W.ceiling n x) y →
        Same n x y ∧ W.First (W.ceiling n x) y t := by
  obtain ⟨hu, hp⟩ := replacement_iff.mp hx
  obtain ⟨z, hz, hs⟩ := hu.1
  obtain ⟨i, hi, he⟩ := W.ceiling_attained n x
  obtain ⟨t, ht, hf⟩ := hz.first_le ((W.price_eq hs.symm hi).trans he.symm)
  have htn := ht.trans hi
  have hxfirst := hf.transport (hs.symm.shorten htn)
  have hbt : b < t := by
    by_contra! htb
    exact (hp t htb).ne hxfirst.1.symm
  refine ⟨hu.optimal_at_ceiling, t, hbt, htn, fun y hy => ?_⟩
  have hxy := hu.through hy
  exact ⟨hxy, hxfirst.transport (hxy.shorten htn)⟩

/-- No double counting at a fixed generation, even for tied ceilings. -/
theorem Replacement.same_prefix {b' : ℕ} (hx : W.Replacement b n x)
    (hy : W.Replacement b' n y) : Same n x y := by
  have hu := (replacement_iff.mp hx).1
  have hv := (replacement_iff.mp hy).1.1
  rw [hy.optimal.unique hx.optimal] at hv
  exact hu.2 y hv

theorem replacement_disjoint {b' : ℕ} (hne : ¬ Same n x y) :
    ¬ (W.Replacement b n x ∧ W.Replacement b' n y) :=
  fun h => hne (h.1.same_prefix h.2)

/-- No feasible ray at a parameter strictly above an attained optimum. -/
theorem Optimal.rivals (hc : W.Optimal c) (hr : c < r) (n : ℕ) (x : Ray) :
    W.RivalsFail r n x := by
  intro z _ hp ht
  have hs : W.Successful r n z := successful_iff.mpr ⟨hp, ht⟩
  obtain ⟨y, hy, _⟩ := hs
  exact hr.not_ge (hc.2 r y hy)

/-- On the no-contact event, at any fixed early level all optimal rays have
a common positive amount of early slack. The margin can depend on the tree. -/
theorem Optimal.early_margin (hc : W.Optimal c) (none : ¬ W.Contact c) (b : ℕ) :
    ∃ p, c < p ∧ ∀ x, W.Legal c x → p ≤ W.ceiling b x := by
  let L := {x | W.Legal c x}
  let U : L → Set Ray := fun y => cylinder b y.val
  have cover : L ⊆ ⋃ y, U y :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Same.refl _ _⟩
  obtain ⟨t, ht⟩ := (W.legal_compact c).elim_finite_subcover U
    (fun y => cylinder_open _ _) cover
  obtain ⟨x, hx⟩ := hc.1
  obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (ht hx)
  have ne : t.Nonempty := ⟨y, hy⟩
  let f : L → ℝ := fun z => W.ceiling b z.val
  refine ⟨t.inf' ne f, (Finset.lt_inf'_iff ne).mpr ?_, ?_⟩
  · intro z _
    have hz : W.Legal c z.val := z.property
    exact lt_ceiling fun i _ =>
      lt_of_le_of_ne (hz.2 i) (fun he => none ⟨z, hz, i, he.symm⟩)
  · intro v hv
    obtain ⟨z, hz, hvz⟩ := Set.mem_iUnion₂.mp (ht hv)
    exact (Finset.inf'_le f hz).trans_eq (W.ceiling_same (x := z.val) hvz)

/-- Before the probabilistic replacement, the chosen subtree needs to
survive only at its ceiling minus four window widths. -/
theorem Optimal.near_candidates (hc : W.Optimal c) (none : ¬ W.Contact c) (b : ℕ) :
    ∃ p, c < p ∧ ∀ (n : ℕ) (h : ℝ) (x : Ray), W.Legal c x →
      W.ceiling n x ≤ c + 4*h → c + 4*h < p →
      W.Continues (W.ceiling n x - 4*h) n x ∧ W.RivalsFail (W.ceiling n x) n x ∧
        ∀ i ≤ b, W.ceiling n x < W.price x i := by
  obtain ⟨p, hp, uniform⟩ := hc.early_margin none b
  refine ⟨p, hp, fun n h x hx hnear hsmall => ?_⟩
  have hlt : c < W.ceiling n x :=
    lt_ceiling fun i _ => lt_of_le_of_ne (hx.2 i) (fun e => none ⟨x, hx, i, e.symm⟩)
  exact ⟨(hx.lower (sub_le_iff_le_add.mpr hnear)).continues n, hc.rivals hlt n x,
    fun i hi => (hnear.trans_lt hsmall).trans_le ((uniform x hx).trans (W.ceiling_le x hi))⟩

/-- The other alternative works for every tested r in one whole interval,
with the same witness. No conditional independence is used here. -/
theorem Optimal.far_candidates (hc : W.Optimal c) (hx : W.Legal c x)
    (hh : 0 < h) (hfar : c + 4*h < W.ceiling n x) :
    ∀ r ∈ Set.Icc (c + h) (c + 2*h), r + 2*h ≤ W.ceiling n x ∧
      W.Continues (r - 2*h) n x ∧ W.RivalsFail r n x := by
  intro r hr
  obtain ⟨hl, hu⟩ := hr
  have hcr : c < r := (lt_add_of_pos_right _ hh).trans_le hl
  exact ⟨by linarith, (hx.lower (sub_le_iff_le_add.mpr hu)).continues n, hc.rivals hcr n x⟩

end FiniteContacts.Wall
