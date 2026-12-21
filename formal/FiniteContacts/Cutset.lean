import FiniteContacts.Paths

/-!
# Finite cutsets of first contacts

The probabilistic inputs are existence of one contact and the two fixed-parameter
implications at a price read from a single level. The proof below is deterministic.
A first-contact vertex is its generation together with its full prefix cylinder.
-/

namespace FiniteContacts.Wall

open Set

variable (W : Wall)

/-- At least one feasible ray has an equality at a finite tested generation. -/
def Contact (c : ℝ) : Prop :=
  ∃ x, W.Legal c x ∧ ∃ b, W.price x b = c

/-- A first contact only tests the indicated finite prefix. -/
def First (c : ℝ) (x : Ray) (n : ℕ) : Prop :=
  W.price x n = c ∧ ∀ i < n, c < W.price x i

/-- The strict inequalities preceding a first contact prevent nesting. -/
def firstVertices (c : ℝ) : Set (ℕ × Set Ray) :=
  {v | ∃ x, W.Legal c x ∧ W.First c x v.1 ∧ v.2 = cylinder v.1 x}

/-- The first-contact cylinders form a finite antichain meeting every legal ray
exactly once. One bound on the first generation works for all these rays. -/
structure Cutset (c : ℝ) : Prop where
  finite : (W.firstVertices c).Finite
  disjoint : (W.firstVertices c).PairwiseDisjoint Prod.snd
  meets : ∀ x, W.Legal c x → ∃! v, v ∈ W.firstVertices c ∧ x ∈ v.2
  bounded : ∃ N, ∀ x, W.Legal c x → ∃ n ≤ N, W.First c x n

/-- A switch retains the old wall through k and uses the stricter wall after k.
The admissible parameter interval is the open half-line below upper. -/
def Switch (upper c : ℝ) : Prop :=
  ∃ y, W.Legal c y ∧ ∃ k r, c < r ∧ r < upper ∧ W.Tail r k y

/-- The two subtree conclusions of Lemma 2.2, testing strictly after b.
The witness y can differ from x after b in either implication. -/
structure FixedAfter (upper c : ℝ) (b : ℕ) : Prop where
  raise : ∀ x ∈ W.rays, W.StrictTail c b x →
    ∃ y ∈ W.rays, Same b x y ∧ ∃ r, c < r ∧ W.Tail r b y
  switch : ∀ x ∈ W.rays, W.Tail c b x →
    ∃ y ∈ W.rays, Same b x y ∧ W.Tail c b y ∧
      ∃ k ≥ b, ∃ r, c < r ∧ r < upper ∧ W.Tail r k y

/-- Only prices witnessed at level b need to be tested. The ray witnessing
the price need not run through the subtree tested by FixedAfter. -/
def LevelInputs (upper : ℝ) : Prop :=
  ∀ b c, c < upper → (∃ z ∈ W.rays, W.price z b = c) → W.FixedAfter upper c b

variable {W} {x y : Ray} {b m n : ℕ} {c upper : ℝ}

theorem First.transport (hf : W.First c x n) (hs : Same n x y) : W.First c y n := by
  refine ⟨(W.price_eq hs.symm le_rfl).trans hf.1, fun i hi => ?_⟩
  exact (hf.2 i hi).trans_eq (W.price_eq hs hi.le)

theorem First.unique (hf : W.First c x n) (hg : W.First c x m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim ((hg.2 n h).ne hf.1.symm)
  · exact h
  · exact False.elim ((hf.2 m h).ne hg.1.symm)

/-- Extract the earliest equality, retaining the bound given by any known hit. -/
theorem Legal.first_le (hx : W.Legal c x) (hb : W.price x b = c) :
    ∃ n ≤ b, W.First c x n := by
  classical
  have h : ∃ i, W.price x i = c := ⟨b, hb⟩
  exact ⟨Nat.find h, Nat.find_min' h hb, Nat.find_spec h,
    fun i hi => lt_of_le_of_ne (hx.2 i) (Ne.symm (Nat.find_min h hi))⟩

theorem firstVertices_eq_of_common_ray {v u : ℕ × Set Ray}
    (hv : v ∈ W.firstVertices c) (hu : u ∈ W.firstVertices c)
    (hx : x ∈ v.2) (hy : x ∈ u.2) : v = u := by
  obtain ⟨a, _, ha, ea⟩ := hv
  obtain ⟨d, _, hd, ed⟩ := hu
  rw [ea] at hx
  rw [ed] at hy
  have hax : Same v.1 a x := hx
  have hdx : Same u.1 d x := hy
  have he := (ha.transport hax).unique (hd.transport hdx)
  exact Prod.ext he (by
    rw [ea, ed, hax.cylinder_eq, hdx.cylinder_eq, he])

theorem firstVertices_disjoint (W : Wall) (c : ℝ) :
    (W.firstVertices c).PairwiseDisjoint Prod.snd := by
  intro v hv u hu hne
  exact Set.disjoint_left.mpr fun _ hx hy =>
    hne (firstVertices_eq_of_common_ray hv hu hx hy)

/-- The open cylinders are disjoint even as subsets of the ambient space.
Hence every cylinder is forced to occur in a finite subcover. -/
theorem cutset_of_first (hall : ∀ x, W.Legal c x → ∃ n, W.First c x n) :
    W.Cutset c := by
  let S := W.firstVertices c
  let U : S → Set Ray := fun v => v.val.2
  have ho : ∀ v, IsOpen (U v) := by
    intro v
    obtain ⟨x, _, _, he⟩ := v.property
    change IsOpen v.val.2
    rw [he]
    exact cylinder_open _ _
  have cover : {x | W.Legal c x} ⊆ ⋃ v, U v := by
    intro x hx
    obtain ⟨n, hn⟩ := hall x hx
    have hv : (n, cylinder n x) ∈ S := ⟨x, hx, hn, rfl⟩
    exact mem_iUnion.mpr ⟨⟨_, hv⟩, Same.refl _ _⟩
  obtain ⟨t, ht⟩ := (W.legal_compact c).elim_finite_subcover U ho cover
  have hfin : S.Finite := by
    refine (t.finite_toSet.image (fun v : S => v.val)).subset ?_
    intro v hv
    have hv' : v ∈ W.firstVertices c := hv
    obtain ⟨x, hx, _, he⟩ := hv'
    have hxv : x ∈ v.2 := by
      rw [he]
      exact Same.refl _ _
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨u, hu, firstVertices_eq_of_common_ray u.property hv hxu hxv⟩
  refine ⟨hfin, W.firstVertices_disjoint c, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv⟩ := mem_iUnion.mp (cover hx)
    refine ⟨v.val, ⟨v.property, hv⟩, ?_⟩
    exact fun u hu => firstVertices_eq_of_common_ray hu.1 v.property hu.2 hv
  · obtain ⟨N, hN⟩ := (hfin.image Prod.fst).bddAbove
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hall x hx
    have hv : (n, cylinder n x) ∈ S := ⟨x, hx, hn, rfl⟩
    exact ⟨n, hN ⟨_, hv, rfl⟩, hn⟩

/-- The gain on the new tail is capped by the finite prefix's strict slack. -/
theorem raise_of_strict (hf : W.FixedAfter upper c b) (hx : x ∈ W.rays)
    (hs : ∀ i, c < W.price x i) : ∃ r, c < r ∧ ∃ y, W.Legal r y := by
  obtain ⟨y, hy, hp, r, hr, ht⟩ := hf.raise x hx (fun i _ => hs i)
  have hc : c < W.ceiling b x := lt_ceiling fun i _ => hs i
  refine ⟨min (W.ceiling b x) r, lt_min hc hr, y, splice hy hp (min_le_left _ _) ?_⟩
  exact fun i hi => (min_le_right _ _).trans (ht i hi)

/-- This applies to every legal ray, including one in a different level-b
subtree from the ray which supplied the price. -/
theorem first_of_fixed (hc : W.Optimal c) (hf : W.FixedAfter upper c b)
    (hx : W.Legal c x) : ∃ n, W.First c x n := by
  by_cases hit : ∃ i, W.price x i = c
  · obtain ⟨i, hi⟩ := hit
    obtain ⟨n, _, hn⟩ := hx.first_le hi
    exact ⟨n, hn⟩
  · have hs : ∀ i, c < W.price x i :=
      fun i => lt_of_le_of_ne (hx.2 i) (fun e => hit ⟨i, e.symm⟩)
    obtain ⟨r, hr, y, hy⟩ := raise_of_strict hf hx.1 hs
    exact False.elim (hr.not_ge (hc.2 r y hy))

/-- The switch can preserve any specified feasible prefix through level b. -/
theorem switch_through (hf : W.FixedAfter upper c b) (hx : W.Legal c x) :
    ∃ y, W.Legal c y ∧ Same b x y ∧
      ∃ k ≥ b, ∃ r, c < r ∧ r < upper ∧ W.Tail r k y := by
  obtain ⟨y, hy, hp, ht, hs⟩ := hf.switch x hx.1 (hx.tail b)
  exact ⟨y, splice hy hp (hx.le_ceiling b) ht, hp, hs⟩

/-- Section 6.3 from a single contact and the finite-history input. -/
theorem from_one_contact (hc : W.Optimal c) (hu : c < upper)
    (levels : W.LevelInputs upper) (hit : W.Contact c) :
    W.Cutset c ∧ W.Switch upper c := by
  obtain ⟨x, hx, b, hb⟩ := hit
  have hf := levels b c hu ⟨x, hx.1, hb⟩
  obtain ⟨y, hy, _, k, _, hk⟩ := switch_through hf hx
  exact ⟨cutset_of_first (fun _ h => first_of_fixed hc hf h), y, hy, k, hk⟩

/-- A feasible non-maximal parameter can use a stronger feasible ray directly.
Only interior optima need the contact input. -/
theorem switch_on_survival (levels : W.LevelInputs upper)
    (contacts : ∀ r, r < upper → W.Optimal r → W.Contact r)
    (hu : c < upper) (survives : ∃ x, W.Legal c x) : W.Switch upper c := by
  by_cases h : ∀ r y, W.Legal r y → r ≤ c
  · have hc : W.Optimal c := ⟨survives, h⟩
    exact (from_one_contact hc hu levels (contacts c hu hc)).2
  · push Not at h
    obtain ⟨r, y, hy, hr⟩ := h
    obtain ⟨a, ha, hb⟩ := exists_between (lt_min hr hu)
    exact ⟨y, hy.lower hr.le, 0, a, ha, (lt_min_iff.mp hb).2,
      (hy.lower (lt_min_iff.mp hb).1.le).tail 0⟩

end FiniteContacts.Wall
