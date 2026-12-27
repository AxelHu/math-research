import Retained

/-!
# Counting witnesses and recovering the second score

For a compatible base family, the size of the search is controlled by
the rank left in the direction space at the chosen active state. A
second score requires two distinct families above the base. Tied
families count separately. We do not assume that any pair realizes
the infimum defining the limiting second score.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Census

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s : ℕ}

open Scheme

/-! ## Cardinality at the actual remaining rank -/

/-- The dimension left at the observed state, before any tests. -/
def width (s : ℕ) (T : Candidate p S) :=
  finrank ℝ (p.room S.Y s).direction - height s T

/-- Number of subsets of size at most d in an N-entry table. -/
def budget (N d : ℕ) := ∑ i ∈ Finset.range (min d N + 1), N.choose i

theorem test_count (A : Type*) [Fintype A] (n k : ℕ) :
    (tests A n k).card = k^2 * (Fintype.card A)^(2*n) := by
  change ((Finset.range k ×ˢ Finset.range k) ×ˢ (Finset.univ : Finset (Word A n × Word A n))).card = _
  simp only [Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_prod,
    Word,Fintype.card_fun,Fintype.card_fin,two_mul,pow_add,sq]

section FiniteSearch
omit [Nonempty A]

/-- The list injects into the collection of small subsets of the finite
table. A test uses an ordered pair of words and an
ordered pair of endpoint labels in the box. -/
theorem choices_bound (hs : s ∈ p.active) (T : Candidate p S) (n k : ℕ) :
    (choices s T n k).ncard ≤ budget (k^2 * (Fintype.card A)^(2*n)) (width s T) := by
  let t := tests A n k
  let sizes := Finset.range (min (width s T) t.card + 1)
  let lists := sizes.biUnion (fun i => Finset.powersetCard i t)
  have reps : ∀ X ∈ choices s T n k, ∃ F ∈ lists, IsLeast (pool T hit F) X := by
    rintro X ⟨F,sub,size,least⟩
    have incl : F ⊆ t := fun _ hi => inside (sub hi)
    have cap : height s X ≤ finrank ℝ (p.room S.Y s).direction :=
      Submodule.finrank_mono (X.property.inside s hs)
    have rank : F.card ≤ width s T := by unfold width; omega
    have small : F.card ∈ sizes := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_min rank (Finset.card_le_card incl)))
    exact ⟨F,Finset.mem_biUnion.mpr ⟨F.card,small,Finset.mem_powersetCard.mpr ⟨incl,rfl⟩⟩,least⟩
  choose! code mem least using reps
  have inj : InjOn code (choices s T n k) := by
    intro X hx Y hy eq
    have h := least X hx
    rw [eq] at h
    exact h.unique (least Y hy)
  apply (Set.ncard_le_ncard_of_injOn code mem inj lists.finite_toSet).trans
  rw [Set.ncard_coe_finset,← test_count A n k]
  apply Finset.card_biUnion_le.trans
  simp only [Finset.card_powersetCard]
  exact le_rfl

theorem double_list_bound (hs : s ∈ p.active) (T : Candidate p S) (n k : ℕ) :
    (doubleList s T n k).ncard ≤ 2 * budget (k^2 * (Fintype.card A)^(2*n)) (width s T) :=
  (double_bound s T n k).trans (Nat.mul_le_mul_left _ (choices_bound hs T n k))

/-! ## Exact minima and exclusion -/

/-- Scores of unordered pairs of distinct families. Different families
with the same score still give a pair. -/
def twoCosts {X : Type*} (B : Set X) (f : X → ℝ) : Set ℝ :=
  {z | ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ max (f x) (f y) = z}

private theorem two_live {X : Type*} {B : Set X} (h : B.Nontrivial) (f : X → ℝ) :
    (twoCosts B f).Nonempty := by
  obtain ⟨x,hx,y,hy,ne⟩ := h
  exact ⟨_,x,hx,y,hy,ne,rfl⟩

/-- First score on the original list. -/
def optimum (s : ℕ) (T : Candidate p S) (n k : ℕ) :=
  sInf ((fun X => finiteValue s T X n k) '' choices s T n k)

/-- Second score on the enlarged finite list, counting ties. -/
def second (s : ℕ) (T : Candidate p S) (n k : ℕ) :=
  sInf (twoCosts (doubleList s T n k) (fun X => finiteValue s T X n k))

/-- No attainment of the second score is assumed in the limit. -/
def barrier (s : ℕ) (T : Candidate p S) :=
  sInf (twoCosts (Ici T) (value s T))

theorem first_scan (hs : s ∈ p.active) (T : Candidate p S) (n k : ℕ) :
    ∃ X ∈ choices s T n k, finiteValue s T X n k = optimum s T n k ∧
      ∀ V, T ≤ V → finiteValue s T X n k ≤ finiteValue s T V n k := by
  obtain ⟨X,x,best⟩ := scan hs T n k
  have least : IsLeast ((fun U => finiteValue s T U n k) '' choices s T n k)
      (finiteValue s T X n k) := by
    refine ⟨⟨X,x,rfl⟩,?_⟩
    rintro _ ⟨Y,y,rfl⟩
    exact best Y (selected y)
  exact ⟨X,x,least.csInf_eq.symm,best⟩

/-- Even in the presence of ties every finite minimizer occurs on the list. -/
theorem winner_mem (hs : s ∈ p.active) {n k : ℕ} (tv : T ≤ V)
    (best : ∀ W, T ≤ W → finiteValue s T V n k ≤ finiteValue s T W n k) :
    V ∈ choices s T n k := by
  obtain ⟨W,w,wv,same⟩ := compress hs tv n k
  rcases wv.eq_or_lt with eq|lt
  · exact eq ▸ w
  have lower := best W (selected w)
  have rank : (height s W : ℝ) < height s V := by exact_mod_cast height_strict hs lt
  unfold finiteValue at lower
  rw [same] at lower
  exact (not_lt_of_ge lower (add_lt_add_left (sub_lt_sub_right rank _) _)).elim

theorem double_selected {n k : ℕ} (v : V ∈ doubleList s T n k) : T ≤ V := by
  rcases v with x | ⟨X,x,rfl⟩
  · exact selected x
  exact (selected x).trans (next_exists s X).choose_spec.1

/-- A single scan with any specified family deleted minimizes over the
entire admissible class with that deletion. -/
theorem exclude_scan (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    (X : Candidate p S) (n k : ℕ) :
    ∃ Y ∈ doubleList s T n k, Y ≠ X ∧
      ∀ V, T ≤ V → V ≠ X → finiteValue s T Y n k ≤ finiteValue s T V n k := by
  obtain ⟨V,tv,ne⟩ := two.exists_ne X
  obtain ⟨W,w,_,nw,_⟩ := avoid hs T X n k tv ne
  let B := {U ∈ doubleList s T n k | U ≠ X}
  have fin : B.Finite := (double_finite s T n k).subset (fun _ h => h.1)
  obtain ⟨Y,⟨y,ny⟩,best⟩ := Set.exists_min_image B
    (fun U => finiteValue s T U n k) fin ⟨W,w,nw⟩
  refine ⟨Y,y,ny,?_⟩
  intro Z tz nz
  obtain ⟨R,r,_,nr,le⟩ := avoid hs T X n k tz nz
  exact (best R ⟨r,nr⟩).trans le

private theorem pair_least {X : Type*} {B : Set X} {f : X → ℝ}
    {x y : X} (hx : x ∈ B) (hy : y ∈ B) (ne : y ≠ x) (xy : f x ≤ f y)
    (best : ∀ z ∈ B, z ≠ x → f y ≤ f z) : IsLeast (twoCosts B f) (f y) := by
  refine ⟨⟨x,hx,y,hy,ne.symm,max_eq_right xy⟩,?_⟩
  rintro _ ⟨u,hu,v,hv,uv,rfl⟩
  rcases eq_or_ne u x with rfl|nu
  · exact le_max_of_le_right (best v hv uv.symm)
  exact le_max_of_le_left (best u hu nu)

/-- Delete any first winner. The best remaining entry of the enlarged
list gives the second score exactly, including when the winners tie. -/
theorem second_after_exclusion (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    {X : Candidate p S} {n k : ℕ} (tx : T ≤ X)
    (best : ∀ V, T ≤ V → finiteValue s T X n k ≤ finiteValue s T V n k) :
    ∃ Y ∈ doubleList s T n k, Y ≠ X ∧ finiteValue s T Y n k = second s T n k ∧
      ∀ V, T ≤ V → V ≠ X → finiteValue s T Y n k ≤ finiteValue s T V n k := by
  obtain ⟨Y,y,ne,rest⟩ := exclude_scan hs two X n k
  have x : X ∈ doubleList s T n k := Or.inl (winner_mem hs tx best)
  have least := pair_least (f := fun U => finiteValue s T U n k)
    x y ne (best Y (double_selected y)) (fun U u => rest U (double_selected u))
  exact ⟨Y,y,ne,least.csInf_eq.symm,rest⟩

/-- The exclusion test only needs an entry attaining the computed first
score. The minimum below is over the remaining entries of the list. -/
theorem remaining_minimum (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    {X : Candidate p S} {n k : ℕ} (x : X ∈ choices s T n k)
    (eq : finiteValue s T X n k = optimum s T n k) :
    IsLeast ((fun V => finiteValue s T V n k) '' (doubleList s T n k \ {X}))
      (second s T n k) := by
  obtain ⟨U,_,eu,low⟩ := first_scan hs T n k
  have best := fun W w => (eq.trans eu.symm).trans_le (low W w)
  obtain ⟨Y,y,ne,ey,rest⟩ := second_after_exclusion hs two (selected x) best
  refine ⟨⟨Y,⟨y,ne⟩,ey⟩,?_⟩
  rintro _ ⟨V,⟨v,nv⟩,rfl⟩
  exact ey.symm.trans_le (rest V (double_selected v) nv)

/-- The finite and unrestricted two-family minima coincide. -/
theorem second_scan (hs : s ∈ p.active) (two : (Ici T).Nontrivial) (n k : ℕ) :
    IsLeast (twoCosts (doubleList s T n k) (fun X => finiteValue s T X n k)) (second s T n k) ∧
    IsLeast (twoCosts (Ici T) (fun X => finiteValue s T X n k)) (second s T n k) := by
  obtain ⟨X,x,best⟩ := scan hs T n k
  have tx := selected x
  obtain ⟨Y,y,ne,eq,rest⟩ := second_after_exclusion hs two tx best
  have ty := double_selected y
  rw [← eq]
  exact ⟨pair_least (Or.inl x) y ne (best Y ty) (fun U u => rest U (double_selected u)),
    pair_least tx ty ne (best Y ty) rest⟩

theorem first_le_second (hs : s ∈ p.active) (two : (Ici T).Nontrivial) (n k : ℕ) :
    optimum s T n k ≤ second s T n k := by
  obtain ⟨X,x,eq,best⟩ := first_scan hs T n k
  obtain ⟨Y,y,_,eq',_⟩ := second_after_exclusion hs two (selected x) best
  rw [← eq,← eq']
  exact best Y (double_selected y)

/-! ## The limiting competition and certificates -/

theorem barrier_member (hs : s ∈ p.active) {a : ℝ}
    (h : a ∈ twoCosts (Ici T) (value s T)) : barrier s T ≤ a := by
  refine csInf_le ⟨1,?_⟩ h
  rintro _ ⟨X,x,Y,y,ne,rfl⟩
  exact second_one hs T X Y x y ne

/-- The largest possible lower bound for use in the future-length
certificate is the limiting two-family infimum. -/
theorem barrier_lower_iff (hs : s ∈ p.active) (two : (Ici T).Nontrivial) {b : ℝ} :
    SecondLower s T b ↔ b ≤ barrier s T := by
  constructor
  · intro h
    apply le_csInf (two_live two _)
    rintro _ ⟨X,x,Y,y,ne,rfl⟩
    exact h X Y x y ne
  intro h X Y x y ne
  exact h.trans (barrier_member hs ⟨X,x,Y,y,ne,rfl⟩)

theorem one_le_barrier (hs : s ∈ p.active) (two : (Ici T).Nontrivial) :
    1 ≤ barrier s T := (barrier_lower_iff hs two).mp (second_one hs T)

theorem barrier_lower (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    {D : ℝ} (least : IsLeast (S.scores T s) D) : D ≤ barrier s T := by
  apply (barrier_lower_iff hs two).mp
  intro X Y x _ _
  exact le_max_of_le_left (least.2 ⟨X,x,rfl⟩)

end FiniteSearch

/-! ## Diagonal limits -/

variable {D : ℝ}

theorem first_upper (hs : s ∈ p.active) (least : IsLeast (S.scores T s) D)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    D ≤ optimum s T n k + error p S n k := by
  obtain ⟨X,x,eq,_⟩ := first_scan hs T n k
  rw [← eq]
  exact (least.2 ⟨X,selected x,rfl⟩).trans (upper s T X hn k)

theorem second_upper (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    barrier s T ≤ second s T n k + error p S n k := by
  obtain ⟨X,x,Y,y,ne,eq⟩ := (second_scan hs two n k).2.1
  have b := barrier_member (T := T) hs ⟨X,x,Y,y,ne,rfl⟩
  rw [← eq,← max_add_add_right]
  exact b.trans (max_le_max (upper s T X hn k) (upper s T Y hn k))

section CostError
omit [Nonempty A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]

theorem error_tends (p : Law A) (S : Similarities A E) :
    Tendsto (fun n => error p S n n) atTop (𝓝 0) := by
  have tags : Tendsto (fun n : ℕ => tagPrice n / n) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      refine Eventually.of_forall fun n => hr.trans_le ?_
      have one : (1:ℝ) ≤ Fintype.card (Label n) := by
        exact_mod_cast Fintype.card_pos (α := Label n)
      exact div_nonneg (div_nonneg (Real.log_nonneg one) log_two_pos.le) (Nat.cast_nonneg n)
    intro r hr
    filter_upwards [small_labels.eventually (gt_mem_nhds hr),eventually_gt_atTop (0:ℕ)]
      with n small hn
    exact (div_le_div_of_nonneg_right (bound_tag n n hn le_rfl) (Nat.cast_nonneg n)).trans_lt small
  have ones := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [error,overhead,add_div,zero_add,zero_mul] using
    ((tags.add ones).add (tail_loss p)).mul_const (factor p S)

private theorem eventually_above {a r : ℝ} {f : ℕ → ℝ} (hr : r < a)
    (h : ∀ n, 0 < n → a ≤ f n + error p S n n) : ∀ᶠ n in atTop, r < f n := by
  filter_upwards [(error_tends p S).eventually (gt_mem_nhds (sub_pos.mpr hr)),
    eventually_gt_atTop (0:ℕ)] with n small hn
  linarith only [h n hn,small]

end CostError

theorem first_limit (hs : s ∈ p.active) (least : IsLeast (S.scores T s) D) :
    Tendsto (fun n => optimum s T n n) atTop (𝓝 D) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ hr => eventually_above hr (fun n hn => first_upper hs least hn n)
  intro r hr
  obtain ⟨X,x,eq⟩ := least.1
  change value s T X = D at eq
  filter_upwards [(tends s T X).eventually (gt_mem_nhds (eq.trans_lt hr))] with n small
  obtain ⟨Y,_,ey,best⟩ := first_scan hs T n n
  exact (ey.symm.trans_le (best X x)).trans_lt small

/-- The lower estimate is uniform in the pair. The upper estimate only
needs pointwise convergence at a single near-optimal distinct pair. -/
theorem second_limit (hs : s ∈ p.active) (two : (Ici T).Nontrivial) :
    Tendsto (fun n => second s T n n) atTop (𝓝 (barrier s T)) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ hr => eventually_above hr (fun n hn => second_upper hs two hn n)
  intro r hr
  obtain ⟨_,⟨X,x,Y,y,ne,rfl⟩,lt⟩ :=
    exists_lt_of_csInf_lt (two_live two (value s T)) hr
  have limits := (tends s T X).max (tends s T Y)
  filter_upwards [limits.eventually (gt_mem_nhds lt)] with n small
  exact ((second_scan hs two n n).2.2 ⟨X,x,Y,y,ne,rfl⟩).trans_lt small

theorem difference_limit (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    (least : IsLeast (S.scores T s) D) :
    Tendsto (fun n => second s T n n - optimum s T n n) atTop (𝓝 (barrier s T - D)) :=
  (second_limit hs two).sub (first_limit hs least)

/-! ## Detecting uniqueness -/

/-- In this lattice a unique minimizer has a strict gap. Both ends
of the interval trapping all near-minimizers must be that minimizer. -/
theorem gap_iff (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    (least : IsLeast (S.scores T s) D) :
    D < barrier s T ↔ ∃! V, T ≤ V ∧ value s T V = D := by
  constructor
  · intro gap
    obtain ⟨X,x,eq⟩ := least.1
    change value s T X = D at eq
    refine ⟨X,⟨x,eq⟩,?_⟩
    rintro Y ⟨y,ey⟩
    by_contra ne
    have b := barrier_member (T := T) hs ⟨X,x,Y,y,Ne.symm ne,rfl⟩
    rw [eq,ey,max_self] at b
    exact gap.not_ge b
  rintro ⟨X,_,only⟩
  obtain ⟨L,U,l,u,vl,vu,δ,pos,near⟩ := ends_gap hs least
  have lock : ∀ V, T ≤ V → value s T V < D + δ → V = X := by
    intro V v h
    obtain ⟨a,b⟩ := near V v h
    exact le_antisymm (b.trans_eq (only U ⟨u,vu⟩)) ((only L ⟨l,vl⟩).symm.trans_le a)
  refine (lt_add_of_pos_right D pos).trans_le ((barrier_lower_iff hs two).mp ?_)
  intro V W v w ne
  by_contra! h
  obtain ⟨a,b⟩ := max_lt_iff.mp h
  exact ne ((lock V v a).trans (lock W w b).symm)

/-- An eventual positive lower bound on diagonal gaps is equivalent to
uniqueness. This test concerns all large lengths at once. -/
theorem diagonal_gap_iff (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    (least : IsLeast (S.scores T s) D) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, optimum s T n n + δ < second s T n n) ↔
      ∃! V, T ≤ V ∧ value s T V = D := by
  have lim := difference_limit hs two least
  rw [← gap_iff hs two least,← sub_pos]
  constructor
  · rintro ⟨δ,pos,h⟩
    refine pos.trans_le (ge_of_tendsto lim ?_)
    filter_upwards [h] with n hn
    exact (le_sub_iff_add_le'.mpr hn.le)
  intro pos
  obtain ⟨δ,hδ,small⟩ := exists_between pos
  refine ⟨δ,hδ,?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds small)] with n hn
  exact lt_sub_iff_add_lt'.mp hn

/-- One positive gap bound works simultaneously for all boxes from
a fixed threshold to the word length. Numerical convergence is only
claimed for the diagonal. -/
theorem uniform_gap_iff (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    (least : IsLeast (S.scores T s) D) :
    (∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ∀ᶠ n in atTop, ∀ k, K ≤ k → k ≤ n →
      optimum s T n k + δ < second s T n k) ↔
      ∃! V, T ≤ V ∧ value s T V = D := by
  constructor
  · rintro ⟨δ,K,pos,h⟩
    refine (diagonal_gap_iff hs two least).mp ⟨δ,pos,?_⟩
    filter_upwards [h,eventually_ge_atTop K] with n gaps hn
    exact gaps n hn le_rfl
  rintro ⟨X,⟨x,eq⟩,only⟩
  have strict : ∀ W, T ≤ W → W ≠ X → value s T X < value s T W := by
    intro W w ne
    rw [eq]
    exact lt_of_le_of_ne (least.2 ⟨W,w,rfl⟩) (fun e => ne (only W ⟨w,e.symm⟩))
  obtain ⟨δ,K,pos,h⟩ := locked hs x strict
  refine ⟨δ,K,pos,?_⟩
  filter_upwards [h] with n gaps
  intro k hk le
  obtain ⟨_,sep⟩ := gaps k hk le
  obtain ⟨Y,_,ey,best⟩ := first_scan hs T n k
  have low := ey.symm.trans_le (best X x)
  obtain ⟨V,v,W,w,ne,e⟩ := (second_scan hs two n k).2.1
  rw [← e]
  refine (add_le_add_left low δ).trans_lt ?_
  rcases eq_or_ne V X with rfl|nv
  · exact lt_max_of_lt_right (sep W w ne.symm)
  exact lt_max_of_lt_left (sep V v nv)

end Families

/-! ## The score gap for the original law -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {s : ℕ}

/-- At any active state the first limit is the relative dimension.
Neither a minimizing family nor a finite state space is an input. -/
theorem relative_gap (g : SimInput A E) (p : Law A) (T : Candidate p g.system)
    (hs : s ∈ p.active) (two : (Ici T).Nontrivial) :
    let D := g.system.relative T
    Tendsto (fun n => optimum s T n n) atTop (𝓝 D) ∧
    Tendsto (fun n => second s T n n) atTop (𝓝 (barrier s T)) ∧
    Tendsto (fun n => second s T n n - optimum s T n n) atTop (𝓝 (barrier s T - D)) ∧
    (D < barrier s T ↔ ∃! V, T ≤ V ∧ value s T V = D) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, optimum s T n n + δ < second s T n n) ↔
      ∃! V, T ≤ V ∧ value s T V = D) := by
  obtain ⟨least,_,_⟩ := (g.compatible p).relative T s hs
  exact ⟨first_limit hs least,second_limit hs two,difference_limit hs two least,
    gap_iff hs two least,diagonal_gap_iff hs two least⟩

end CutOverlaps.History.Junction.Witness.Census
end
