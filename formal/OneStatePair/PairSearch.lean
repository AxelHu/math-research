import OneStatePair.PairWindows

/-!
# One finite search for the first two scores
-/

/-! Entropy order on a single endpoint row and its window average. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}

/-- Only coincidences between words occurring at these endpoints are needed. -/
theorem row_transfer (s t n : ℕ) (V W : Candidate p S)
    (all : ∀ i ∈ available (n:=n) V (edge p s t n)ᶜ, hit W i) :
    row (S.scheme W) s t n ≤ row (S.scheme V) s t n := by
  unfold row weighted
  by_cases null : p.μ (edge p s t n) = 0
  · simp only [measureReal_def,null,ENNReal.toReal_zero,zero_mul,le_refl]
  let ν := ProbabilityTheory.cond p.μ (edge p s t n)
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure null
  have ac : ν ≪ p.μ := ProbabilityTheory.cond_absolutelyContinuous
  have inside : ∀ᵐ x ∂ν, x ∈ edge p s t n :=
    ProbabilityTheory.ae_cond_of_forall_mem (edge_m p s t n) (fun _ h => h)
  have compare := matching V W n (edge_m p s t n).compl all
  refine mul_le_mul_of_nonneg_left (Report.finer
    (Report.uniform ν ((S.scheme V).representative n)).1 ?_).2 measureReal_nonneg
  filter_upwards [inside,ac.ae_le compare] with x hx h
  filter_upwards [inside,ac.ae_le h] with y hy same
  have eq : ends p n y = ends p n x :=
    Prod.ext (hy.1.trans hx.1.symm) (hy.2.trans hx.2.symm)
  exact same (fun f => f hy) (fun f => f hx) eq

theorem row_le (s t n : ℕ) {V W : Candidate p S} (h : V ≤ W) :
    row (S.scheme W) s t n ≤ row (S.scheme V) s t n := by
  apply row_transfer
  intro i hi
  exact (S.scheme W).same_iff.mpr fun z hz => h _ ((S.scheme V).same_iff.mp hi.2.2 z hz)

theorem mean_le (s t n L : ℕ) {V W : Candidate p S} (h : V ≤ W) :
    mean (S.scheme W) s t n L ≤ mean (S.scheme V) s t n L := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => row_le s t _ h)
    (by positivity)

end CutOverlaps.History.Junction.Witness.Windows
end

/-!
# A finite menu for one pair of endpoints

A test records its length once, even if several choices of the two
window offsets yield that length. Its two spellings must both occur
with positive mass on the specified pair of endpoint states.
-/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows

variable {A : Type*} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T : Candidate p S}

abbrev MenuTest (A : Type*) := Σ m : ℕ, Test A m

def menuHit (V : Candidate p S) (i : MenuTest A) := hit V i.2

def menuAvailable (s t : ℕ) (V : Candidate p S) (n L : ℕ) : Set (MenuTest A) :=
  {i | i.1 ∈ (pairs L).image (length n L) ∧
    i.2 ∈ available V (edge p s t i.1)ᶜ}

/-- A single rank budget for the entire window. Every selected family
is the least extension of the base passing its list. -/
def menu (s t : ℕ) (T : Candidate p S) (n L : ℕ) : Set (Candidate p S) :=
  {W | ∃ F : Finset (MenuTest A), ↑F ⊆ menuAvailable s t W n L ∧
    F.card + height s T ≤ height s W ∧ IsLeast (pool T menuHit F) W}

private def menuTests (A : Type*) [Fintype A] (s t n L : ℕ) : Finset (MenuTest A) :=
  ((pairs L).image (length n L)).sigma fun m =>
    ({(s,t)} : Finset (ℕ × ℕ)).product (Finset.univ : Finset (Word A m × Word A m))

private theorem menu_inside {s t n L : ℕ} {V : Candidate p S} :
    menuAvailable s t V n L ⊆ ↑(menuTests A s t n L) := by
  rintro ⟨m, i⟩ ⟨hm, pos, _, _⟩
  obtain ⟨x, ⟨hx, obs⟩, _⟩ :=
    p.witness (ENNReal.toReal_pos_iff.mp pos).1.ne' p.active_ae
  have onEdge : x ∈ edge p s t m := not_not.mp hx
  have eq : (p.state x, p.state (shift m x)) = i.1 := congrArg Prod.fst obs
  have endpoints : i.1 = (s,t) := eq.symm.trans (Prod.ext onEdge.1 onEdge.2)
  exact Finset.mem_sigma.mpr ⟨hm, Finset.mem_product.mpr
    ⟨Finset.mem_singleton.mpr endpoints, Finset.mem_univ _⟩⟩

theorem menu_finite (s t : ℕ) (T : Candidate p S) (n L : ℕ) :
    (menu s t T n L).Finite := by
  let lists := (menuTests A s t n L).powerset
  have h : (⋃ F ∈ (lists : Set (Finset (MenuTest A))),
      {W | IsLeast (pool T menuHit F) W}).Finite := by
    apply lists.finite_toSet.biUnion
    intro F _
    exact Set.Subsingleton.finite fun _ u _ v => IsLeast.unique u v
  apply h.subset
  rintro W ⟨F, sub, _, least⟩
  exact mem_iUnion₂.mpr ⟨F, Finset.mem_powerset.mpr (fun _ hi => menu_inside (sub hi)), least⟩

theorem menu_selected {W : Candidate p S} {s t n L : ℕ}
    (h : W ∈ menu s t T n L) : T ≤ W := by
  obtain ⟨_, _, _, least⟩ := h
  exact least.1.1

theorem menu_intersection : CommonLower (menuHit (S := S) (p := p)) := by
  intro U V
  refine ⟨meet U V, fun _ => inf_le_left, fun _ => inf_le_right,
    fun _ tu tv i => le_inf (tu i) (tv i), ?_⟩
  intro j u v
  exact (S.scheme (meet U V)).same_iff.mpr fun z hz =>
    ⟨(S.scheme U).same_iff.mp u z hz, (S.scheme V).same_iff.mp v z hz⟩

variable [Nonempty A]

/-- A single subfamily retains every coincidence on every contributing
row. The two entropy inequalities therefore agree on the mean. -/
theorem menu_compress {s : ℕ} (hs : s ∈ p.active) (t n L : ℕ)
    {V : Candidate p S} (tv : T ≤ V) :
    ∃ W ∈ menu s t T n L, W ≤ V ∧ mean (S.scheme W) s t n L = mean (S.scheme V) s t n L := by
  obtain ⟨W, wv, passes, F, sub, card, least⟩ :=
    extract (height_strict hs) menu_intersection (menuAvailable s t V n L)
      tv (fun _ h => h.2.2.2)
  have sub' : ↑F ⊆ menuAvailable s t W n L := by
    intro i hi
    obtain ⟨hm, first, second, _⟩ := sub hi
    exact ⟨hm, first, second, passes i (sub hi)⟩
  refine ⟨W, ⟨F, sub', card, least⟩, wv, le_antisymm ?_ (mean_le s t n L wv)⟩
  unfold mean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
  intro u hu
  apply row_transfer
  intro i hi
  exact passes ⟨length n L u, i⟩ ⟨Finset.mem_image_of_mem _ hu, hi⟩

end CutOverlaps.History.Junction.Witness.Windows
end

/-!
# Finite searches with a common normalization

Every family is charged for the same endpoint pair and the same window.
The denominator is independent of the family. The second search keeps
ties between distinct families and needs at most twice the first menu.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows

variable {A : Type*} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ}

def doubleMenu (s t : ℕ) (T : Candidate p S) (n L : ℕ) :=
  menu s t T n L ∪ extra s '' menu s t T n L

theorem doubleMenu_finite (s t : ℕ) (T : Candidate p S) (n L : ℕ) :
    (doubleMenu s t T n L).Finite :=
  (menu_finite s t T n L).union ((menu_finite s t T n L).image _)

theorem doubleMenu_bound (s t : ℕ) (T : Candidate p S) (n L : ℕ) :
    (doubleMenu s t T n L).ncard ≤ 2 * (menu s t T n L).ncard := by
  rw [two_mul]
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_image_le (f := extra s) (menu_finite s t T n L)) _)

theorem doubleMenu_selected {t n L : ℕ} {V : Candidate p S}
    (h : V ∈ doubleMenu s t T n L) : T ≤ V := by
  rcases h with h | ⟨W, w, rfl⟩
  · exact menu_selected h
  exact (menu_selected w).trans (next_exists s W).choose_spec.1

variable [Nonempty A]

def priced (s t : ℕ) (T V : Candidate p S) (n L : ℕ) (b : ℝ) :=
  (height s V : ℝ) - height s T + mean (S.scheme V) s t n L / b * factor p S

def firstPrice (s t : ℕ) (T : Candidate p S) (n L : ℕ) (b : ℝ) :=
  sInf ((fun W => priced s t T W n L b) '' menu s t T n L)

def secondPrice (s t : ℕ) (T : Candidate p S) (n L : ℕ) (b : ℝ) :=
  sInf (Census.twoCosts (doubleMenu s t T n L) (fun W => priced s t T W n L b))

omit [Nonempty A] in
private theorem scaled_le {W : Candidate p S} {n L : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : mean (S.scheme W) s t n L ≤ mean (S.scheme V) s t n L) :
    mean (S.scheme W) s t n L / b * factor p S ≤
      mean (S.scheme V) s t n L / b * factor p S :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hb) (factor_pos p S).le

private theorem compressed_priced (hs : s ∈ p.active) (t n L : ℕ) (tv : T ≤ V)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ W ∈ menu s t T n L, W ≤ V ∧ priced s t T W n L b ≤ priced s t T V n L b := by
  obtain ⟨W,w,wv,e⟩ := menu_compress hs t n L tv
  have rank : (height s W : ℝ) ≤ height s V := by exact_mod_cast (height_strict hs).monotone wv
  exact ⟨W,w,wv,add_le_add (sub_le_sub rank le_rfl) (scaled_le hb e.le)⟩

theorem scan_priced (hs : s ∈ p.active) (t : ℕ) (T : Candidate p S) (n L : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ X ∈ menu s t T n L, priced s t T X n L b = firstPrice s t T n L b ∧
      ∀ V, T ≤ V → priced s t T X n L b ≤ priced s t T V n L b := by
  obtain ⟨W,w,_⟩ := compressed_priced hs t n L (le_refl T) hb
  let f := fun V => priced s t T V n L b
  obtain ⟨X,x,best⟩ := Set.exists_min_image (menu s t T n L) f
    (menu_finite _ _ _ _ _) ⟨W,w⟩
  have h : IsLeast (f '' menu s t T n L) (f X) := by
    refine ⟨⟨X,x,rfl⟩,?_⟩
    rintro _ ⟨Y,y,rfl⟩
    exact best Y y
  refine ⟨X,x,h.csInf_eq.symm,?_⟩
  intro V tv
  obtain ⟨U,u,_,le⟩ := compressed_priced hs t n L tv hb
  exact (best U u).trans le

theorem on_priced_menu (hs : s ∈ p.active) {t n L : ℕ} (tv : T ≤ V)
    {b : ℝ} (hb : 0 ≤ b)
    (best : ∀ W, T ≤ W → priced s t T V n L b ≤ priced s t T W n L b) :
    V ∈ menu s t T n L := by
  obtain ⟨W,w,wv,e⟩ := menu_compress hs t n L tv
  rcases wv.eq_or_lt with eq | lt
  · exact eq ▸ w
  have rank : (height s W : ℝ) < height s V := by exact_mod_cast height_strict hs lt
  exfalso
  apply (best W (menu_selected w)).not_gt
  exact add_lt_add_of_lt_of_le (sub_lt_sub_right rank _) (scaled_le hb e.le)

/-- When compression gives exactly the excluded family, its chosen strict
extension has at most the original rank and no larger row cost. -/
private theorem replace_except (hs : s ∈ p.active) (t n L : ℕ) {V X : Candidate p S}
    (tv : T ≤ V) (ne : V ≠ X) {b : ℝ} (hb : 0 ≤ b) :
    ∃ W ∈ doubleMenu s t T n L, W ≠ X ∧ priced s t T W n L b ≤ priced s t T V n L b := by
  obtain ⟨Y, y, yv, eq⟩ := menu_compress hs t n L tv
  by_cases same : Y = X
  · subst Y
    obtain ⟨gt, rank⟩ := (next_exists s X).choose_spec.2 V (yv.lt_of_ne ne.symm)
    change X < extra s X at gt
    change height s (extra s X) ≤ height s V at rank
    refine ⟨extra s X, Or.inr ⟨X, y, rfl⟩, gt.ne', ?_⟩
    exact add_le_add (sub_le_sub (by exact_mod_cast rank) le_rfl)
      (scaled_le hb ((mean_le s t n L gt.le).trans_eq eq))
  have rank := (height_strict hs).monotone yv
  exact ⟨Y, Or.inl y, same,
    add_le_add (sub_le_sub (by exact_mod_cast rank) le_rfl) (scaled_le hb eq.le)⟩

/-- Both the finite menu and the full admissible set attain the second value. -/
theorem scan_priced_second (hs : s ∈ p.active) (two : (Ici T).Nontrivial) (t n L : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    IsLeast (Census.twoCosts (doubleMenu s t T n L) (fun X => priced s t T X n L b))
      (secondPrice s t T n L b) ∧
    IsLeast (Census.twoCosts (Ici T) (fun X => priced s t T X n L b))
      (secondPrice s t T n L b) := by
  obtain ⟨X, x, _, best⟩ := scan_priced hs t T n L hb
  let f := fun V => priced s t T V n L b
  let B := {V ∈ doubleMenu s t T n L | V ≠ X}
  have fin : B.Finite := (doubleMenu_finite s t T n L).subset (fun _ h => h.1)
  obtain ⟨V, tv, ne⟩ := two.exists_ne X
  obtain ⟨W, w, nw, _⟩ := replace_except hs t n L tv ne hb
  obtain ⟨Y, ⟨y, ny⟩, low⟩ := Set.exists_min_image B f fin ⟨W, w, nw⟩
  have rest (U) (tu : T ≤ U) (nu : U ≠ X) : f Y ≤ f U := by
    obtain ⟨Z, z, nz, le⟩ := replace_except hs t n L tu nu hb
    exact (low Z ⟨z, nz⟩).trans le
  have pair : f Y ∈ Census.twoCosts (doubleMenu s t T n L) f :=
    ⟨X, Or.inl x, Y, y, ny.symm, max_eq_right (best Y (doubleMenu_selected y))⟩
  have sub : Census.twoCosts (doubleMenu s t T n L) f ⊆ Census.twoCosts (Ici T) f := by
    rintro _ ⟨U, u, V, v, uv, rfl⟩
    exact ⟨U, doubleMenu_selected u, V, doubleMenu_selected v, uv, rfl⟩
  have all : IsLeast (Census.twoCosts (Ici T) f) (f Y) := by
    refine ⟨sub pair, ?_⟩
    rintro _ ⟨U, u, V, v, uv, rfl⟩
    rcases eq_or_ne U X with rfl | nu
    · exact le_max_of_le_right (rest V v uv.symm)
    exact le_max_of_le_left (rest U u nu)
  have listed : IsLeast (Census.twoCosts (doubleMenu s t T n L) f) (f Y) :=
    ⟨pair, fun _ h => all.2 (sub h)⟩
  have e : secondPrice s t T n L b = f Y := listed.csInf_eq
  rw [e]
  exact ⟨listed, all⟩

/-! ## Specialization to the window normalization -/

def score (s t : ℕ) (T V : Candidate p S) (n L : ℕ) :=
  (height s V : ℝ) - height s T + reading (S.scheme V) s t n L * factor p S

def firstScore (s t : ℕ) (T : Candidate p S) (n L : ℕ) :=
  firstPrice s t T n L (share p s t * n)

def secondScore (s t : ℕ) (T : Candidate p S) (n L : ℕ) :=
  secondPrice s t T n L (share p s t * n)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
private theorem share_nn (p : Law A) (s t n : ℕ) : 0 ≤ share p s t * n :=
  mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (Nat.cast_nonneg _)

theorem compressed (hs : s ∈ p.active) (t n L : ℕ) (tv : T ≤ V) :
    ∃ W ∈ menu s t T n L, W ≤ V ∧ score s t T W n L ≤ score s t T V n L :=
  compressed_priced hs t n L tv (share_nn p s t n)

theorem scan_window (hs : s ∈ p.active) (t : ℕ) (T : Candidate p S) (n L : ℕ) :
    ∃ X ∈ menu s t T n L, score s t T X n L = firstScore s t T n L ∧
      ∀ V, T ≤ V → score s t T X n L ≤ score s t T V n L :=
  scan_priced hs t T n L (share_nn p s t n)

theorem on_menu (hs : s ∈ p.active) {t n L : ℕ} (tv : T ≤ V)
    (best : ∀ W, T ≤ W → score s t T V n L ≤ score s t T W n L) :
    V ∈ menu s t T n L :=
  on_priced_menu hs tv (share_nn p s t n) best

theorem scan_second (hs : s ∈ p.active) (two : (Ici T).Nontrivial) (t n L : ℕ) :
    IsLeast (Census.twoCosts (doubleMenu s t T n L) (fun X => score s t T X n L))
      (secondScore s t T n L) ∧
    IsLeast (Census.twoCosts (Ici T) (fun X => score s t T X n L))
      (secondScore s t T n L) :=
  scan_priced_second hs two t n L (share_nn p s t n)

end CutOverlaps.History.Junction.Witness.Windows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ} {D : ℝ}

/-- The same rank search works for triangular windows and for single
lengths. A schedule specifies the central length, width and divisor. -/
structure Schedule (ι : Type*) where
  centre : ι → ℕ
  width : ι → ℕ
  divisor : ι → ℝ
  nonneg : ∀ i, 0 ≤ divisor i

namespace Schedule
variable {ι : Type*} (q : Schedule ι)

def price (s t : ℕ) (T V : Candidate p S) (i : ι) :=
  priced s t T V (q.centre i) (q.width i) (q.divisor i)

def first (s t : ℕ) (T : Candidate p S) (i : ι) :=
  firstPrice s t T (q.centre i) (q.width i) (q.divisor i)

def second (s t : ℕ) (T : Candidate p S) (i : ι) :=
  secondPrice s t T (q.centre i) (q.width i) (q.divisor i)

structure Consistent (s t : ℕ) (T : Candidate p S) (l : Filter ι) : Prop where
  lower : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i in l, ∀ V, value s T V < q.price s t T V i + ε
  point : ∀ V, Tendsto (q.price s t T V) l (𝓝 (value s T V))

theorem scan (hs : s ∈ p.active) (t : ℕ) (T : Candidate p S) (i : ι) :
    ∃ X ∈ menu s t T (q.centre i) (q.width i), q.price s t T X i = q.first s t T i ∧
      ∀ V, T ≤ V → q.price s t T X i ≤ q.price s t T V i :=
  scan_priced hs t T _ _ (q.nonneg i)

variable {l : Filter ι} {q : Schedule ι} (h : q.Consistent s t T l)
include h

theorem first_limit (hs : s ∈ p.active)
    (least : IsLeast (S.scores T s) D) :
    Tendsto (q.first s t T) l (𝓝 D) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [h.lower (sub_pos.mpr hr)] with a c
    obtain ⟨X,x,eq,_⟩ := q.scan hs t T a
    have lb : D ≤ value s T X := least.2 ⟨X,menu_selected x,rfl⟩
    rw [←eq]
    linarith only [c X,lb]
  intro r hr
  obtain ⟨X,x,eq⟩ := least.1
  change value s T X = D at eq
  filter_upwards [(h.point X).eventually (gt_mem_nhds (eq.trans_lt hr))] with a c
  obtain ⟨Y,_,ey,best⟩ := q.scan hs t T a
  exact (ey.symm.trans_le (best X x)).trans_lt c

/-- One ordered pair confines near minimizers to the interval
between the two extremal minimizers. The states may coincide. -/
theorem trapping (hs : s ∈ p.active)
    (least : IsLeast (S.scores T s) D) :
    ∃ X Y : Candidate p S, T ≤ X ∧ T ≤ Y ∧ value s T X = D ∧ value s T Y = D ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in l, ∀ W, T ≤ W →
        q.price s t T W a ≤ q.price s t T X a + δ → X ≤ W ∧ W ≤ Y := by
  obtain ⟨X,Y,x,y,vx,vy,r,pr,force⟩ := ends_gap hs least
  have pos : 0 < r/4 := by positivity
  have e := h.point X
  rw [vx] at e
  refine ⟨X,Y,x,y,vx,vy,r/4,pos,?_⟩
  filter_upwards [h.lower pos,e.eventually (gt_mem_nhds
    (lt_add_of_pos_right D pos))] with a lo hi
  intro W w good
  apply force W w
  linarith only [lo W,good,hi,pr]

theorem lock (hs : s ∈ p.active) (tv : T ≤ V)
    (strict : ∀ W, T ≤ W → W ≠ V → value s T V < value s T W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in l, V ∈ menu s t T (q.centre a) (q.width a) ∧
      ∀ W, T ≤ W → W ≠ V → q.price s t T V a + δ < q.price s t T W a := by
  have least : IsLeast (S.scores T s) (value s T V) := by
    refine ⟨⟨V,tv,rfl⟩,?_⟩
    rintro r ⟨W,w,rfl⟩
    rcases eq_or_ne W V with rfl|ne
    · exact le_rfl
    exact (strict W w ne).le
  obtain ⟨X,Y,x,y,vx,vy,δ,pos,trap⟩ := trapping h hs least
  have xv : X = V := Classical.byContradiction fun ne => (strict X x ne).ne vx.symm
  have yv : Y = V := Classical.byContradiction fun ne => (strict Y y ne).ne vy.symm
  subst X Y
  refine ⟨δ,pos,?_⟩
  filter_upwards [trap] with a near
  have gap : ∀ W, T ≤ W → W ≠ V →
      q.price s t T V a + δ < q.price s t T W a := by
    intro W w ne
    by_contra! close
    have bet := near W w close
    exact ne (le_antisymm bet.2 bet.1)
  refine ⟨on_priced_menu hs tv (q.nonneg a) ?_,gap⟩
  intro W w
  rcases eq_or_ne W V with rfl|ne
  · exact le_rfl
  exact (lt_trans (lt_add_of_pos_right _ pos) (gap W w ne)).le

open Census

theorem runner_limit (hs : s ∈ p.active) (two : (Ici T).Nontrivial) :
    Tendsto (q.second s t T) l (𝓝 (barrier s T)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [h.lower (sub_pos.mpr hr)] with a c
    obtain ⟨X,x,Y,y,ne,eq⟩ := (scan_priced_second hs two t (q.centre a) (q.width a) (q.nonneg a)).2.1
    have b := barrier_member (T := T) hs ⟨X,x,Y,y,ne,rfl⟩
    have bound := max_lt_max (c X) (c Y)
    change max (q.price s t T X a) (q.price s t T Y a) = q.second s t T a at eq
    rw [max_add_add_right,eq] at bound
    linarith only [b,bound]
  intro r hr
  have live : (twoCosts (Ici T) (value s T)).Nonempty := by
    obtain ⟨X,x,Y,y,ne⟩ := two
    exact ⟨_,X,x,Y,y,ne,rfl⟩
  obtain ⟨_,⟨X,x,Y,y,ne,rfl⟩,lt⟩ := exists_lt_of_csInf_lt live hr
  have limits := (h.point X).max (h.point Y)
  filter_upwards [limits.eventually (gt_mem_nhds lt)] with a small
  exact ((scan_priced_second hs two t (q.centre a) (q.width a) (q.nonneg a)).2.2 ⟨X,x,Y,y,ne,rfl⟩).trans_lt small

theorem gap_criterion [l.NeBot] (hs : s ∈ p.active)
    (least : IsLeast (S.scores T s) D) (two : (Ici T).Nontrivial) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in l,
      q.first s t T a + δ < q.second s t T a) ↔
      ∃! V, T ≤ V ∧ value s T V = D := by
  have lim := (runner_limit h hs two).sub (Schedule.first_limit h hs least)
  rw [←Census.gap_iff hs two least,←sub_pos]
  constructor
  · rintro ⟨δ,pos,h⟩
    refine pos.trans_le (ge_of_tendsto lim ?_)
    filter_upwards [h] with a ha
    exact le_sub_iff_add_le'.mpr ha.le
  intro pos
  obtain ⟨δ,hδ,small⟩ := exists_between pos
  refine ⟨δ,hδ,?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds small)] with a ha
  exact lt_sub_iff_add_lt'.mp ha

end Schedule

end CutOverlaps.History.Junction.Witness.Windows
end
