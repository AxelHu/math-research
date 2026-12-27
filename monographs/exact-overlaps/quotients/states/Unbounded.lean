import Census
import Seams

/-!
# Independent limits in length and cutoff

The filter is the product order on pairs of natural numbers. The
cutoff may grow at any speed, even faster than exponentially. The
one-sided comparison is uniform in the competing family.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Seams
open Scheme

open Census

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s : ℕ} {D : ℝ}

private theorem length_top : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop ((m,0) : ℕ × ℕ)] with a ha
  exact ha.1

omit [Nonempty A] in
theorem finite_mono (s : ℕ) (T V : Candidate p S) (n : ℕ) {k j : ℕ} (le : k ≤ j) :
    finiteValue s T V n k ≤ finiteValue s T V n j := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (cost_mono (S.scheme V) n le) (Nat.cast_nonneg _)) (factor_pos p S).le)

/-- The cutoff used to charge the boundary can be smaller than the one
used to evaluate the finite scores, and can be chosen after inspection. -/
theorem trim (s : ℕ) (T V : Candidate p S) {n : ℕ} (hn : 0 < n) {k j : ℕ} (le : k ≤ j) :
    value s T V ≤ finiteValue s T V n j + margin p S n k :=
  (upper s T V hn k).trans (add_le_add (finite_mono s T V n le) le_rfl)

theorem first_trim (hs : s ∈ p.active) (least : IsLeast (S.scores T s) D)
    {n : ℕ} (hn : 0 < n) {k j : ℕ} (le : k ≤ j) :
    D ≤ optimum s T n j + margin p S n k := by
  obtain ⟨X,x,eq,_⟩ := first_scan hs T n j
  rw [←eq]
  exact (least.2 ⟨X,selected x,rfl⟩).trans (trim s T X hn le)

theorem second_trim (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    {n : ℕ} (hn : 0 < n) {k j : ℕ} (le : k ≤ j) :
    barrier s T ≤ second s T n j + margin p S n k := by
  obtain ⟨X,x,Y,y,ne,eq⟩ := (second_scan hs two n j).2.1
  have b := barrier_member (T := T) hs ⟨X,x,Y,y,ne,rfl⟩
  rw [←eq,←max_add_add_right]
  exact b.trans (max_le_max (trim s T X hn le) (trim s T Y hn le))

theorem uniform_deficit (s : ℕ) (T : Candidate p S) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ a : ℕ × ℕ in atTop, ∀ V, value s T V < finiteValue s T V a.1 a.2 + ε := by
  have hp := half_pos pos
  have small := (tail_loss p).mul_const (factor p S)
  rw [zero_mul] at small
  obtain ⟨K,hK⟩ := (small.eventually (gt_mem_nhds hp)).exists
  change 2*p.μ.real (tail p K)*symbol A*factor p S < ε/2 at hK
  filter_upwards [length_top.eventually (uniform_value s T hp),eventually_ge_atTop (K,K)]
    with a h ha
  intro V
  linarith only [h K ha.1 V,finite_mono s T V a.1 ha.2,hK]

theorem score_limit (s : ℕ) (T V : Candidate p S) :
    Tendsto (fun a : ℕ × ℕ => finiteValue s T V a.1 a.2) atTop (𝓝 (value s T V)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [uniform_deficit s T (sub_pos.mpr hr)] with a h
    linarith only [h V]
  intro r hr
  have lim : Tendsto (fun n : ℕ => (S.scheme V).free p.μ n / n) atTop
      (𝓝 (S.scheme V).rate) := by
    simpa only [ProbabilityTheory.cond_univ] using (S.scheme V).free_rate
      (B := univ) MeasurableSet.univ (by simp)
  have e := (lim.mul_const (factor p S)).const_add ((height s V : ℝ) - height s T)
  rw [←value_eq] at e
  filter_upwards [length_top.eventually (e.eventually (gt_mem_nhds hr))] with a h
  have lb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (cost_upper (S.scheme V) a.1 a.2) (Nat.cast_nonneg a.1)) (factor_pos p S).le
  exact lt_of_le_of_lt (add_le_add le_rfl lb) h

theorem two_parameter_first (hs : s ∈ p.active) (least : IsLeast (S.scores T s) D) :
    Tendsto (fun a : ℕ × ℕ => optimum s T a.1 a.2) atTop (𝓝 D) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [uniform_deficit s T (sub_pos.mpr hr)] with a h
    obtain ⟨X,x,eq,_⟩ := first_scan hs T a.1 a.2
    have lb : D ≤ value s T X := least.2 ⟨X,selected x,rfl⟩
    rw [←eq]
    linarith only [h X,lb]
  intro r hr
  obtain ⟨X,x,eq⟩ := least.1
  change value s T X = D at eq
  filter_upwards [(score_limit s T X).eventually (gt_mem_nhds (eq.trans_lt hr))] with a h
  obtain ⟨Y,_,ey,best⟩ := first_scan hs T a.1 a.2
  exact (ey.symm.trans_le (best X x)).trans_lt h

theorem two_parameter_second (hs : s ∈ p.active) (two : (Ici T).Nontrivial) :
    Tendsto (fun a : ℕ × ℕ => second s T a.1 a.2) atTop (𝓝 (barrier s T)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [uniform_deficit s T (sub_pos.mpr hr)] with a h
    obtain ⟨X,x,Y,y,ne,eq⟩ := (second_scan hs two a.1 a.2).2.1
    have b := barrier_member (T := T) hs ⟨X,x,Y,y,ne,rfl⟩
    have bound := max_lt_max (h X) (h Y)
    rw [max_add_add_right,eq] at bound
    linarith only [b,bound]
  intro r hr
  have live : (twoCosts (Ici T) (value s T)).Nonempty := by
    obtain ⟨X,x,Y,y,ne⟩ := two
    exact ⟨_,X,x,Y,y,ne,rfl⟩
  obtain ⟨_,⟨X,x,Y,y,ne,rfl⟩,lt⟩ := exists_lt_of_csInf_lt live hr
  have limits := (score_limit s T X).max (score_limit s T Y)
  filter_upwards [limits.eventually (gt_mem_nhds lt)] with a small
  exact ((second_scan hs two a.1 a.2).2.2 ⟨X,x,Y,y,ne,rfl⟩).trans_lt small

theorem two_parameter_gap (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    (least : IsLeast (S.scores T s) D) :
    Tendsto (fun a : ℕ × ℕ => second s T a.1 a.2 - optimum s T a.1 a.2)
      atTop (𝓝 (barrier s T - D)) :=
  (two_parameter_second hs two).sub (two_parameter_first hs least)

/-- One positive gap bound for the entire northeast quadrant. -/
theorem quadrant_gap_iff (hs : s ∈ p.active) (two : (Ici T).Nontrivial)
    (least : IsLeast (S.scores T s) D) :
    (∃ (δ : ℝ) (N K : ℕ), 0 < δ ∧ ∀ n ≥ N, ∀ k ≥ K,
      optimum s T n k + δ < second s T n k) ↔
      ∃! V, T ≤ V ∧ value s T V = D := by
  have lim := two_parameter_gap hs two least
  rw [← gap_iff hs two least,←sub_pos]
  constructor
  · rintro ⟨δ,N,K,pos,h⟩
    refine pos.trans_le (ge_of_tendsto lim ?_)
    filter_upwards [eventually_ge_atTop (N,K)] with a ha
    exact le_sub_iff_add_le'.mpr (h a.1 ha.1 a.2 ha.2).le
  intro pos
  obtain ⟨δ,hδ,small⟩ := exists_between pos
  obtain ⟨⟨N,K⟩,h⟩ := eventually_atTop.1 (lim.eventually (lt_mem_nhds small))
  exact ⟨δ,N,K,hδ,fun n hn k hk => lt_sub_iff_add_lt'.mp (h (n,k) ⟨hn,hk⟩)⟩


/-- Near-minimizers lie in one fixed interval of the compatible-family
lattice. No relation between the length and the cutoff is required. -/
theorem quadrant_trapping (hs : s ∈ p.active) (least : IsLeast (S.scores T s) D) :
    ∃ L U : Candidate p S, T ≤ L ∧ T ≤ U ∧ value s T L = D ∧ value s T U = D ∧
      ∃ (δ : ℝ) (N K : ℕ), 0 < δ ∧ ∀ n ≥ N, ∀ k ≥ K, ∀ W, T ≤ W →
        finiteValue s T W n k ≤ finiteValue s T L n k + δ → L ≤ W ∧ W ≤ U := by
  obtain ⟨L,U,l,u,vl,vu,r,pr,force⟩ := ends_gap hs least
  have pos : 0 < r/4 := by positivity
  have e := score_limit s T L
  rw [vl] at e
  obtain ⟨⟨N,K⟩,h⟩ := eventually_atTop.1 ((uniform_deficit s T pos).and
    (e.eventually (gt_mem_nhds (lt_add_of_pos_right D pos))))
  refine ⟨L,U,l,u,vl,vu,r/4,N,K,pos,?_⟩
  intro n hn k hk W w good
  obtain ⟨lo,hi⟩ := h (n,k) ⟨hn,hk⟩
  apply force W w
  change finiteValue s T L n k < D + r/4 at hi
  have bound : value s T W < finiteValue s T W n k + r/4 := lo W
  linarith only [bound,good,hi,pr]

/-- The *same* family wins throughout a quadrant, including over all
compatible competitors outside the finite list. -/
theorem quadrant_lock (hs : s ∈ p.active) (tv : T ≤ V)
    (strict : ∀ W, T ≤ W → W ≠ V → value s T V < value s T W) :
    ∃ (δ : ℝ) (N K : ℕ), 0 < δ ∧ ∀ n ≥ N, ∀ k ≥ K,
      V ∈ choices s T n k ∧ ∀ W, T ≤ W → W ≠ V →
        finiteValue s T V n k + δ < finiteValue s T W n k := by
  have least : IsLeast (S.scores T s) (value s T V) := by
    refine ⟨⟨V,tv,rfl⟩,?_⟩
    rintro r ⟨W,w,rfl⟩
    rcases eq_or_ne W V with rfl|ne
    · exact le_rfl
    exact (strict W w ne).le
  obtain ⟨L,U,l,u,a,b,δ,N,K,pos,h⟩ := quadrant_trapping hs least
  have lv : L = V := Classical.byContradiction fun ne => (strict L l ne).ne a.symm
  have uv : U = V := Classical.byContradiction fun ne => (strict U u ne).ne b.symm
  subst L U
  refine ⟨δ,N,K,pos,?_⟩
  intro n hn k hk
  have gap : ∀ W, T ≤ W → W ≠ V →
      finiteValue s T V n k + δ < finiteValue s T W n k := by
    intro W w ne
    by_contra! close
    have bet := h n hn k hk W w close
    exact ne (le_antisymm bet.2 bet.1)
  refine ⟨winner_mem hs tv ?_,gap⟩
  intro W w
  rcases eq_or_ne W V with rfl|ne
  · exact le_rfl
  exact (lt_trans (lt_add_of_pos_right _ pos) (gap W w ne)).le


end CutOverlaps.History.Junction.Witness.Seams
end
