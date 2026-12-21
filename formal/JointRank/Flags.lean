import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact flag sums and simultaneous-rank bounds

A summation index k in range N refers to the layer j = k + 1.
All widths are counted with weak survival and strict removal.
No choice of bases, linear rank identities or entropy assumptions
is needed for this discrete calculation.
-/

open Finset

noncomputable section

namespace JointRank

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]

/-- The indices removed strictly before layer j. -/
def removed (w : I → ℕ) (j : ℕ) : Finset I := univ.filter (fun i => w i < j)

/-- The number of indices removed before layer j. -/
def lost (w : I → ℕ) (j : ℕ) : ℕ := (removed w j).card

/-- The number of surviving independent input directions at layer j. -/
def remaining (w : I → ℕ) (j : ℕ) : ℕ :=
  (univ.filter (fun i => j ≤ w i)).card

@[simp]
theorem mem_removed (w : I → ℕ) (j : ℕ) (i : I) :
    i ∈ removed w j ↔ w i < j := by
  simp [removed]

theorem lost_add_remaining (w : I → ℕ) (j : ℕ) :
    lost w j + remaining w j = Fintype.card I := by
  simpa only [lost, removed, remaining, not_lt, card_univ] using
    (card_filter_add_card_filter_not (s := univ) (fun i => w i < j))

theorem remaining_antitone (w : I → ℕ) : Antitone (remaining w) := by
  intro j k hjk
  exact card_le_card (fun i hi => mem_filter.mpr
    ⟨mem_univ _, hjk.trans (mem_filter.mp hi).2⟩)

/-- The quantity maximized over admissible integer cuts. -/
def score (l : I → ℕ) (t : ℝ) (h : ℕ) : ℝ :=
  t * h - ∑ i, max ((h : ℝ) - l i) 0

/-- Signed contribution of layer j before clipping. -/
def increment (l : I → ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  t - Fintype.card I + remaining l j

theorem increment_antitone (l : I → ℕ) (t : ℝ) : Antitone (increment l t) := by
  intro j k hjk
  exact add_le_add_right (Nat.cast_le.mpr (remaining_antitone l hjk)) _

private theorem hinge_succ (h b : ℕ) :
    max (((h + 1 : ℕ) : ℝ) - b) 0 = max ((h : ℝ) - b) 0 +
      (if b < h + 1 then (1 : ℝ) else 0) := by
  rw [Nat.cast_add, Nat.cast_one]
  by_cases hb : b < h + 1
  · have hu : (b : ℝ) ≤ h := Nat.cast_le.mpr (Nat.le_of_lt_succ hb)
    rw [if_pos hb, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have hu : ((h + 1 : ℕ) : ℝ) ≤ b := Nat.cast_le.mpr (le_of_not_gt hb)
    rw [Nat.cast_add, Nat.cast_one] at hu
    rw [if_neg hb, max_eq_right (by linarith), max_eq_right (by linarith), zero_add]

theorem score_succ (l : I → ℕ) (t : ℝ) (h : ℕ) :
    score l t (h + 1) = score l t h + increment l t (h + 1) := by
  have hc : (lost l (h + 1) : ℝ) + remaining l (h + 1) = Fintype.card I := by
    exact_mod_cast lost_add_remaining l (h + 1)
  have hstep : (∑ i, max (((h + 1 : ℕ) : ℝ) - l i) 0) =
      (∑ i, max ((h : ℝ) - l i) 0) + (lost l (h + 1) : ℝ) := by
    simp_rw [hinge_succ]
    rw [sum_add_distrib, sum_boole]
    rfl
  unfold score increment
  rw [hstep, Nat.cast_add, Nat.cast_one]
  linarith

theorem score_eq_prefix (l : I → ℕ) (t : ℝ) (h : ℕ) :
    score l t h = ∑ k ∈ range h, increment l t (k + 1) := by
  induction h with
  | zero => simp [score]
  | succ h ih => rw [score_succ, ih, sum_range_succ]

/-- The first maximizing cut is the number of strictly profitable layers. -/
def cut (l : I → ℕ) (t : ℝ) (N : ℕ) : ℕ :=
  ((range N).filter (fun k => 0 < increment l t (k + 1))).card

theorem cut_le (l : I → ℕ) (t : ℝ) (N : ℕ) : cut l t N ≤ N := by
  unfold cut
  exact (card_filter_le _ _).trans_eq (card_range N)

theorem range_cut (l : I → ℕ) (t : ℝ) (N : ℕ) :
    range (cut l t N) = (range N).filter (fun k => 0 < increment l t (k + 1)) := by
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_range]; exact le_rfl)
  intro k hk
  obtain ⟨hN, ht⟩ := mem_filter.mp hk
  have he : range (k + 1) ⊆ (range N).filter (fun i => 0 < increment l t (i + 1)) := by
    intro i hi
    have hik := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hik (mem_range.mp hN)),
      ht.trans_le (increment_antitone l t (Nat.succ_le_succ hik))⟩
  have hn := card_le_card he
  rw [card_range] at hn
  exact mem_range.mpr hn

theorem score_cut (l : I → ℕ) (t : ℝ) (N : ℕ) :
    score l t (cut l t N) = ∑ k ∈ range N, max (increment l t (k + 1)) 0 := by
  rw [score_eq_prefix, range_cut, sum_filter]
  refine sum_congr rfl (fun k _ => ?_)
  split
  · rename_i h
    exact (max_eq_left h.le).symm
  · rename_i h
    exact (max_eq_right (le_of_not_gt h)).symm

theorem score_le_cut (l : I → ℕ) (t : ℝ) {N h : ℕ} (hh : h ≤ N) :
    score l t h ≤ score l t (cut l t N) := by
  rw [score_cut, score_eq_prefix]
  refine le_trans (sum_le_sum (s := range h)
    (fun k _ => le_max_left (increment l t (k + 1)) 0)) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun _ _ _ => le_max_right _ _)

theorem cuts_nonempty (N : ℕ) : (range (N + 1)).Nonempty :=
  ⟨0, mem_range.mpr (Nat.succ_pos _)⟩

/-- Maximum over all integer cut positions, including both endpoints. -/
def gain (l : I → ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  (range (N + 1)).sup' (cuts_nonempty N) (score l t)

theorem gain_eq_score_cut (l : I → ℕ) (t : ℝ) (N : ℕ) :
    gain l t N = score l t (cut l t N) := by
  refine le_antisymm ((sup'_le_iff _ _).mpr ?_) ?_
  · intro h hh
    exact score_le_cut l t (Nat.le_of_lt_succ (mem_range.mp hh))
  · exact le_sup' (score l t) (mem_range.mpr (Nat.lt_succ_of_le (cut_le l t N)))

theorem gain_eq_layers (l : I → ℕ) (t : ℝ) (N : ℕ) :
    gain l t N = ∑ k ∈ range N,
      max (t - Fintype.card I + remaining l (k + 1)) 0 := by
  rw [gain_eq_score_cut, score_cut]
  rfl

/-- Even if some increments vanish, no earlier cut can attain the maximum. -/
theorem cut_le_of_optimal (l : I → ℕ) (t : ℝ) {N h : ℕ}
    (hopt : score l t h = gain l t N) : cut l t N ≤ h := by
  by_contra! hlt
  have hmem : h ∈ range (cut l t N) := mem_range.mpr hlt
  rw [range_cut] at hmem
  have hnext := score_le_cut l t (N := N) (h := h + 1)
    (le_trans hlt (cut_le l t N))
  rw [score_succ, ← gain_eq_score_cut, ← hopt] at hnext
  exact (not_lt.mpr hnext) (lt_add_of_pos_right _ (mem_filter.mp hmem).2)

/-- The output-volume term counts all removed output dimensions. -/
theorem volume_eq_layers (m : O → ℕ) {N : ℕ} (hm : ∀ i, m i ≤ N) :
    (Fintype.card O : ℝ) * N - (∑ i, (m i : ℝ)) =
      ∑ k ∈ range N, (lost m (k + 1) : ℝ) := by
  have hs : (∑ i, max ((N : ℝ) - m i) 0) =
      ∑ k ∈ range N, (lost m (k + 1) : ℝ) := by
    clear hm
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [hinge_succ]
      rw [sum_add_distrib, ih, sum_boole, sum_range_succ]
      rfl
  rw [← hs]
  calc
    _ = ∑ i, ((N : ℝ) - m i) := by rw [sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul]
    _ = _ := sum_congr rfl (fun i _ =>
      (max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr (hm i)))).symm)

/-- Total cost before paying the truncated factors. -/
def total (l : I → ℕ) (m : O → ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  (Fintype.card O : ℝ) * N - (∑ i, (m i : ℝ)) + gain l t N

theorem total_eq_layers (l : I → ℕ) (m : O → ℕ) (t : ℝ) {N : ℕ}
    (hm : ∀ i, m i ≤ N) :
    total l m t N = ∑ k ∈ range N, max (lost m (k + 1) : ℝ)
      (t - Fintype.card I + (↑(lost m (k + 1) + remaining l (k + 1)) : ℝ)) := by
  unfold total
  rw [volume_eq_layers m hm, gain_eq_layers, ← sum_add_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← max_add_add_left, add_zero, Nat.cast_add, max_comm]
  congr 1
  ring

/-- One can substitute an externally identified joint rank B at each layer. -/
theorem total_eq_joint (l : I → ℕ) (m : O → ℕ) (t : ℝ) {N : ℕ}
    (hm : ∀ i, m i ≤ N) (B : ℕ → ℕ)
    (hB : ∀ j, 1 ≤ j → j ≤ N → B j = lost m j + remaining l j) :
    total l m t N = ∑ k ∈ range N, max (lost m (k + 1) : ℝ)
      (t - Fintype.card I + B (k + 1)) := by
  rw [total_eq_layers l m t hm]
  refine sum_congr rfl (fun k hk => ?_)
  rw [hB (k + 1) (Nat.succ_pos _) (mem_range.mp hk)]

variable [DecidableEq A]

/-- Indices outside J have not yet been removed. Their weights may have either sign. -/
def fee (s : A → ℝ) (J : Finset A) : ℝ := ∑ i ∈ univ \ J, s i

theorem fee_eq_ite (s : A → ℝ) (u : A → ℕ) (j : ℕ) :
    fee s (removed u j) = ∑ i, if j ≤ u i then s i else 0 := by
  have h : (univ \ removed u j) = univ.filter (fun i => j ≤ u i) := by
    ext i
    simp
  rw [fee, h, sum_filter]

theorem payment_eq_layers (s : A → ℝ) (u : A → ℕ) {N : ℕ}
    (hu : ∀ i, u i ≤ N) :
    (∑ i, s i * u i) = ∑ k ∈ range N, fee s (removed u (k + 1)) := by
  simp_rw [fee_eq_ite]
  rw [sum_comm (s := range N)]
  refine sum_congr rfl (fun i _ => ?_)
  have hs : (range N).filter (fun k => k + 1 ≤ u i) = range (u i) := by
    ext k
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.trans_le (hu i), h⟩⟩
  rw [← sum_filter, hs, sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- Local cost of the subset J at a fixed rank table. -/
def charge (p : ℕ) (t : ℝ) (s : A → ℝ) (r B : Finset A → ℕ) (J : Finset A) : ℝ :=
  max (r J : ℝ) (t - p + B J) + fee s J

/-- Paid value with an optimal integer cut. -/
def paid (l : I → ℕ) (m : O → ℕ) (t : ℝ) (s : A → ℝ) (u : A → ℕ) (N : ℕ) : ℝ :=
  total l m t N + ∑ i, s i * u i

/-- The only geometric interface is the identification of the two rank tables
with the actual counts. Both identities are required only at active levels. -/
structure Realizes (l : I → ℕ) (m : O → ℕ) (u : A → ℕ) (N : ℕ)
    (r B : Finset A → ℕ) : Prop where
  output : ∀ j, 1 ≤ j → j ≤ N → r (removed u j) = lost m j
  joint : ∀ j, 1 ≤ j → j ≤ N → B (removed u j) = r (removed u j) + remaining l j

theorem paid_eq_layers {l : I → ℕ} {m : O → ℕ} (t : ℝ) (s : A → ℝ)
    {u : A → ℕ} {N : ℕ} {r B : Finset A → ℕ}
    (hm : ∀ i, m i ≤ N) (hu : ∀ i, u i ≤ N) (hr : Realizes l m u N r B) :
    paid l m t s u N = ∑ k ∈ range N,
      charge (Fintype.card I) t s r B (removed u (k + 1)) := by
  rw [paid, total_eq_layers l m t hm, payment_eq_layers s u hu, ← sum_add_distrib]
  refine sum_congr rfl (fun k hk => ?_)
  rw [charge, hr.joint _ (Nat.succ_pos k) (mem_range.mp hk),
    hr.output _ (Nat.succ_pos k) (mem_range.mp hk)]

/-- All subsets of factors. -/
def subsets (A : Type*) [Fintype A] : Finset (Finset A) :=
  (univ : Finset A).powerset

theorem subsets_nonempty (A : Type*) [Fintype A] : (subsets A).Nonempty :=
  powerset_nonempty _

omit [DecidableEq A] in
@[simp]
theorem mem_subsets (J : Finset A) : J ∈ subsets A :=
  mem_powerset.mpr (subset_univ _)

/-- The subsets of output rank strictly below D. -/
def annular (D : ℕ) (r : Finset A → ℕ) : Finset (Finset A) :=
  (subsets A).filter (fun J => r J < D)

omit [DecidableEq A] in
@[simp]
theorem mem_annular (D : ℕ) (r : Finset A → ℕ) (J : Finset A) :
    J ∈ annular D r ↔ r J < D := by
  simp [annular]

section Bound

variable {l : I → ℕ} {m : O → ℕ} {u : A → ℕ} {N : ℕ} {r B : Finset A → ℕ}

/-- No nonemptiness hypothesis is needed in this formulation, even for N = 0. -/
theorem layer_bound (t : ℝ) (s : A → ℝ) (hm : ∀ i, m i ≤ N) (hu : ∀ i, u i ≤ N)
    (hr : Realizes l m u N r B) {c : ℝ}
    (hc : ∀ j, 1 ≤ j → j ≤ N →
      c ≤ charge (Fintype.card I) t s r B (removed u j)) :
    N * c ≤ paid l m t s u N := by
  rw [paid_eq_layers t s hm hu hr]
  calc
    _ = ∑ _k ∈ range N, c := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun k hk => hc _ (Nat.succ_pos k) (mem_range.mp hk))

/-- Minimize over any nonempty family containing the encountered subsets. -/
theorem min_bound (t : ℝ) (s : A → ℝ) (hm : ∀ i, m i ≤ N) (hu : ∀ i, u i ≤ N)
    (hr : Realizes l m u N r B) {F : Finset (Finset A)} (hF : F.Nonempty)
    (hactive : ∀ j, 1 ≤ j → j ≤ N → removed u j ∈ F) :
    N * F.inf' hF (charge (Fintype.card I) t s r B) ≤ paid l m t s u N :=
  layer_bound t s hm hu hr (fun j hj hjN => inf'_le _ (hactive j hj hjN))

theorem all_bound (t : ℝ) (s : A → ℝ) (hm : ∀ i, m i ≤ N) (hu : ∀ i, u i ≤ N)
    (hr : Realizes l m u N r B) :
    N * (subsets A).inf' (subsets_nonempty A) (charge (Fintype.card I) t s r B)
      ≤ paid l m t s u N :=
  min_bound t s hm hu hr _ (fun _ _ _ => mem_subsets _)

theorem annular_bound (t : ℝ) (s : A → ℝ) (hm : ∀ i, m i ≤ N) (hu : ∀ i, u i ≤ N)
    (hr : Realizes l m u N r B) (hF : (annular (Fintype.card O) r).Nonempty)
    (hproper : ∀ j, 1 ≤ j → j ≤ N → r (removed u j) < Fintype.card O) :
    N * (annular (Fintype.card O) r).inf' hF (charge (Fintype.card I) t s r B)
      ≤ paid l m t s u N :=
  min_bound t s hm hu hr hF (fun j hj hjN => (mem_annular _ _ _).mpr (hproper j hj hjN))

omit [DecidableEq A] in
/-- A single surviving direction at the largest frequency implies the
strict rank constraint at every smaller frequency, without monotonicity
assumptions on the rank table away from the observed flag. -/
theorem proper_of_top (hr : Realizes l m u N r B) (htop : ∃ i, N ≤ m i)
    (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) : r (removed u j) < Fintype.card O := by
  obtain ⟨i, hi⟩ := htop
  have hp : 0 < remaining m j :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hjN.trans hi⟩⟩
  rw [hr.output _ hj hjN, ← lost_add_remaining m j]
  exact Nat.lt_add_of_pos_right hp

omit [DecidableEq A] in
theorem annular_nonempty (hr : Realizes l m u N r B) (hN : 1 ≤ N)
    (htop : ∃ i, N ≤ m i) : (annular (Fintype.card O) r).Nonempty :=
  ⟨removed u N, (mem_annular _ _ _).mpr (proper_of_top hr htop N hN le_rfl)⟩

theorem annular_bound_of_top (t : ℝ) (s : A → ℝ) (hm : ∀ i, m i ≤ N) (hu : ∀ i, u i ≤ N)
    (hr : Realizes l m u N r B) (hN : 1 ≤ N) (htop : ∃ i, N ≤ m i) :
    N * (annular (Fintype.card O) r).inf' (annular_nonempty hr hN htop)
      (charge (Fintype.card I) t s r B) ≤ paid l m t s u N :=
  annular_bound t s hm hu hr _ (proper_of_top hr htop)

end Bound

end JointRank
