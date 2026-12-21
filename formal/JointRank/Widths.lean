import JointRank.RealFlags

/-!
# Constructing numerical widths from the rank table

For an increasing output rank r and a decreasing residual rank B-r,
the widths can always be chosen from zero, L and the truncation scales.
This is a construction with the actual subsets cut out by the factors.
-/

open Finset

noncomputable section

namespace JointRank

variable {A : Type*} [Fintype A] {p D : ℕ}

/-- Output directions are exposed in increasing order. Independent
additional directions are lost in decreasing order. -/
structure RankTable (p D : ℕ) (r B : Finset A → ℕ) : Prop where
  output_mono : Monotone r
  output_le : ∀ J, r J ≤ D
  output_joint : ∀ J, r J ≤ B J
  residue_anti : Antitone (fun J => B J - r J)
  residue_le : ∀ J, B J - r J ≤ p

theorem realRemoved_mono (u : A → ℝ) : Monotone (realRemoved u) := by
  intro x y hxy i hi
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 hxy⟩

/-- No subset changes up to and including the next listed threshold. -/
theorem next_threshold (u : A → ℝ) {x L : ℝ} (h : x ≤ L) :
    ∃ y ∈ insert L (univ.image u), x ≤ y ∧ y ≤ L ∧ realRemoved u y = realRemoved u x := by
  let S := (insert L (univ.image u)).filter (fun y => x ≤ y)
  have hs : S.Nonempty := ⟨L, mem_filter.mpr ⟨mem_insert_self _ _, h⟩⟩
  obtain ⟨y, hy, he⟩ := exists_mem_eq_inf' hs id
  have hmin : ∀ z ∈ S, y ≤ z := by
    intro z hz
    have hz' : S.inf' hs id ≤ z := inf'_le id hz
    rw [he] at hz'
    exact hz'
  have hxy := (mem_filter.mp hy).2
  refine ⟨y, (mem_filter.mp hy).1, hxy, hmin L (mem_filter.mpr ⟨mem_insert_self _ _, h⟩),
    le_antisymm ?_ (realRemoved_mono u hxy)⟩
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge ?_⟩
  intro hi'
  have him : u i ∈ S :=
    mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)), hi'⟩
  exact (not_lt.mpr (hmin _ him)) (mem_filter.mp hi).2

def widthCandidates (u : A → ℝ) (L : ℝ) (P : Finset A → Prop) [DecidablePred P] : Finset ℝ :=
  insert 0 ((insert L (univ.image u)).filter (fun x => x ≤ L ∧ P (realRemoved u x)))

theorem widthCandidates_nonempty (u : A → ℝ) (L : ℝ) (P : Finset A → Prop) [DecidablePred P] :
    (widthCandidates u L P).Nonempty := ⟨0, mem_insert_self _ _⟩

/-- The last threshold at which the given direction is still present. -/
def width (u : A → ℝ) (L : ℝ) (P : Finset A → Prop) [DecidablePred P] : ℝ :=
  (widthCandidates u L P).sup' (widthCandidates_nonempty u L P) id

theorem width_mem (u : A → ℝ) (L : ℝ) (P : Finset A → Prop) [DecidablePred P] :
    width u L P ∈ widthCandidates u L P := by
  obtain ⟨x, hx, he⟩ := exists_mem_eq_sup' (widthCandidates_nonempty u L P) id
  rw [width, he]
  exact hx

theorem width_cases (u : A → ℝ) (L : ℝ) (P : Finset A → Prop) [DecidablePred P] :
    width u L P = 0 ∨ width u L P = L ∨ ∃ i, width u L P = u i := by
  rcases mem_insert.mp (width_mem u L P) with h | h
  · exact Or.inl h
  right
  rcases mem_insert.mp (mem_filter.mp h).1 with h' | h'
  · exact Or.inl h'
  obtain ⟨i, _, hi⟩ := mem_image.mp h'
  exact Or.inr ⟨i, hi.symm⟩

theorem width_bounds (u : A → ℝ) {L : ℝ} (hL : 0 ≤ L) (P : Finset A → Prop)
    [DecidablePred P] : width u L P ∈ Set.Icc 0 L := by
  refine ⟨le_sup' (s := widthCandidates u L P) id (mem_insert_self _ _), ?_⟩
  apply (sup'_le_iff _ _).mpr
  intro x hx
  rcases mem_insert.mp hx with h | h
  · exact h.le.trans hL
  · exact (mem_filter.mp h).2.1

theorem width_spec (u : A → ℝ) {x L : ℝ} (hx : x ∈ Set.Ioc 0 L)
    (P : Finset A → Prop) [DecidablePred P] (hP : Antitone P) :
    x ≤ width u L P ↔ P (realRemoved u x) := by
  constructor
  · intro h
    have hm := (mem_insert.mp (width_mem u L P)).resolve_left (hx.1.trans_le h).ne'
    exact hP (realRemoved_mono u h) (mem_filter.mp hm).2.2
  · intro h
    obtain ⟨y, hy, hxy, hyL, he⟩ := next_threshold u hx.2
    have hp : y ∈ widthCandidates u L P :=
      mem_insert_of_mem (mem_filter.mpr ⟨hy, hyL, he.symm ▸ h⟩)
    exact hxy.trans (le_sup' id hp)

/-- Output label i is still present as long as the exposed rank is at most i. -/
def outputWidths (D : ℕ) (r : Finset A → ℕ) (u : A → ℝ) (L : ℝ) (i : Fin D) : ℝ :=
  width u L (fun J => r J ≤ i.val)

/-- Input label i survives while it is below the residual rank. -/
def inputWidths (p : ℕ) (r B : Finset A → ℕ) (u : A → ℝ) (L : ℝ) (i : Fin p) : ℝ :=
  width u L (fun J => i.val < B J - r J)

private theorem fin_count {a d : ℕ} (ha : a ≤ d) :
    ((univ : Finset (Fin d)).filter (fun i => i.val < a)).card = a := by
  calc
    _ = (range a).card := by
      refine card_bij (fun i _ => i.val) ?_ ?_ ?_
      · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
      · exact fun _ _ _ _ he => Fin.val_injective he
      · intro b hb
        have hba := mem_range.mp hb
        exact ⟨⟨b, hba.trans_le ha⟩, mem_filter.mpr ⟨mem_univ _, hba⟩, rfl⟩
    _ = a := card_range a

section Table

variable {r B : Finset A → ℕ} (hr : RankTable p D r B) (u : A → ℝ) {x L : ℝ}

include hr

theorem RankTable.output_spec (i : Fin D) (hx : x ∈ Set.Ioc 0 L) :
    outputWidths D r u L i < x ↔ i.val < r (realRemoved u x) := by
  have hP : Antitone (fun J => r J ≤ i.val) := fun _ _ hj h => (hr.output_mono hj).trans h
  simpa only [not_le] using not_congr (width_spec u hx (fun J => r J ≤ i.val) hP)

theorem RankTable.input_spec (i : Fin p) (hx : x ∈ Set.Ioc 0 L) :
    x ≤ inputWidths p r B u L i ↔ i.val < B (realRemoved u x) - r (realRemoved u x) :=
  width_spec u hx _ (fun _ _ h hi => lt_of_lt_of_le hi (hr.residue_anti h))

theorem RankTable.flag (L : ℝ) :
    ContinuousFlag (inputWidths p r B u L) (outputWidths D r u L) u L r B := by
  constructor
  · intro x hx
    unfold realLost realRemoved
    simp_rw [hr.output_spec u _ hx]
    exact (fin_count (hr.output_le _)).symm
  · intro x hx
    unfold realRemaining
    simp_rw [hr.input_spec u _ hx]
    rw [fin_count (hr.residue_le _), Nat.add_sub_of_le (hr.output_joint _)]

theorem RankTable.top_iff (hL : 0 < L) :
    (∃ i, L ≤ outputWidths D r u L i) ↔ r (realRemoved u L) < D := by
  have hs : ∀ i, L ≤ outputWidths D r u L i ↔ r (realRemoved u L) ≤ i.val :=
    fun i => by
      simpa only [not_lt] using not_congr (hr.output_spec u i (x := L) ⟨hL, le_rfl⟩)
  constructor
  · rintro ⟨i, hi⟩
    exact ((hs i).mp hi).trans_lt i.isLt
  · intro h
    exact ⟨⟨_, h⟩, (hs _).mpr le_rfl⟩

end Table


section TableBounds

variable {r B : Finset A → ℕ} (hr : RankTable p D r B)

theorem inputWidths_bounds (p : ℕ) (r B : Finset A → ℕ) (u : A → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (i : Fin p) :
    inputWidths p r B u L i ∈ Set.Icc 0 L :=
  width_bounds u hL _

theorem outputWidths_bounds (D : ℕ) (r : Finset A → ℕ) (u : A → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (i : Fin D) :
    outputWidths D r u L i ∈ Set.Icc 0 L :=
  width_bounds u hL _

/-- Widths at integer scales, reconstructed from the same rank table. -/
def natInputs (p : ℕ) (r B : Finset A → ℕ) (u : A → ℕ) (N : ℕ) : Fin p → ℕ :=
  grid (inputWidths p r B (fun i => u i) N)

def natOutputs (D : ℕ) (r : Finset A → ℕ) (u : A → ℕ) (N : ℕ) : Fin D → ℕ :=
  grid (outputWidths D r (fun i => u i) N)

theorem natInputs_le (p : ℕ) (r B : Finset A → ℕ) (u : A → ℕ) (N : ℕ) (i : Fin p) :
    natInputs p r B u N i ≤ N :=
  grid_le (fun j => (inputWidths_bounds p r B (fun a => u a) (Nat.cast_nonneg N) j).2) i

theorem natOutputs_le (D : ℕ) (r : Finset A → ℕ) (u : A → ℕ) (N : ℕ) (i : Fin D) :
    natOutputs D r u N i ≤ N :=
  grid_le (fun j => (outputWidths_bounds D r (fun a => u a) (Nat.cast_nonneg N) j).2) i

theorem dilate_one {E : Type*} (w : E → ℝ) : dilate 1 w = w := by
  funext i
  simp [dilate]

include hr

theorem RankTable.discrete_flag (u : A → ℕ) (N : ℕ) :
    Realizes (natInputs p r B u N) (natOutputs D r u N) u N r B := by
  let v : A → ℝ := fun i => u i
  have h := (hr.flag v (N : ℝ)).onGrid (N := N) (a := 1) one_pos (one_mul _)
  rw [dilate_one, dilate_one, dilate_one] at h
  have hh := h.realizes (fun i => (inputWidths_bounds p r B v (Nat.cast_nonneg N) i).1)
    (fun i => (outputWidths_bounds D r v (Nat.cast_nonneg N) i).1) (fun i => Nat.cast_nonneg _)
  have hv : grid v = u := by funext i; exact Nat.floor_natCast _
  rw [hv] at hh
  exact hh

variable [DecidableEq A]

theorem RankTable.discrete_bound (t : ℝ) (s : A → ℝ) {u : A → ℕ} {N : ℕ}
    (hu : ∀ i, u i ≤ N) :
    N * (subsets A).inf' (subsets_nonempty A) (charge p t s r B) ≤
      paid (natInputs p r B u N) (natOutputs D r u N) t s u N := by
  simpa only [Fintype.card_fin] using
    all_bound t s (natOutputs_le D r u N) hu (hr.discrete_flag u N)

theorem RankTable.real_bound (t : ℝ) (s : A → ℝ) {u : A → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hu : ∀ i, u i ∈ Set.Icc 0 L) :
    L * (subsets A).inf' (subsets_nonempty A) (charge p t s r B) ≤
      realPaid (inputWidths p r B u L) (outputWidths D r u L) t s u L
        (realCut (inputWidths p r B u L) t L) := by
  simpa only [Fintype.card_fin] using real_all_bound t s hL
    (fun i => (inputWidths_bounds p r B u hL i).1)
    (outputWidths_bounds D r u hL) hu (hr.flag u L)

/-- For the reconstructed widths only the terminal subset has to be tested. -/
theorem RankTable.real_annular (t : ℝ) (s : A → ℝ) {u : A → ℝ} {L : ℝ}
    (hL : 0 < L) (hu : ∀ i, u i ∈ Set.Icc 0 L)
    (hproper : r (realRemoved u L) < D) :
    ∃ hF : (annular D r).Nonempty,
      L * (annular D r).inf' hF (charge p t s r B) ≤
        realPaid (inputWidths p r B u L) (outputWidths D r u L) t s u L
          (realCut (inputWidths p r B u L) t L) := by
  have hF : (annular D r).Nonempty :=
    ⟨realRemoved u L, (mem_annular _ _ _).mpr hproper⟩
  refine ⟨hF, ?_⟩
  have hactive : ∀ x, x ∈ Set.Ioc 0 L → realRemoved u x ∈ annular D r :=
    fun x hx => (mem_annular _ _ _).mpr ((hr.output_mono (realRemoved_mono u hx.2)).trans_lt
      hproper)
  simpa only [Fintype.card_fin] using real_min_bound t s hL.le
    (fun i => (inputWidths_bounds p r B u hL.le i).1)
    (outputWidths_bounds D r u hL.le) hu (hr.flag u L) hF hactive

theorem RankTable.discrete_annular (t : ℝ) (s : A → ℝ) {u : A → ℕ} {N : ℕ}
    (hu : ∀ i, u i ≤ N) (hproper : r (removed u N) < D) :
    ∃ hF : (annular D r).Nonempty,
      N * (annular D r).inf' hF (charge p t s r B) ≤
        paid (natInputs p r B u N) (natOutputs D r u N) t s u N := by
  have hF : (annular D r).Nonempty :=
    ⟨removed u N, (mem_annular _ _ _).mpr hproper⟩
  refine ⟨hF, ?_⟩
  have hactive : ∀ j, 1 ≤ j → j ≤ N → removed u j ∈ annular D r := by
    intro j _ hjN
    have hsub : removed u j ⊆ removed u N := by
      intro i hi
      exact (mem_removed _ _ _).mpr (lt_of_lt_of_le ((mem_removed _ _ _).mp hi) hjN)
    exact (mem_annular _ _ _).mpr ((hr.output_mono hsub).trans_lt hproper)
  simpa only [Fintype.card_fin] using
    min_bound t s (natOutputs_le D r u N) hu (hr.discrete_flag u N) hF hactive

end TableBounds

end JointRank
