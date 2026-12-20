import AnalyticOverlaps.SlotPosterior

/-! Local comparison of candidates. The two deterministic inputs concern
one separated target and an observed suffix. The probabilistic input will
concern a single prescribed pair of windows only. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {A G C Y Z : Type*} {k : ℕ}

/-- A window whose left end is the current slot. -/
def window (r : Row A k) (i : Fin k) (m : ℕ) (h : i.val + m ≤ k) : Row A m :=
  fun j => r ⟨i.val + j.val, by omega⟩

def initial {L : ℕ} (r : Row A L) (m : ℕ) (h : m ≤ L) : Row A m :=
  fun j => r (Fin.castLE h j)

lemma initial_window {i : Fin k} {m L : ℕ} (r : Row A k) (h : i.val + L ≤ k)
    (hm : m ≤ L) :
    initial (window r i L h) m hm = window r i m (by omega) := rfl

lemma window_one (r : Row A k) (i : Fin k) (h : i.val + 1 ≤ k) :
    window r i 1 h = fun _ => r i := by
  funext j
  unfold window
  simp

/-- The predicate for a return after an entire nonempty window. It may
depend on the left endpoint and the shared guard spelling. -/
abbrev Returns (A G : Type*) (k : ℕ) :=
  Fin k → (L : ℕ) → Row A L → Row A L → G → Prop

def First (T : Returns A G k) (i : Fin k) (L : ℕ)
    (u v : Row A L) (g : G) : Prop :=
  T i L u v g ∧ ∀ m, 0 < m → ∀ h : m < L,
    ¬T i m (initial u m h.le) (initial v m h.le) g

/-- The first difference cannot be a return. Equality of observations
with the true prefix fixed forces a terminal return on the remaining row. -/
structure Endpoints (T : Returns A G k) (b : A → Y) (c : A → C)
    (z : Sample A G k → Z) : Prop where
  separated : ∀ (i : Fin k) (x y : A) (g : G), c y = c x → b y ≠ b x →
    ¬T i 1 (fun _ => x) (fun _ => y) g
  terminal : ∀ (i : Fin k) (r s : Row A k) (g : G),
    (∀ j, c (s j) = c (r j)) → z (s,g) = z (r,g) →
    (∀ j : Fin k, j < i → s j = r j) → b (s i) ≠ b (r i) →
    T i (k - i.val) (window r i _ (by omega)) (window s i _ (by omega)) g

def Possible (T : Returns A G k) (c : A → C) (r : Row A k)
    (i : Fin k) (L : ℕ) (g : G) : Prop :=
  ∃ h : i.val + L ≤ k, ∃ v : Row A L,
    (∀ j, c (v j) = c (window r i L h j)) ∧ First T i L (window r i L h) v g

variable {T : Returns A G k} {b : A → Y} {c : A → C} {z : Sample A G k → Z}

/-- No enumeration outside the first return window is needed. Equal
targets and arbitrary refined labels are allowed after the first slot. -/
lemma Collision.first_return (he : Endpoints T b c z)
    {r : Row A k} {i : Fin k} {g : G} (hc : Collision c b z r i g) :
    ∃ j ∈ range (k-1), Possible T c r i (j+2) g := by
  obtain ⟨s, hsame, hz, hp, hb⟩ := hc
  let P := fun L : ℕ => 0 < L ∧ ∃ h : i.val + L ≤ k,
    T i L (window r i L h) (window s i L h) g
  have hex : ∃ L, P L :=
    ⟨k - i.val, by omega, by omega, he.terminal i r s g hsame hz hp hb⟩
  let L := Nat.find hex
  obtain ⟨hpos, hfit, ht⟩ : P L := Nat.find_spec hex
  have hne : L ≠ 1 := by
    intro hL
    have h1 : P 1 := hL ▸ (show P L from Nat.find_spec hex)
    obtain ⟨_, h1fit, h1t⟩ := h1
    rw [window_one r i h1fit, window_one s i h1fit] at h1t
    exact he.separated i (r i) (s i) g (hsame i) hb h1t
  have htwo : 2 ≤ L := by omega
  have hpossible : Possible T c r i L g := by
    refine ⟨hfit, window s i L hfit, fun j => hsame _, ht, ?_⟩
    intro m hm hml hret
    rw [initial_window, initial_window] at hret
    exact Nat.find_min hex hml ⟨hm, by omega, hret⟩
  refine ⟨L-2, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel htwo]
  exact hpossible

variable [Fintype G] {q : G → ℝ}

lemma prob_cover {I : Type*} (hq : ∀ g, 0 < q g) (s : Finset I)
    (E : G → Prop) (F : I → G → Prop) (cost : I → ℝ)
    (hcover : ∀ g, E g → ∃ i ∈ s, F i g)
    (hcost : ∀ i ∈ s, prob q (F i) ≤ cost i) :
    prob q E ≤ ∑ i ∈ s, cost i := by
  calc
    _ ≤ ∑ g, q g * ∑ i ∈ s, hit (F i g) := by
      refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (hq g).le
      by_cases he : E g
      · obtain ⟨i, hi, hf⟩ := hcover g he
        exact (hit_mono (fun _ : E g => hf)).trans
          (single_le_sum (f := fun j => hit (F j g)) (fun _ _ => hit_nonneg _) hi)
      · simp only [hit, if_neg he]
        exact sum_nonneg (fun i _ => hit_nonneg _)
    _ = ∑ i ∈ s, prob q (F i) := by simp only [prob, mul_sum]; rw [sum_comm]
    _ ≤ _ := sum_le_sum hcost

/-- A bound for one fixed pair of target lists with the same coarse
labels. Only their own common guards are random. -/
def FirstBound (T : Returns A G k) (q : G → ℝ) (c : A → C) (cost : ℕ → ℝ) : Prop :=
  ∀ (i : Fin k) (L : ℕ), 2 ≤ L → i.val + L ≤ k →
    ∀ u v : Row A L, (∀ j, c (v j) = c (u j)) → prob q (First T i L u v) ≤ cost L

variable [Fintype A] {cost : ℕ → ℝ} {M : ℝ}

lemma possible_cost (hq : ∀ g, 0 < q g) (hf : FirstBound T q c cost)
    (hcard : (Fintype.card A : ℝ) ≤ M) (hc : ∀ L, 0 ≤ cost L)
    (r : Row A k) (i : Fin k) (L : ℕ) (hL : 2 ≤ L) :
    prob q (Possible T c r i L) ≤ M^L * cost L := by
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) hcard
  by_cases h : i.val + L ≤ k
  · let u := window r i L h
    let F := fun (v : Row A L) (g : G) =>
      (∀ j, c (v j) = c (u j)) ∧ First T i L u v g
    have hu : ∀ v ∈ univ, prob q (F v) ≤ cost L := by
      intro v _
      by_cases he : ∀ j, c (v j) = c (u j)
      · simpa [F, he] using hf i L hL h u v he
      · simp [prob, F, he, hit, hc L]
    have hcover : ∀ g, Possible T c r i L g → ∃ v ∈ univ, F v g := by
      rintro g ⟨_, v, hv⟩
      exact ⟨v, mem_univ _, hv⟩
    refine (prob_cover hq univ _ F (fun _ => cost L) hcover hu).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hc L)
    simp only [Row, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard L
  · have hz (g : G) : ¬Possible T c r i L g := fun h' => h h'.choose
    simpa [prob, hit, hz] using mul_nonneg (pow_nonneg hM L) (hc L)

theorem collision_cost (hq : ∀ g, 0 < q g) (he : Endpoints T b c z)
    (hf : FirstBound T q c cost) (hcard : (Fintype.card A : ℝ) ≤ M)
    (hc : ∀ L, 0 ≤ cost L) (r : Row A k) (i : Fin k) :
    prob q (Collision c b z r i) ≤ ∑ j ∈ range (k-1), M^(j+2) * cost (j+2) := by
  exact prob_cover hq _ _ (fun j => Possible T c r i (j+2)) _
    (fun _ hc => hc.first_return he)
    (fun _ _ => possible_cost hq hf hcard hc r i _ (by omega))

end AnalyticOverlaps.Slot
