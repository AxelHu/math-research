import AnalyticOverlaps.SlotBounds

/-! A local comparison can be tested using just the guards in its own
window. The probability on these guards agrees with the full-row law. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset
open scoped Classical

variable {A G C : Type*} {k m : ℕ}

def select (e : Fin m → Fin k) (r : Row G k) : Row G m :=
  fun i => r (e i)

variable [Fintype G] {q : G → ℝ}

/-- The joint mass of prescribed entries of an independent row. -/
lemma select_mass (hq1 : ∑ a, q a = 1) {e : Fin m → Fin k} (he : Function.Injective e)
    (y : Row G m) :
    ∑ r : Row G k, wordLaw q k r * hit (select e r = y) = wordLaw q m y := by
  let u := fun (i : Fin k) (a : G) =>
    if ∀ j, e j = i → a = y j then q a else 0
  have hrow (r : Row G k) : ∏ i, u i (r i) = wordLaw q k r * hit (select e r = y) := by
    have h : (∀ i j, e j = i → r i = y j) ↔ select e r = y := by
      constructor
      · intro h
        exact funext fun j => h (e j) j rfl
      · rintro hr _ j rfl
        exact congrFun hr j
    by_cases hy : select e r = y <;>
      simp only [u, Fintype.prod_ite_zero, h, hy, wordLaw, hit, mul_ite, mul_one, mul_zero]
  have hentry (j : Fin m) : ∑ a, u (e j) a = q (y j) := by
    have h (a : G) : (∀ t, e t = e j → a = y t) ↔ a = y j := by
      constructor
      · intro h
        exact h j rfl
      · intro ha t ht
        exact ha.trans (congrArg y (he ht).symm)
    simp only [u, h, Fintype.sum_ite_eq']
  have hout (i : Fin k) (hi : i ∉ univ.image e) : ∑ a, u i a = 1 := by
    have h (a : G) : ∀ j, e j = i → a = y j :=
      fun j hj => False.elim (hi (mem_image.mpr ⟨j, mem_univ j, hj⟩))
    simpa only [u, if_pos (h _)] using hq1
  calc
    _ = ∑ r : Row G k, ∏ i, u i (r i) := sum_congr rfl (fun r _ => (hrow r).symm)
    _ = ∏ i, ∑ a, u i a := (Fintype.prod_sum (κ := fun _ : Fin k => G) u).symm
    _ = ∏ i ∈ univ.image e, ∑ a, u i a :=
      (prod_subset (subset_univ _) (fun i _ hi => hout i hi)).symm
    _ = _ := by rw [prod_image he.injOn]; simp only [hentry, wordLaw]

lemma prob_select (hq1 : ∑ a, q a = 1) {e : Fin m → Fin k} (he : Function.Injective e)
    (E : Row G m → Prop) :
    prob (wordLaw q k) (fun r => E (select e r)) = prob (wordLaw q m) E := by
  unfold prob
  simp_rw [← select_mass hq1 he]
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Row G m)))]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single (select e r)]
  · simp [hit]
  · intro y _ hy
    simp [hit, Ne.symm hy]
  · simp

lemma prob_mono (hq : ∀ a, 0 < q a) {E F : G → Prop} (hle : ∀ g, E g → F g) :
    prob q E ≤ prob q F :=
  sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hit_mono (hle g)) (hq g).le)

/-- L targets have exactly L-1 intervening guards. -/
abbrev LocalTest (A G : Type*) :=
  (L : ℕ) → Row A L → Row A L → Row G (L-1) → Prop

def LocalFirst (T : LocalTest A G) (L : ℕ) (u v : Row A L) (g : Row G (L-1)) : Prop :=
  T L u v g ∧ ∀ m, 0 < m → ∀ h : m < L,
    ¬T m (initial u m h.le) (initial v m h.le) (initial g (m-1) (by omega))

/-- The probability input refers only to a fixed pair under its own
law of intervening guards. -/
def LocalBound (T : LocalTest A G) (q : G → ℝ) (c : A → C) (cost : ℕ → ℝ)
    (k : ℕ) : Prop :=
  ∀ (L : ℕ), 2 ≤ L → L ≤ k → ∀ u v : Row A L, (∀ j, c (v j) = c (u j)) →
    prob (wordLaw q (L-1)) (LocalFirst T L u v) ≤ cost L

def guardIndex (i : Fin k) (L : ℕ) (h : i.val + L ≤ k) : Fin (L-1) → Fin (k-1) :=
  fun j => ⟨i.val + j.val, by omega⟩

lemma guardIndex_injective (i : Fin k) (L : ℕ) (h : i.val + L ≤ k) :
    Function.Injective (guardIndex i L h) := by
  intro a b he
  apply Fin.ext
  have hval := congrArg Fin.val he
  dsimp [guardIndex] at hval
  omega

def liftTest (T : LocalTest A G) (k : ℕ) : Returns A (Row G (k-1)) k :=
  fun i L u v g => ∃ h : i.val + L ≤ k, T L u v (select (guardIndex i L h) g)

omit [Fintype G] in
lemma First.localize {T : LocalTest A G} {i : Fin k} {L : ℕ}
    {u v : Row A L} {g : Row G (k-1)}
    (h : First (liftTest T k) i L u v g) (hfit : i.val + L ≤ k) :
    LocalFirst T L u v (select (guardIndex i L hfit) g) := by
  obtain ⟨⟨_, ht⟩, hf⟩ := h
  refine ⟨ht, ?_⟩
  intro m hm hml hr
  exact hf m hm hml ⟨by omega, hr⟩

theorem LocalBound.lift {T : LocalTest A G} {c : A → C} {cost : ℕ → ℝ}
    (hb : LocalBound T q c cost k) (hq : ∀ g, 0 < q g) (hq1 : ∑ g, q g = 1) :
    FirstBound (liftTest T k) (wordLaw q (k-1)) c cost := by
  intro i L hL hfit u v hc
  refine (prob_mono (wordLaw_pos hq (k-1)) (F := fun g =>
    LocalFirst T L u v (select (guardIndex i L hfit) g))
    (fun _ h => h.localize hfit)).trans ?_
  rw [prob_select hq1 (guardIndex_injective i L hfit)]
  exact hb L hL (by omega) u v hc

end AnalyticOverlaps.Slot
