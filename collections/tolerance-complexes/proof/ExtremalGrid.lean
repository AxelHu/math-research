import Mathlib.Analysis.InnerProductSpace.PiL2
import ToleranceClocks.Euclidean
import LerayColours.Centre
import IncidenceBridge

/-!
# Extremal complexes from affine inequalities

With r+1 centres and b+1 extra labels per centre, use r+b variables.
The coordinates in each block sum to one. No positivity is imposed.
-/
noncomputable section
namespace ToleranceBundle.Grid
open Finset ToleranceClocks LerayColours.Example
open scoped Classical

abbrev Space (r b : ℕ) := EuclideanSpace ℝ (Fin r ⊕ Fin b)
abbrev Labels (r b : ℕ) := G (r+1) (b+1)

variable {r b n : ℕ}

def extend (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (motive := fun _ => ℝ) (1 - ∑ k, x k) x

theorem total (x : Fin n → ℝ) : ∑ i, extend x i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [extend]

lemma recover {x : Fin (n+1) → ℝ} (hx : ∑ i, x i = 1) :
    extend (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change 1 - ∑ j : Fin n, x j.succ = x 0
    rw [Fin.sum_univ_succ] at hx
    linarith
  | succ j => rfl

theorem mix {u v : ℝ} (h : u + v = 1) (x y : Fin n → ℝ) (i : Fin (n+1)) :
    extend (fun j => u * x j + v * y j) i =
      u * extend x i + v * extend y i := by
  cases i using Fin.cases with
  | zero =>
    simp only [extend, Fin.cases_zero, sum_add_distrib, ← mul_sum]
    linarith
  | succ j => rfl

def row (z : Space r b) := extend (fun i => z (.inl i))
def col (z : Space r b) := extend (fun j => z (.inr j))

def pack (x : Fin (r+1) → ℝ) (y : Fin (b+1) → ℝ) : Space r b :=
  WithLp.toLp 2 (Sum.elim (fun i : Fin r => x i.succ) (fun j : Fin b => y j.succ))

lemma coordinates {x : Fin (r+1) → ℝ} {y : Fin (b+1) → ℝ}
    (hx : ∑ i, x i = 1) (hy : ∑ j, y j = 1) :
    row (pack x y) = x ∧ col (pack x y) = y :=
  ⟨recover hx, recover hy⟩

/-- A centre tests xᵢ ≤ 0 and a private label tests 2xᵢ + yⱼ ≤ 2. -/
def test (p : Labels r b) : Set (Space r b) :=
  Fin.cases (motive := fun _ => Set (Space r b))
    {z | row z p.1 ≤ 0}
    (fun j => {z | 2 * row z p.1 + col z j ≤ 2}) p.2

lemma convex_test (p : Labels r b) : Convex ℝ (test p) := by
  obtain ⟨i,j⟩ := p
  intro x hx y hy u v hu hv he
  have hx' : row (u • x + v • y) i = u * row x i + v * row y i :=
    mix he (fun k => x (.inl k)) (fun k => y (.inl k)) i
  cases j using Fin.cases with
  | zero =>
    change row x i ≤ 0 at hx
    change row y i ≤ 0 at hy
    change row (u • x + v • y) i ≤ 0
    rw [hx']
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx)
      (mul_nonpos_of_nonneg_of_nonpos hv hy)
  | succ j =>
    have hy' : col (u • x + v • y) j = u * col x j + v * col y j :=
      mix he (fun k => x (.inr k)) (fun k => y (.inr k)) j
    change 2 * row x i + col x j ≤ 2 at hx
    change 2 * row y i + col y j ≤ 2 at hy
    change 2 * row (u • x + v • y) i + col (u • x + v • y) j ≤ 2
    rw [hx',hy']
    linarith only [he, mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]

variable {S : Finset (Labels r b)}

lemma necessary (z : Space r b) (h : ∀ p ∈ S, z ∈ test p) : S ∈ K (r+1) (b+1) := by
  have hx : ∑ i, row z i = 1 := total _
  have hy : ∑ j, col z j = 1 := total _
  rintro (hc|⟨i,_,hi⟩)
  · have hz : ∑ i, row z i ≤ 0 :=
      sum_nonpos fun i _ => h (i,0) (hc (inC.mpr rfl))
    linarith
  have hs : ∑ k ∈ univ.erase i, row z k ≤ 0 := by
    refine sum_nonpos fun k hk => h (k,0) (hi (inE.mpr (.inl ⟨?_,rfl⟩)))
    exact fun he => (mem_erase.mp hk).1 (congrArg Prod.fst he)
  rw [← add_sum_erase _ _ (mem_univ i)] at hx
  have hz : ∑ j, col z j ≤ 0 := by
    apply sum_nonpos
    intro j _
    have hj : 2 * row z i + col z j ≤ 2 :=
      h (i,j.succ) (hi (inE.mpr (.inr ⟨rfl,Fin.succ_ne_zero j⟩)))
    linarith
  linarith


lemma sufficient (hs : S ∈ K (r+1) (b+1)) : ∃ z, ∀ p ∈ S, z ∈ test p := by
  suffices ∃ x : Fin (r+1) → ℝ, ∃ y : Fin (b+1) → ℝ,
      (∑ i, x i = 1) ∧ (∑ j, y j = 1) ∧
      (∀ i, (i,0) ∈ S → x i ≤ 0) ∧
      ∀ i (j : Fin (b+1)), (i,j.succ) ∈ S → 2 * x i + y j ≤ 2 by
    obtain ⟨x,y,hx,hy,hc,hp⟩ := this
    obtain ⟨h1,h2⟩ := coordinates hx hy
    refine ⟨pack x y,?_⟩
    rintro ⟨i,j⟩ h
    cases j using Fin.cases with
    | zero =>
      change row (pack x y) i ≤ 0
      rw [h1]
      exact hc _ h
    | succ j =>
      change 2 * row (pack x y) i + col (pack x y) j ≤ 2
      rw [h1,h2]
      exact hp _ _ h
  obtain ⟨⟨i,q⟩,hiq,hi⟩ := not_subset.mp
    (show ¬ C (r+1) (b+1) ⊆ S from fun h => hs (.inl h))
  have hq : q = 0 := inC.mp hiq
  subst q
  obtain ⟨⟨k,j⟩,hkj,hk⟩ := not_subset.mp
    (show ¬ E (b+1) i ⊆ S from fun h => hs (.inr ⟨i,mem_univ i,h⟩))
  rcases inE.mp hkj with ⟨hne,hj⟩|⟨he,hj⟩
  · change j = 0 at hj
    subst j
    have hki : k ≠ i := fun e => hne (by rw [e])
    refine ⟨fun a => (if a = i then 1/2 else 0) + (if a = k then 1/2 else 0),
      fun v => if v = 0 then 1 else 0, ?_, ?_, ?_, ?_⟩
    · rw [sum_add_distrib]
      norm_num
    · simp
    · intro a ha
      have h1 : a ≠ i := by rintro rfl; exact hi ha
      have h2 : a ≠ k := by rintro rfl; exact hk ha
      simp [h1,h2]
    intro a v _
    by_cases e : a = k
    · subst a
      by_cases ht : v = 0 <;> norm_num [hki,ht]
    simp only [if_neg e]
    split_ifs <;> norm_num
  change k = i at he
  subst k
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ j =>
    refine ⟨fun a => if a = i then 1 else 0,
      fun v => if v = j then 1 else 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro a ha
      have h1 : a ≠ i := by rintro rfl; exact hi ha
      simp [h1]
    intro a v h
    by_cases e : a = i
    · subst a
      have h1 : v ≠ j := by rintro rfl; exact hk h
      norm_num [h1]
    simp only [if_neg e]
    split <;> norm_num

def family (r b : ℕ) : ToleranceTrees.Family (Labels r b) :=
  univ.filter (fun S => S ∈ K (r+1) (b+1))

lemma original (r b : ℕ) : faces (family r b) = K (r+1) (b+1) := by
  ext S
  change S ∈ family r b ↔ _
  simp [family]

theorem realizes (r b : ℕ) : Realizes test (family r b) := by
  refine ⟨convex_test,fun S => ?_⟩
  change S ∈ faces (family r b) ↔ _
  rw [original]
  exact ⟨sufficient,fun ⟨z,h⟩ => necessary z h⟩

theorem dimension (r b : ℕ) : Module.finrank ℝ (Space r b) = r+b := by
  simp [Space, finrank_euclideanSpace]

theorem presented (r b : ℕ) : Presented (family r b) (r+b) := by
  rw [← dimension]
  exact convex_clock (realizes r b)

theorem sharp_centres (hr : 1 ≤ r) (b : ℕ) :
    Presented (family r b) (r+b) ∧
    faces (TolerancePairs.allow (C (r+1) (b+1)) (family r b)) =
      LerayColours.shell (Labels r b) := by
  refine ⟨presented r b,?_⟩
  rw [same_allowed,original,centre (by omega : 2 ≤ r+1)]

theorem sharp_all (r b : ℕ) :
    Presented (family r b) (r+b) ∧
    faces (ToleranceTrees.tolerance 1 (family r b)) = LerayColours.shell (Labels r b) := by
  have h := presented r b
  refine ⟨h,?_⟩
  obtain ⟨_,hc⟩ := h
  rw [same_one hc.closed,original,tolerance _ (by omega : 1 ≤ b+1)]

end ToleranceBundle.Grid
