module
public import CommutingLifts.BranchPencil
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Weighted subspace sums relative to a distinguished quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Branch

open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V]
variable {R : Type*} [CommRing R]

/-- The exterior polynomial of the generator space. -/
def exterior (q a : R) (g : ℕ) := ∏ j ∈ range g, (1 + a * q ^ j)

@[simp] lemma exterior_zero (q a : R) : exterior q a 0 = 1 := by
  simp [exterior]

lemma exterior_succ (q a : R) (n : ℕ) :
    exterior q a (n + 1) = (1 + a) * exterior q (a*q) n := by
  unfold exterior
  rw [prod_range_succ']
  simp only [pow_zero, mul_one, pow_succ', ← mul_assoc]
  exact mul_comm _ _

lemma exterior_add (q a : R) (n m : ℕ) :
    exterior q a (n + m) = exterior q a n * exterior q (a*q^n) m := by
  unfold exterior
  rw [prod_range_add]
  simp only [pow_add, ← mul_assoc]

def term (q a : R) (r : ℕ) := a ^ r * q ^ (r.choose 2)

lemma term_shift (q a : R) (r : ℕ) :
    q ^ r * term q a r = term q (a*q) r := by
  rw [term, term, mul_pow]
  ring

lemma term_succ (q a : R) (r : ℕ) :
    term q a (r+1) = a * term q (a*q) r := by
  rw [← term_shift, term, term, Nat.choose_succ_succ, Nat.choose_one_right, pow_succ, pow_add]
  ring

def interval (A W : Submodule K V) : Finset (Submodule K V) :=
  univ.filter fun D => A ≤ D ∧ D ≤ W

omit [FiniteDimensional K V] [Fintype K] in
@[simp] lemma mem_interval {A W D : Submodule K V} :
    D ∈ interval A W ↔ A ≤ D ∧ D ≤ W := by
  simp [interval]

def diff (W D : Submodule K V) : ℕ := finrank K W - finrank K D

def poly (q a Y : R) (W B D : Submodule K V) :=
  term q a (diff W D) * Y ^ (diff W (D ⊔ B))

/-- B is the inverse image of a distinguished subspace of W/A.
The exponent of Y measures the dimension of W/(D+B). -/
def markedSum (a Y : R) (A B W : Submodule K V) :=
  ∑ D ∈ interval A W, poly (Fintype.card K : R) a Y W B D

variable {A B U H W D : Submodule K V}

omit [Fintype K] [FiniteDimensional K V] in
lemma extensions_eq (H W : Submodule K V) (au : A ≤ U) :
    ((interval A W).filter (fun D => ¬D ≤ H)).filter (fun D => D ⊓ H = U) =
        extensions U H W := by
  ext D
  simp only [mem_filter, mem_interval, mem_extensions]
  constructor
  · rintro ⟨⟨⟨_, dw⟩, dh⟩, eq⟩
    exact ⟨dw, dh, eq⟩
  · rintro ⟨dw, dh, eq⟩
    have ud : U ≤ D := eq ▸ inf_le_left
    exact ⟨⟨⟨au.trans ud, dw⟩, dh⟩, eq⟩

omit [Fintype K] [FiniteDimensional K V] in
lemma split_sum (f : Submodule K V → R) (ah : A ≤ H) (hw : H ≤ W) :
    ∑ D ∈ interval A W, f D =
      ∑ U ∈ interval A H, (f U + ∑ D ∈ extensions U H W, f D) := by
  have cut : (interval A W).filter (· ≤ H) = interval A H := by
    ext D
    simp only [mem_filter, mem_interval]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hw⟩, h.2⟩⟩
  have maps : ∀ D ∈ (interval A W).filter (fun D => ¬D ≤ H), D ⊓ H ∈ interval A H := by
    intro D hd
    exact mem_interval.mpr ⟨le_inf (mem_interval.mp (mem_filter.mp hd).1).1 ah, inf_le_right⟩
  rw [← sum_filter_add_sum_filter_not (interval A W) (· ≤ H) f, cut,
      ← sum_fiberwise_of_maps_to (g := (· ⊓ H)) maps f, sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro U hu
  obtain ⟨au, _⟩ := mem_interval.mp hu
  rw [extensions_eq H W au]

omit [Fintype K] [Fintype V] in
lemma diff_down (e : finrank K W = finrank K H + 1) (uh : U ≤ H) :
    diff W U = diff H U + 1 := by
  have := Submodule.finrank_mono uh
  unfold diff
  omega

omit [Fintype K] [Fintype V] in
lemma weight_fiber (q a Y : R) (bh : B ≤ H)
    (hw : H ≤ W) (e : finrank K W = finrank K H + 1)
    (dw : D ≤ W) (dh : ¬D ≤ H) (meet : D ⊓ H = U) :
    poly q a Y W B D = poly q a Y H B U := by
  have eh : (D ⊔ B) ⊓ H = U ⊔ B := by
    rw [sup_comm D B, sup_inf_assoc_of_le _ bh, meet, sup_comm]
  have j := (rank_jump hw e dw dh).2
  have j' := (rank_jump hw e (sup_le dw (bh.trans hw))
    (fun h => dh (le_sup_left.trans h))).2
  rw [meet] at j
  rw [eh] at j'
  simp only [poly, diff, e, j, j', Nat.add_sub_add_right]

lemma hyperplane_sum (a Y : R) (ab : A ≤ B) (bh : B ≤ H)
    (hw : H ≤ W) (e : finrank K W = finrank K H + 1) :
    markedSum a Y A B W =
      (1 + a*Y) * markedSum (a * (Fintype.card K : R)) Y A B H := by
  let q := (Fintype.card K : R)
  unfold markedSum
  rw [split_sum _ (ab.trans bh) hw, mul_sum]
  apply sum_congr rfl
  intro U hu
  have uh := (mem_interval.mp hu).2
  have fibers : ∑ D ∈ extensions U H W, poly q a Y W B D =
      q ^ diff H U * poly q a Y H B U := by
    rw [sum_congr rfl (g := fun _ => poly q a Y H B U) (by
      intro D hd
      obtain ⟨dw, dh, meet⟩ := mem_extensions.mp hd
      exact weight_fiber q a Y bh hw e dw dh meet)]
    rw [sum_const, extensions_card uh hw e, nsmul_eq_mul, Nat.cast_pow]
    rfl
  rw [fibers]
  change poly q a Y W B U + q ^ diff H U * poly q a Y H B U =
    (1 + a*Y) * poly q (a*q) Y H B U
  rw [poly, diff_down e uh, diff_down e (sup_le uh bh), term_succ, pow_succ,
    poly, poly, ← term_shift]
  ring

lemma factor_sum (a Y : R) (ab : A ≤ B) (bw : B ≤ W) :
    markedSum a Y A B W = exterior (Fintype.card K : R) (a*Y) (diff W B) *
      markedSum (a * (Fintype.card K : R) ^ diff W B) Y A B B := by
  let q := (Fintype.card K : R)
  induction hn : diff W B using Nat.strong_induction_on generalizing W a with
  | ind n ih =>
    rcases bw.eq_or_lt with eq | lt
    · subst W
      simp [diff] at hn
      subst n
      simp
    · obtain ⟨H, bh, hw, e⟩ := hyperplane lt
      have hd : diff H B + 1 = n := (diff_down e bh).symm.trans hn
      have recH := ih (diff H B) (by omega) (a*q) bh rfl
      subst n
      rw [diff_down e bh, hyperplane_sum a Y ab bh hw e, recH, exterior_succ, pow_succ']
      simp only [q, mul_assoc, mul_comm]

omit [FiniteDimensional K V] in
lemma marked_diagonal (a Y : R) (A : Submodule K V) :
    markedSum a Y A A A = 1 := by
  have h : interval A A = {A} := by
    ext U
    rw [mem_interval, mem_singleton, and_comm, le_antisymm_iff]
  rw [markedSum, h, sum_singleton, poly, sup_idem]
  simp [diff, term]

theorem ordinary_sum (a : R) (aw : A ≤ W) :
    ∑ D ∈ interval A W, term (Fintype.card K : R) a (diff W D) =
        exterior (Fintype.card K : R) a (diff W A) := by
  have eq := factor_sum a 1 (le_refl A) aw
  rw [marked_diagonal, mul_one, mul_one] at eq
  simpa [markedSum, poly] using eq

/-- Weighted incidence over a flag A ≤ B ≤ W, with no assumptions on
the coefficient ring. The product separates the two successive ranks. -/
theorem marked_evaluation (a Y : R) (ab : A ≤ B) (bw : B ≤ W) :
    markedSum a Y A B W =
      exterior (Fintype.card K : R) (a*Y) (diff W B) *
        exterior (Fintype.card K : R) (a * (Fintype.card K : R) ^ diff W B) (diff B A) := by
  rw [factor_sum a Y ab bw]
  congr 1
  rw [← ordinary_sum _ ab]
  apply sum_congr rfl
  intro D hd
  have db := (mem_interval.mp hd).2
  rw [poly, sup_eq_right.mpr db]
  simp [diff]

end Branch

end
end CommutingLifts
