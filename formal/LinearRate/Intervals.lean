import ChainDynamics.Step

/-! Rank deficit and its decomposition into intervals indexed by left endpoints. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

def deficit (x y : X) : ℝ :=
  D.cut (D.dim y) x - D.rankR (x ⊓ y)

def lower (z : X × X) : ℕ := min (D.dim z.1) (D.dim z.2)

def reaches (i : ℕ) : Set (X × X) :=
  {z | D.dim (z.1 ⊓ z.2) < i ∧ i ≤ lower D z}

def interval (i s : ℕ) : Set X :=
  {x | i ≤ D.dim x ∧ i + D.dim x ≤ s}

def level (i : ℕ) (z : X × X) (x : X) : ℝ :=
  bit (reaches D i) z * bit (interval D i (D.dim z.1 + D.dim z.2)) x

theorem deficit_comm (x y : X) : deficit D x y = deficit D y x := by
  simp only [deficit, Dimension.cut, inf_comm x y, min_comm (D.dim x) (D.dim y)]

theorem deficit_nonneg (x y : X) : 0 ≤ deficit D x y := by
  apply sub_nonneg.mpr
  exact Nat.cast_le.mpr (le_min (D.strict.monotone inf_le_left) (D.strict.monotone inf_le_right))

theorem deficit_crossing (z : X × X) : bit (crossings X) z ≤ deficit D z.1 z.2 := by
  by_cases h : z ∈ crossings X
  · have ha := D.strict (lt_of_le_of_ne (inf_le_left : z.1 ⊓ z.2 ≤ z.1)
      (fun he => h (Or.inl (inf_eq_left.mp he))))
    have hb := D.strict (lt_of_le_of_ne (inf_le_right : z.1 ⊓ z.2 ≤ z.2)
      (fun he => h (Or.inr (inf_eq_right.mp he))))
    rw [bit, Set.indicator_of_mem h]
    apply le_sub_iff_add_le.mpr
    change 1 + (D.dim (z.1 ⊓ z.2) : ℝ) ≤ (min (D.dim z.1) (D.dim z.2) : ℕ)
    exact_mod_cast (show 1 + D.dim (z.1 ⊓ z.2) ≤ min (D.dim z.1) (D.dim z.2) by omega)
  · rw [bit, Set.indicator_of_notMem h]
    exact deficit_nonneg D _ _

theorem meet_super (x y z : X) :
    D.rankR (x ⊓ z) + D.rankR (y ⊓ z) ≤
      D.rankR ((x ⊓ y) ⊓ z) + D.rankR ((x ⊔ y) ⊓ z) := by
  have h : (x ⊓ z) ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z := by
    simp only [inf_left_comm, inf_comm, inf_idem]
  rw [← D.rankR_modular, h]
  exact add_le_add le_rfl (D.rankR_mono
    (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)))

theorem deficit_submodular (z : X) : Submodular (fun x => deficit D x z) := by
  intro x y
  simp only [deficit]
  linarith only [D.cut_submodular (D.dim z) x y, meet_super D x y z]

variable [OrderTop X]

def indices : Finset ℕ := Ico 1 (D.dim ⊤)

theorem card_indices : #(indices D) = D.dim ⊤ - 1 := Nat.card_Ico _ _

theorem deficit_le (x y : X) : deficit D x y ≤ ((D.dim ⊤ - 1 : ℕ) : ℝ) := by
  have he := D.strict.monotone (show x ⊔ y ≤ ⊤ from le_top)
  have hm := D.modular x y
  have hl := D.strict.monotone (show x ⊓ y ≤ x from inf_le_left)
  have hr := D.strict.monotone (show x ⊓ y ≤ y from inf_le_right)
  apply sub_le_iff_le_add.mpr
  unfold Dimension.cut Dimension.rankR
  exact_mod_cast (show min (D.dim x) (D.dim y) ≤ D.dim ⊤ - 1 + D.dim (x ⊓ y) by omega)

private theorem count_levels (z : X × X) (s : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, f i = if D.dim (z.1 ⊓ z.2) < i ∧ i ≤ lower D z ∧ i ≤ s then 1 else 0) :
    ∑ i ∈ indices D, f i =
        ((min (lower D z) s - D.dim (z.1 ⊓ z.2) : ℕ) : ℝ) := by
  have hu := D.strict.monotone (show z.1 ⊔ z.2 ≤ ⊤ from le_top)
  have hm := D.modular z.1 z.2
  have he : (indices D).filter
      (fun i => D.dim (z.1 ⊓ z.2) < i ∧ i ≤ lower D z ∧ i ≤ s) =
      Ioc (D.dim (z.1 ⊓ z.2)) (min (lower D z) s) := by
    ext i
    simp only [indices, lower, mem_filter, mem_Ico, mem_Ioc]
    omega
  simp_rw [hf]
  rw [← sum_filter, he, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]

theorem count_reaches (z : X × X) :
    ∑ i ∈ indices D, bit (reaches D i) z = deficit D z.1 z.2 := by
  classical
  have h := count_levels D z (lower D z) (fun i => bit (reaches D i) z) (by
    intro i
    simp [bit, reaches, Set.indicator])
  have hlo : D.dim (z.1 ⊓ z.2) ≤ lower D z :=
    le_min (D.strict.monotone inf_le_left) (D.strict.monotone inf_le_right)
  rw [min_self, Nat.cast_sub hlo] at h
  exact h

theorem count_layer (z : X × X) (x : X) :
    ∑ i ∈ indices D, level D i z x = -change (D.cut (D.dim x)) z := by
  classical
  let a := D.dim (z.1 ⊓ z.2)
  let b := D.dim z.1
  let c := D.dim z.2
  let e := D.dim (z.1 ⊔ z.2)
  let j := D.dim x
  have h := count_levels D z (min j (b + c - j)) (fun i => level D i z x) (by
    intro i
    simp only [level, bit, reaches, Set.indicator, Set.mem_setOf_eq, interval]
    split_ifs <;> try norm_num1
    all_goals
      dsimp [j, b, c] at *
      omega)
  have hm : a + e = b + c := D.modular z.1 z.2
  have ha : a ≤ b := D.strict.monotone inf_le_left
  have hb : a ≤ c := D.strict.monotone inf_le_right
  have he : min (min b c) (min j (b + c - j)) - a + (min a j + min e j) =
      min b j + min c j := by omega
  rw [h]
  change ((min (min b c) (min j (b + c - j)) - a : ℕ) : ℝ) =
    -(((min a j : ℕ) : ℝ) + min e j - (((min b j : ℕ) : ℝ) + min c j))
  have hr := congrArg (fun n : ℕ => (n : ℝ)) he
  simp only [Nat.cast_add] at hr
  linarith only [hr]

end LinearRate
