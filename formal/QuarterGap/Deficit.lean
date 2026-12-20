import QuarterGap.Spatial

/-! Replace an assumed small-ball bound by an explicit function of
the law of the two observations. This also allows dependence between
the high and low coordinates within a duration class. -/

noncomputable section

namespace QuarterGap

open Finset Real

variable {A : Type*} [Fintype A]

def tests (D : A → ℕ) (k : ℕ) (a : A) : Finset (ℕ × A) :=
  (range (k+1) ×ˢ univ).filter (fun q => D q.2 = D a)

theorem tests_nonempty (D : A → ℕ) (k : ℕ) (a : A) : (tests D k a).Nonempty :=
  ⟨(0,a),by simp [tests]⟩

def ratio (P : Law A) (X Y : A → ℝ) (k : ℕ) (r C : ℝ)
    (a : A) (q : ℕ × A) : ℝ :=
  let D := P.bucket (cell X) k
  let B := univ.filter (fun j => cell X j = cell X q.2 ∧ |Y j - Y a| ≤ C * width k q.1)
  P.weight B / P.mass (cell X) (cell X q.2) * exp (r * bits (min q.1 (D a)))

def deficit (P : Law A) (X Y : A → ℝ) (k : ℕ) (r C : ℝ) (a : A) : ℝ :=
  let D := P.bucket (cell X) k
  log (max (5 + 4*C) ((tests D k a).sup' (tests_nonempty D k a) (ratio P X Y k r C a)))

theorem deficit_exp (P : Law A) (X Y : A → ℝ) (k : ℕ) (r : ℝ) {C : ℝ}
    (hC : 1 ≤ C) (a : A) : 5 + 4*C ≤ exp (deficit P X Y k r C a) := by
  unfold deficit
  dsimp only
  rw [exp_log (lt_of_lt_of_le (show 0 < 5+4*C by linarith) (le_max_left _ _))]
  exact le_max_left _ _

theorem deficit_nonneg (P : Law A) (X Y : A → ℝ) (k : ℕ) (r : ℝ) {C : ℝ}
    (hC : 1 ≤ C) (a : A) : 0 ≤ deficit P X Y k r C a :=
  one_le_exp_iff.mp ((show 1 ≤ 5+4*C by linarith).trans (deficit_exp P X Y k r hC a))

theorem deficit_regular [DecidableEq A] (P : Law A) (X Y : A → ℝ) (k : ℕ)
    (r : ℝ) {C : ℝ} (hC : 1 ≤ C) (a : A) :
    Regular P X Y k r (deficit P X Y k r C a) C (univ.erase a) := by
  intro a' ha i hi b hb
  have he : a' = a := by
    by_contra h
    exact ha (mem_erase.mpr ⟨h,mem_univ _⟩)
  subst a'
  let D := P.bucket (cell X) k
  have hm : (i,b) ∈ tests D k a :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),mem_univ _⟩,hb⟩
  have hc := le_sup' (ratio P X Y k r C a) hm
  have hs : ratio P X Y k r C a (i,b) ≤ exp (deficit P X Y k r C a) := by
    unfold deficit
    dsimp only
    rw [exp_log (lt_of_lt_of_le (show 0 < 5+4*C by linarith) (le_max_left _ _))]
    exact hc.trans (le_max_right _ _)
  rw [exp_sub]
  exact (div_le_iff₀ (P.mass_pos _ _)).mp ((le_div_iff₀ (exp_pos _)).mpr hs)

end QuarterGap
