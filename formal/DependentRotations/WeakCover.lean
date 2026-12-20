import DependentRotations.WeakCenter

/-!
# The mass of a small ball from bounded matrix coordinates

The index type J can be the pair of matrix indices. No lower comparison
of coordinate distance to group distance or dimension theorem is needed.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset MeasureTheory

variable {G J : Type*}

def closedBall (d : G → G → ℝ) (x : G) (r : ℝ) : Set G := {y | d x y ≤ r}

/-- Coordinates in a fixed cube controlling the distance, with constant C. -/
structure BoxChart (d : G → G → ℝ) (F : G → J → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bounded : ∀ x i, |F x i| ≤ 1
  control : ∀ x y ε, 0 ≤ ε → (∀ i, |F x i - F y i| ≤ ε) → d x y ≤ C * ε

def bin (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) : Fin (2*n+1) :=
  ⟨⌊(n:ℝ) * (x+1)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    have h := (abs_le.mp hx).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]))⟩

theorem bin_close {n : ℕ} (hn : 0 < n) {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
    (h : bin n x hx = bin n y hy) : |x-y| ≤ 1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he := congrArg Fin.val h
  simp only [bin] at he
  have hx' : 0 ≤ x+1 := by linarith only [(abs_le.mp hx).1]
  have hy' : 0 ≤ y+1 := by linarith only [(abs_le.mp hy).1]
  have h1 := Nat.floor_le (mul_nonneg hn'.le hx')
  have h2 := Nat.lt_floor_add_one ((n:ℝ) * (x+1))
  have h3 := Nat.floor_le (mul_nonneg hn'.le hy')
  have h4 := Nat.lt_floor_add_one ((n:ℝ) * (y+1))
  rw [he] at h1 h2
  rw [abs_sub_le_iff, le_div_iff₀ hn', le_div_iff₀ hn']
  constructor <;> linarith only [h1, h2, h3, h4]

variable [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]

theorem color_mass {ι : Type*} [Fintype ι] (f : G → ι) {B : G → Set G} {a : ℝ}
    (ha : 0 ≤ a) (hfit : ∀ x y, f x = f y → y ∈ B x)
    (hB : ∀ x, μ.real (B x) ≤ a) :
    1 ≤ (Fintype.card ι : ℝ) * a := by
  let F := fun i => {x | f x = i}
  have hm (i : ι) : μ.real (F i) ≤ a := by
    by_cases h : ∃ x, f x = i
    · obtain ⟨x, hx⟩ := h
      have hs : F i ⊆ B x := fun y hy => hfit x y (hx.trans (Eq.symm hy))
      exact (measureReal_mono hs).trans (hB x)
    · have he : F i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx⟩
      simpa only [he, measureReal_empty] using ha
  have hfull : (⋃ i, F i) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨f x, rfl⟩
  have h := (measureReal_iUnion_fintype_le (μ := μ) F).trans
    (sum_le_sum (s := univ) fun i _ => hm i)
  simpa only [hfull, probReal_univ, sum_const, card_univ, nsmul_eq_mul] using h

variable [Fintype J] {d : G → G → ℝ} {F : G → J → ℝ} {C : ℝ}

theorem BoxChart.ball_mass (h : BoxChart d F C) {s : ℝ} (hs : 1 ≤ s)
    (e : G) (hu : ∀ x, μ.real (closedBall d x (1/s)) ≤ μ.real (closedBall d e (1/s))) :
    1 ≤ ((2*C+3)*s)^Fintype.card J * μ.real (closedBall d e (1/s)) := by
  classical
  let n := ⌊C*s⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs' := zero_lt_one.trans_le hs
  have hc : C*s ≤ n := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  let color : G → J → Fin (2*n+1) := fun x i => bin n (F x i) (h.bounded x i)
  have hfit (x y : G) (he : color x = color y) : y ∈ closedBall d x (1/s) := by
    refine (h.control x y (1/(n:ℝ)) (by positivity)
      (fun i => bin_close hn (congrFun he i))).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hn' hs', one_mul]
    exact hc
  have hm := color_mass (μ := μ) color measureReal_nonneg hfit hu
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) measureReal_nonneg)
  simp only [n, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  linarith only [Nat.floor_le (mul_nonneg h.nonneg hs'.le), hs]

end DependentRotations.Mixing
