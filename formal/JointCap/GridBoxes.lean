import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Card

/-! Axis-parallel half-open cubes of side c exp(-n), translated by an arbitrary
vector. The count applies to all sets of bounded diameter, not just finite lists. -/

noncomputable section

open Real
open scoped Classical

namespace JointCap

variable {ι : Type*}
variable {c n D : ℝ} {o : ι → ℝ} {x y : EuclideanSpace ℝ ι}

/-- Integer coordinates of the translated half-open cube. -/
def cubeLabel (c n : ℝ) (o : ι → ℝ) (x : EuclideanSpace ℝ ι) : ι → ℤ :=
  fun i => ⌊(x i - o i) / (c * exp (-n))⌋

def cubeCount (d : ℕ) (c D : ℝ) : ℕ := (⌈D / c⌉₊ + 1) ^ d

theorem cubeCount_pos (d : ℕ) (c D : ℝ) : 0 < cubeCount d c D :=
  pow_pos (Nat.succ_pos _) _

theorem cubeLabel_eq_iff (hc : 0 < c) (z : ι → ℤ) :
    cubeLabel c n o x = z ↔ ∀ i, x i ∈
      Set.Ico (o i + z i * (c * exp (-n))) (o i + (z i + (1 : ℝ)) * (c * exp (-n))) := by
  have hs := mul_pos hc (exp_pos (-n))
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [cubeLabel, Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs, Set.mem_Ico]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]

theorem cubeLabel_dist (hc : 0 < c) (h : cubeLabel c n o x = cubeLabel c n o y)
    (i : ι) : dist (x i) (y i) < c * exp (-n) := by
  obtain ⟨hl, hu⟩ := (cubeLabel_eq_iff hc _).mp h i
  obtain ⟨hl', hu'⟩ := (cubeLabel_eq_iff (n := n) (o := o) (x := y) hc _).mp rfl i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hl, hu, hl', hu']

variable [Fintype ι]

theorem cubeLabel_diameter (hc : 0 < c) (hd : (Fintype.card ι : ℝ) * c^2 ≤ 1)
    (h : cubeLabel c n o x = cubeLabel c n o y) : dist x y ≤ exp (-n) := by
  rw [EuclideanSpace.dist_eq, sqrt_le_iff]
  refine ⟨(exp_pos _).le, ?_⟩
  have hs := mul_pos hc (exp_pos (-n))
  calc
    _ ≤ Finset.univ.card • (c * exp (-n))^2 := by
      apply Finset.sum_le_card_nsmul
      intro i _
      exact (sq_le_sq₀ dist_nonneg hs.le).mpr (cubeLabel_dist hc h i).le
    _ ≤ _ := by
      rw [nsmul_eq_mul, Finset.card_univ, mul_pow, ← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) hd

theorem cubeLabel_span (hc : 0 < c) (o : ι → ℝ) (h : dist x y ≤ D * exp (-n))
    (i : ι) : cubeLabel c n o x i - cubeLabel c n o y i ≤ (⌈D / c⌉₊ : ℤ) := by
  have hi : x i - y i ≤ D * exp (-n) := by
    have hdist := (PiLp.dist_apply_le x y i).trans h
    rw [Real.dist_eq] at hdist
    exact (le_abs_self _).trans hdist
  have hs := mul_pos hc (exp_pos (-n))
  have hz : D ≤ (⌈D / c⌉₊ : ℝ) * c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have he := mul_le_mul_of_nonneg_right hz (exp_pos (-n)).le
  have hv : (x i - o i) / (c * exp (-n)) ≤
      (y i - o i) / (c * exp (-n)) + (⌈D / c⌉₊ : ℝ) := by
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hs]
    linarith only [hi, he]
  have hf := Int.floor_mono hv
  rw [Int.floor_add_natCast] at hf
  exact sub_le_iff_le_add'.mpr hf

/-- Residues encode a set of labels whose coordinate spans are at most N. -/
def cubeResidue (N : ℕ) (z : ι → ℤ) (i : ι) : Fin (N + 1) :=
  ⟨(z i % ((N : ℤ) + 1)).toNat, by
    have h := Int.emod_lt (z i) (show (N : ℤ) + 1 ≠ 0 by omega)
    omega⟩

omit [Fintype ι] in
theorem cubeResidue_injective {N : ℕ} {s : Set (ι → ℤ)}
    (hs : ∀ z ∈ s, ∀ w ∈ s, ∀ i, z i - w i ≤ (N : ℤ)) :
    Set.InjOn (cubeResidue N) s := by
  intro z hz w hw h
  funext i
  have he := congrArg Fin.val (congrFun h i)
  change (z i % ((N : ℤ) + 1)).toNat = (w i % ((N : ℤ) + 1)).toNat at he
  have hn : (N : ℤ) + 1 ≠ 0 := by omega
  have hm : z i ≡ w i [ZMOD (N : ℤ) + 1] := by
    unfold Int.ModEq
    have hz' := Int.emod_nonneg (z i) hn
    have hw' := Int.emod_nonneg (w i) hn
    omega
  have h₁ := hs z hz w hw i
  have h₂ := hs w hw z hz i
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm.dvd (by omega))).symm

theorem cubeLabel_count (hc : 0 < c) (o : ι → ℝ) {s : Set (EuclideanSpace ℝ ι)}
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D * exp (-n)) :
    (cubeLabel c n o '' s).Finite ∧
      (cubeLabel c n o '' s).ncard ≤ cubeCount (Fintype.card ι) c D := by
  let N := ⌈D / c⌉₊
  have hinj : Set.InjOn (cubeResidue N) (cubeLabel c n o '' s) := by
    apply cubeResidue_injective
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ i
    exact cubeLabel_span hc o (hs x hx y hy) i
  have hmap : Set.MapsTo (cubeResidue N) (cubeLabel c n o '' s) Set.univ :=
    fun _ _ => Set.mem_univ _
  refine ⟨Set.Finite.of_injOn hmap hinj (Set.finite_univ), ?_⟩
  have hcard := Set.ncard_le_ncard_of_injOn (cubeResidue N) (fun _ hx => hmap hx) hinj
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard

end JointCap
