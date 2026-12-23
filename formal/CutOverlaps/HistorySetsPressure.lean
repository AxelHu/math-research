import CutOverlaps.HistorySetsBounds

/-! Fekete's limit along all original lengths, before any
blocking or coordinate change. The pressure uses base two. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

def Z (K : Set ℂ) (F : OpenFamily Ω f) (s : ℝ) (n : ℕ) :=
  part (level F n) (scale K) s

def pressure (K : Set ℂ) (F : OpenFamily Ω f) (s : ℝ) :=
  sInf ((fun n : ℕ => DistinctPressure.Pressure.bits (Z K F s n) / n) '' Set.Ici 1)

theorem scale_nonneg (K : Set ℂ) (a : Function.End Ω) : 0 ≤ scale K a := by
  apply Real.sSup_nonneg
  rintro _ ⟨x,_,rfl⟩
  exact norm_nonneg _

namespace Core
variable (c : Core F K)
include c

theorem Z_pos (s : ℝ) (n : ℕ) : 0 < Z K F s n :=
  part_pos (level_nonempty F n) (fun _ h => c.pos h) s

omit [Nonempty A] in
theorem Z_submult (hs : 0 ≤ s) (m n : ℕ) :
    Z K F s (m+n) ≤ Z K F s m * Z K F s n := by
  unfold Z part
  rw [level_add,Finset.mul_def]
  refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.rpow_nonneg
    (scale_nonneg _ _) _).trans ?_
  rw [Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  exact (Real.rpow_le_rpow (scale_nonneg _ _) (c.submult ha hb) hs).trans_eq
    (Real.mul_rpow (c.pos ha).le (c.pos hb).le)

theorem subadditive (hs : 0 ≤ s) : Subadditive (fun n => DistinctPressure.Pressure.bits (Z K F s n)) :=
  fun m n => (bits_le (c.Z_pos s (m+n)) (c.Z_submult hs m n)).trans_eq
    (bits_mul (c.Z_pos s m) (c.Z_pos s n))

theorem bounded (hs : 0 ≤ s) :
    BddBelow (range fun n : ℕ => DistinctPressure.Pressure.bits (Z K F s n) / n) := by
  obtain ⟨r,hr,small,low⟩ := c.exponential_lower
  refine ⟨s * DistinctPressure.Pressure.bits r,?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n = 0
  · simp only [hn,Nat.cast_zero,div_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hs ((bits_le hr small).trans_eq bits_one)
  obtain ⟨a,ha⟩ := level_nonempty F n
  have sum : scale K a ^ s ≤ Z K F s n :=
    Finset.single_le_sum (f := fun a => scale K a ^ s)
      (fun _ h => Real.rpow_nonneg (c.pos h).le _) ha
  have le := bits_le (Real.rpow_pos_of_pos (pow_pos hr n) s)
    ((Real.rpow_le_rpow (pow_pos hr n).le (low n a ha) hs).trans sum)
  rw [bits_rpow (pow_pos hr n),bits_pow] at le
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  exact (show s * DistinctPressure.Pressure.bits r * n =
    s * (n * DistinctPressure.Pressure.bits r) by ring).trans_le le

theorem limit (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => DistinctPressure.Pressure.bits (Z K F s n) / n) atTop (𝓝 (pressure K F s)) :=
  by simpa only [Subadditive.lim,pressure] using (c.subadditive hs).tendsto_lim (c.bounded hs)

theorem level_gain (hs : 0 ≤ s) (hn : 0 < n) : pressure K F s * n ≤ DistinctPressure.Pressure.bits (Z K F s n) :=
  by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp
    simpa only [Subadditive.lim,pressure] using (c.subadditive hs).lim_le_div (c.bounded hs) hn.ne'

end Core

end CutOverlaps.History.Sets
