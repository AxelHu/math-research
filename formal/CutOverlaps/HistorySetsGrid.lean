import CutOverlaps.HistorySetsNets

/-! Nets in one real parameter and the compact arc bound. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
open Metric
open scoped ENNReal NNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


namespace Cap
variable {s : ℝ} {U V : Set ℂ}

theorem interval {l h r : ℝ} (span : l ≤ h) (pos : 0 < r) (small : r < 1) :
    ∃ G : Finset ℝ, (G : Set ℝ) ⊆ Icc l h ∧
      (∀ x ∈ Icc l h, ∃ y ∈ G, dist x y ≤ r) ∧ G.card * r ≤ h-l+1 := by
  let k := ⌊(h-l)/r⌋₊ + 1
  let G := (Finset.range k).image fun i : ℕ => l + (i:ℝ)*r
  have low : (⌊(h-l)/r⌋₊ : ℝ)*r ≤ h-l :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr span) pos.le))
  refine ⟨G,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have bound : i ≤ ⌊(h-l)/r⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have le := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) pos.le).trans low
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  · intro x hx
    let j := ⌊(x-l)/r⌋₊
    have hj : j < k := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) pos.le))
    have lower : (j:ℝ)*r ≤ x-l :=
      (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) pos.le))
    have upper : x-l < ((j:ℝ)+1)*r :=
      (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
    refine ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩,?_⟩
    rw [Real.dist_eq,abs_of_nonneg (by linarith)]
    linarith
  have card : G.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_range k)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show G.card ≤ k from card)) pos.le).trans ?_
  rw [show k = ⌊(h-l)/r⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one]
  linarith

theorem arc {g : ℝ → ℂ} {l h : ℝ} {C : ℝ≥0}
    (span : l ≤ h) (lip : LipschitzOnWith C g (Icc l h)) : Nets (g '' Icc l h) 1 := by
  let D := max (C:ℝ) 1
  have pos : 0 < D := one_pos.trans_le (le_max_right _ _)
  refine ⟨(h-l+1)*D,?_⟩
  intro r hr small
  have live := div_pos hr pos
  obtain ⟨G,sub,cov,cost⟩ := interval span live
    ((div_lt_one pos).mpr (small.trans_le (le_max_right _ _)))
  refine ⟨G.image g,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,near⟩ := cov _ hx
    refine ⟨_,Finset.mem_image_of_mem g hy,?_⟩
    exact (lip.dist_le_mul _ hx _ (sub hy)).trans
      ((mul_le_mul (le_max_left _ _) near dist_nonneg pos.le).trans_eq
        (mul_div_cancel₀ _ pos.ne'))
  rw [Real.rpow_one]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) hr.le).trans ?_
  exact le_trans (by rw [mul_assoc,div_mul_cancel₀ _ pos.ne'])
    (mul_le_mul_of_nonneg_right cost pos.le)

end Cap

end CutOverlaps.History.Sets
