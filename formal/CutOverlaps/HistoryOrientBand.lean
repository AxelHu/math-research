import CutOverlaps.HistoryOrientSmall
import CutOverlaps.HistoryProfileMap

/-! Cost and entropy windows of a product of finite words. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

theorem level_map {π : X → Y} (mp : MeasurePreserving π μ ν) (f : Y → ℂ) :
    level μ (f ∘ π) = level ν f := by
  funext m
  exact GroupGain.cost_map μ ν mp (fun i => planeBin m (f i))

theorem finer (f : X → ℂ) (v J : ℕ) :
    (Dictionary.label (fun i => planeBin (v+J) (f i))).refines
      (Dictionary.label (fun i => planeBin v (f i))) := by
  intro x y h
  exact monotone (X := Unit) f (Nat.le_add_right v J) ((),x) (show
    ((),y) ∈ (row Unit f (v+J)).atPoint ((),x) from h)

theorem gap_le (f : X → ℂ) (pos : 0 ≤ δ) (J v : ℕ) :
    gap (level μ f) J δ v ≤ δ*J := by
  have h : level μ f v ≤ level μ f (v+J) :=
    Tail.H_mono (finer f v J)
  exact max_le (by positivity) (sub_le_self _ (sub_nonneg.mpr h))

variable (ρ : ℕ → ℝ)

theorem band_zero (J : ℕ) (δ : ℝ) (n : ℕ) : band ρ J δ 0 n = deficit ρ n J δ := by
  simp only [band,zero_add,Nat.Ico_zero_eq_range,gap,deficit]

theorem band_add (J : ℕ) (δ : ℝ) (u n m : ℕ) :
    band ρ J δ u (n+m) = band ρ J δ u n + band ρ J δ (u+n) m := by
  rw [band,band,band,← Nat.add_assoc,Finset.sum_Ico_consecutive _
    (Nat.le_add_right u n) (Nat.le_add_right (u+n) m)]

theorem band_mono (hn : n ≤ m) : band ρ J δ u n ≤ band ρ J δ u m := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => le_max_left _ _)
  exact Finset.Ico_subset_Ico le_rfl (Nat.add_le_add_left hn _)


variable (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℂ)

theorem band_bound (pos : 0 ≤ δ) (J u n : ℕ) : band (level μ f) J δ u n ≤ n*(δ*J) := by
  refine (Finset.sum_le_sum (s := Finset.Ico u (u+n)) (fun v _ => gap_le (μ := μ) f pos J v)).trans_eq ?_
  simp

theorem band_shift (pos : 0 ≤ δ) (start : u ≤ t) (finish : t ≤ u+c) :
    band (level μ f) J δ u n ≤ c*(δ*J) + band (level μ f) J δ t n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le start
  refine (band_mono _ (Nat.le_add_left n d)).trans ?_
  rw [band_add]
  have h : d ≤ c := by omega
  exact add_le_add ((band_bound μ f pos _ _ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))) le_rfl


theorem cost_shift (d : Disks.Ground F K D I V i r) (P U : List A)
    (low : (n:ℝ) ≤ Split.loss φ I U) (high : Split.fee d U ≤ n+c) :
    ⌈Split.loss φ I P⌉₊ + n ≤ ⌈Split.loss φ I (P ++ U)⌉₊ ∧
    ⌈Split.loss φ I (P ++ U)⌉₊ ≤ ⌈Split.loss φ I P⌉₊ + n + c := by
  constructor
  · rw [← Nat.ceil_add_natCast (Split.loss_nn d P)]
    exact Nat.ceil_mono ((add_le_add le_rfl low).trans (Split.cost_lower d P U))
  apply Nat.ceil_le.mpr
  simp only [Nat.cast_add]
  unfold Split.fee Split.tax at high
  linarith only [Nat.le_ceil (Split.loss φ I P),Split.cost_upper d P U,high,Split.toll_nn d]

end CutOverlaps.History.Oriented
