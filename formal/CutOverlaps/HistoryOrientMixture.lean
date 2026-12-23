import CutOverlaps.HistoryOrientBand

/-! Revealing the first independent factor can only decrease a
refined entropy increment. The positive deficit is therefore convex. -/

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

theorem mix_gain (f : X × Y → ℂ) (v J : ℕ) :
    (∫ i, (level ν (fun z => f (i,z)) (v+J) -
       level ν (fun z => f (i,z)) v) ∂μ) ≤
    level (μ.prod ν) f (v+J) - level (μ.prod ν) f v := by
  have e := CutOverlaps.History.Profile.reveal (μ.prod ν) (finer f v J) (Dictionary.label Prod.fst)
  rw [GroupGain.conditional_cost,GroupGain.conditional_cost] at e
  rw [integral_sub Integrable.of_finite Integrable.of_finite]
  exact e

theorem mix_gap (f : X × Y → ℂ) (v J : ℕ) (δ : ℝ) :
    gap (level (μ.prod ν) f) J δ v ≤
      ∫ i, gap (level ν (fun z => f (i,z))) J δ v ∂μ := by
  refine max_le (integral_nonneg (fun i => le_max_left _ _)) ?_
  refine (sub_le_sub_left (mix_gain (μ := μ) (ν := ν) f v J) _).trans ?_
  have h := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (fun i => le_max_right 0 (δ*J - (level ν (fun z => f (i,z)) (v+J) -
      level ν (fun z => f (i,z)) v)))
  rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul] at h
  exact h

theorem mix_sum (f : X × Y → ℂ) (S : Finset ℕ)
    (ok : ∀ i, ∑ v ∈ S, gap (level ν (fun z => f (i,z))) J δ v ≤ B) :
    ∑ v ∈ S, gap (level (μ.prod ν) f) J δ v ≤ B := by
  refine (Finset.sum_le_sum (fun v _ => mix_gap (μ := μ) (ν := ν) f v J δ)).trans ?_
  rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simpa using integral_mono (μ := μ) Integrable.of_finite (integrable_const B) ok


namespace Good

theorem mix {U : X × Y → List A}
    (g : ∀ x, Good d J δ n c j ν (fun y => U (x,y))) :
    Good d J δ n c j (μ.prod ν) U where
  low w := (g w.1).low w.2
  high w := (g w.1).high w.2
  bound := by
    intro Z _ _ _ τ _ z hz P
    let f := fun x : X × Y × Z => watch φ P U z ((x.1,x.2.1),x.2.2)
    have eq : level ((μ.prod ν).prod τ) (watch φ P U z) =
        level (μ.prod (ν.prod τ)) f := level_map (measurePreserving_prodAssoc μ ν τ) f
    rw [eq]
    exact mix_sum f _ (fun x => (g x).bound τ z hz P)

end Good

end CutOverlaps.History.Oriented
