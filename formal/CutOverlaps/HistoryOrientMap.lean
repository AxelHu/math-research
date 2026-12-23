import CutOverlaps.HistoryOrientMixture

/-! Changing coordinates of the record, adjoining two fixed words,
and relaxing the cost of the profile. -/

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

namespace Good

theorem reindex (h : Good d J δ n c j ν U') (f : X ≃ Y)
    (weight : ∀ x, μ.real {x} = ν.real {f x}) (agree : ∀ x, U x = U' (f x)) :
    Good d J δ n c j μ U where
  low x := by rw [agree]; exact h.low _
  high x := by rw [agree]; exact h.high _
  bound := by
    intro Z _ _ _ τ _ z hz P
    have mp := (CutOverlaps.History.Profile.preserved f weight).prod (MeasurePreserving.id τ)
    have eq : watch φ P U z = watch φ P U' z ∘ Prod.map f id := by
      funext x
      simp only [watch,Function.comp_apply,run,Prod.map,agree,id]
    rw [eq,level_map mp]
    exact h.bound _ _ hz _

theorem weaken (h : Good d J δ n c j μ U) (pos : 0 ≤ δ)
    (width : c ≤ e) (bill : j ≤ k) : Good d J δ n e k μ U where
  low := h.low
  high x := (h.high x).trans (add_le_add le_rfl (Nat.cast_le.mpr width))
  bound τ _ z hz P := (h.bound τ z hz P).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr bill) (by positivity))

theorem aux (ok : ∀ x, Split.fee d (U x) ≤ c) : Good d J δ 0 c 0 μ U where
  low x := by simpa using Split.loss_nn d (U x)
  high x := by simpa using ok x
  bound := by intros; simp [band]

theorem surround (h : Good d J δ n c j μ U) (pos : 0 ≤ δ)
    (P Q : List A) (left : Split.fee d P ≤ m) (right : Split.fee d Q ≤ l) :
    Good d J δ n (m+c+l) (m+j) μ (fun x => P ++ (U x ++ Q)) where
  low x := by
    linarith only [h.low x,Split.loss_nn d P,Split.loss_nn d Q,
      Split.cost_lower d P (U x ++ Q),Split.cost_lower d (U x) Q]
  high x := by
    simp only [Nat.cast_add]
    linarith only [left,right,h.high x,Split.fee_join d P (U x ++ Q),Split.fee_join d (U x) Q]
  bound := by
    intro Z _ _ _ τ _ z hz S
    have lo : ((0:ℕ):ℝ) ≤ Split.loss φ I P := by simpa using Split.loss_nn d P
    have hi : Split.fee d P ≤ ((0:ℕ):ℝ) + m := by simpa using left
    obtain ⟨start,finish⟩ := cost_shift d S P lo hi
    simp only [Nat.add_zero] at start finish
    rw [Nat.cast_add,add_mul]
    refine (band_shift _ _ pos start finish).trans (add_le_add le_rfl ?_)
    have hq := h.bound τ (W Q ∘ z) (fun y => maps d Q (hz y)) (S ++ P)
    have eq : watch φ S (fun x => P ++ (U x ++ Q)) z =
        watch φ (S ++ P) U (W Q ∘ z) := by
      funext x
      simp only [watch,run,Function.comp_apply,word_append]
    rw [eq]
    exact hq

end Good

end CutOverlaps.History.Oriented
