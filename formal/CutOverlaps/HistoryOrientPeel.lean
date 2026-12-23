import CutOverlaps.HistoryGateBlock
import CutOverlaps.HistoryOrientDisjoint
import CutOverlaps.HistoryOrientRestart

/-! Peel a single independently sampled triple from the front. -/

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

namespace ShortGate

variable (s : Split.Draw A) {β α : ℝ}

variable (bridge : Bool × Fin J × Bool → List A)

def rotate : (s.X × s.X) × s.X ≃ s.X × s.X × s.X where
  toFun z := (z.1.1,z.2,z.1.2)
  invFun z := ((z.1,z.2.2),z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def peel (M : ℕ) : (Ends s (M+1) × Middle s (M+1)) ≃
    ((s.X × s.X) × s.X) × (Ends s M × Middle s M) where
  toFun t := ((t.1 0,t.2 0),Fin.tail t.1,Fin.tail t.2)
  invFun u := (Fin.cons u.1.1 u.2.1,Fin.cons u.1.2 u.2.2)
  left_inv t := by simp only [Fin.cons_self_tail]
  right_inv u := by simp only [Fin.cons_zero,Fin.tail_cons]

omit [Fintype A] in
theorem peel_weight (M : ℕ) (x : Ends s (M+1) × Middle s (M+1)) :
    ((endsLaw s (M+1)).prod (middleLaw s (M+1))).real {x} =
      (((s.ν.prod s.ν).prod s.ν).prod
        ((endsLaw s M).prod (middleLaw s M))).real {peel s M x} := by
  obtain ⟨u,v⟩ := x
  simp only [peel,Equiv.coe_fn_mk,endsLaw,middleLaw,Split.prod_weight,Gate.copies_step]
  ring

omit [Fintype A] in
theorem rotate_weight (x : (s.X × s.X) × s.X) :
    ((s.ν.prod s.ν).prod s.ν).real {x} =
      (s.ν.prod (s.ν.prod s.ν)).real {rotate s x} := by
  obtain ⟨⟨i,j⟩,u⟩ := x
  simp only [rotate,Equiv.coe_fn_mk,Split.prod_weight]
  ring

theorem empty : Split.fee d [] = Split.tax d := by
  rw [Split.fee,Split.empty d,zero_add]

theorem triple_batch (h : Split.Batch d n k a C s.ν s.word)
    (size : ∀ x, Split.fee d (bridge x) ≤ B) (x : Bool × Fin J × Bool) :
    Split.Batch d n (3*k) a (3*C+B+Split.tax d) ((s.ν.prod s.ν).prod s.ν)
      (fun z => triple s bridge x z.1 z.2) := by
  have p := (h.concat h).surround (bridge x) [] (size x) (empty (d := d)).le
  have base := h.concat p
  rw [show k+(k+k) = 3*k by omega,
    show C+(B+(C+C)+Split.tax d) = 3*C+B+Split.tax d by ring] at base
  refine base.reindex (rotate s) (rotate_weight s) ?_
  rintro ⟨⟨i,j⟩,u⟩
  simp only [rotate,Equiv.coe_fn_mk,triple,List.append_nil]

end ShortGate

end CutOverlaps.History.Oriented
