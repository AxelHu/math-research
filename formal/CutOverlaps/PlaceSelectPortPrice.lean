import CutOverlaps.PlaceSelectPortCount

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Cells Dictionary DistinctPressure.PacketGain
variable {q : Pack A} {s b E H T N : ℕ} {B : Fin s → List A} {a : List A}
    {X Y J Z : Type}
local notation "run" => RealMultipliers.word φ
open Cylinder (count_word count_prod count_positive)
variable {O C U R L : Type}
variable [Fintype X] [Nonempty X] [Fintype C] [Nonempty C] [Fintype U] [Nonempty U]
    [Fintype Z] [Nonempty Z] [Fintype O] [Nonempty O]

def rate (A Y : Type*) [Fintype A] [Fintype Y] (b j : ℕ) :=
  Cylinder.count A + (1 + Cylinder.count (Option A)*b + Cylinder.count Y*j)

theorem rate_bound [Fintype A] {F : RealMultipliers.OpenFamily Ω φ}
    [Nonempty ↥(level F n)] [Fintype Y] [Nonempty Y]
    {M : Z → List A} {idx : Z → U}
    (t : Apart φ I M idx) (nonempty : I.Nonempty) (len : ∀ u, (M u).length ≤ b*n)
    (large : Cylinder.count U ≤ n) (limit : m ≤ k*n) :
    Cylinder.count ↥(level F n) + (Cylinder.count Z + Cylinder.count (Word Y m)) ≤
      rate A Y b k * n := by
  have h₁ : Cylinder.count ↥(level F n) ≤ Cylinder.count A * n := by
    rw [←count_word]
    apply count_le
    simpa [Word] using Shield.level_size F n
  have h₂ := t.count_bound nonempty len
  have h₃ := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ k*n by exact_mod_cast limit)
    (count_positive Y)
  rw [count_word,rate]
  rw [Nat.cast_mul] at h₂
  linarith only [h₁,h₂,h₃,large]

theorem paid {x : q.R → X} {e : q.R → C} {u : q.R → Z} {v : q.R → O} {α c : ℝ}
    (pos : 0 < s) (many : c ≤ α/2*s)
    (low : Cylinder.count C ≤ α/8*n)
    (stamp : Disks.feeStamp n ≤ α/8*n)
    (load : Cylinder.count X + (Cylinder.count Z + Cylinder.count O) ≤ c*n) :
    Dictionary.price q.ν e +
      (Dictionary.price q.ν x / s + Disks.feeStamp n) +
      (Dictionary.price q.ν u / s + Disks.feeStamp n) +
      (Dictionary.price q.ν v / s + Disks.feeStamp n) ≤ α*n := by
  have bill : Dictionary.price q.ν x + Dictionary.price q.ν u + Dictionary.price q.ν v ≤
      c*n := by
    rw [add_assoc]
    exact (add_le_add (Route.choices _ _)
      (add_le_add (Route.choices _ _) (Route.choices _ _))).trans load
  have pieces : (Dictionary.price q.ν x + Dictionary.price q.ν u +
      Dictionary.price q.ν v) / s ≤ α/2*n := by
    apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < s)).mpr
    exact (bill.trans (mul_le_mul_of_nonneg_right many (Nat.cast_nonneg n))).trans_eq (by ring)
  rw [add_div,add_div] at pieces
  linarith only [pieces,(Route.choices q.ν e).trans low,stamp]

end Port

end CutOverlaps.History.Sets
