import CutOverlaps.PlaceSelectSplitBounds

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

namespace Sep
variable (p : Sep d a)

theorem extra_nn : 0 ≤ p.extra :=
  let i := Classical.arbitrary p.X
  (add_nonneg (loss_nn d (p.word i)) (toll_nn d)).trans (p.paid i)

theorem walk_cost (n k : ℕ) (U : List A) (low : loss φ I U ≤ n+p.extra)
    (enough : n ≤ loss φ I U+k) (i : (p.walk n U k).X) :
    n ≤ loss φ I (U ++ (p.walk n U k).word i) ∧
      loss φ I (U ++ (p.walk n U k).word i) ≤ n+p.extra := by
  induction k generalizing U with
  | zero =>
    simp only [walk,Draw.unit,List.append_nil]
    simp only [Nat.cast_zero,add_zero] at enough
    exact ⟨enough,low⟩
  | succ k ih =>
    revert i
    rw [walk]
    by_cases below : (n:ℝ) ≤ loss φ I U
    · rw [if_pos below]
      intro i
      simp only [Draw.unit,List.append_nil]
      exact ⟨below,low⟩
    rw [if_neg below]
    rintro ⟨i,j⟩
    have h := p.paid i
    unfold charge at h
    have hi := cost_upper d U (p.word i)
    have lo := cost_lower d U (p.word i)
    have step := p.steep i
    rw [Nat.cast_succ] at enough
    have sub := ih (U ++ p.word i) (by linarith only [below,hi,h])
      (by linarith only [lo,step,enough]) j
    rwa [List.append_assoc] at sub

theorem cost (n : ℕ) (i : (p.stop n).X) :
    n ≤ loss φ I ((p.stop n).word i) ∧ loss φ I ((p.stop n).word i) ≤ n + p.extra := by
  have h := p.walk_cost n n []
    (by rw [empty d]; exact add_nonneg (Nat.cast_nonneg _) p.extra_nn)
    (by rw [empty d,zero_add]) i
  rwa [List.nil_append] at h

theorem walk_pay (pos : 0 ≤ a) (n k : ℕ) (U : List A) (i : (p.walk n U k).X) :
    (p.walk n U k).w i ≤ tolerance (a*(loss φ I (U++(p.walk n U k).word i)-loss φ I U)) := by
  induction k generalizing U with
  | zero => simp [walk,Draw.unit,tolerance]
  | succ k ih =>
    revert i
    rw [walk]
    by_cases below : (n:ℝ) ≤ loss φ I U
    · rw [if_pos below]
      simp [Draw.unit,tolerance]
    rw [if_neg below]
    rintro ⟨i,j⟩
    have h := ih (U ++ p.word i) j
    have le := mul_le_mul (p.pay i) h ((p.walk n (U ++ p.word i) k).positive j).le
      (tolerance_pos _).le
    refine le.trans ?_
    rw [← Grid.tolerance_add,←mul_add,List.append_assoc]
    apply tolerance_anti
    apply mul_le_mul_of_nonneg_left _ pos
    simp only [Draw.chain,charge]
    linarith only [cost_upper d U (p.word i)]

theorem light (pos : 0 ≤ a) (n : ℕ) (i : (p.stop n).X) :
    (p.stop n).w i ≤ tolerance (a*n) := by
  have h := p.walk_pay pos n n [] i
  rw [List.nil_append,empty d,sub_zero] at h
  exact h.trans (tolerance_anti (mul_le_mul_of_nonneg_left (p.cost n i).1 pos))

end Sep
end Split

end CutOverlaps.History.Sets
