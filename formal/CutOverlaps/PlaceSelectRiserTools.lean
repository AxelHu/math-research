import CutOverlaps.PlaceSelectRiserFirst

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Riser
open Shield Cells Dictionary DistinctPressure DistinctPressure.PacketGain Port

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {B₀ V₀ C L G H R P T c : ℕ} {ε ζ θ β δ a : ℝ}
local notation "run" => RealMultipliers.word φ

variable (p : Normal F K D I V i r) (W : Plan φ I M) (Q : Slotted W.S)

theorem reserve (n : ℕ) : W.b*n ≤ repeats p W Q n*Q.slots := by
  exact_mod_cast (Q.stats p).enough_slots W.b n

omit [Fintype A] in
theorem old_limit (W : Plan φ I M) (Q : Slotted W.S) :
    ∃ R : ℕ, ∀ {n m : ℕ}, m ≤ (W.b+1)*n →
      ∀ w : Word Q.q.R m, (Q.q.row w).length ≤ R*n := by
  let L := Finset.univ.sup (fun z => (Q.q.word z).length)
  have high (z) : (Q.q.word z).length ≤ L := Finset.le_sup (f := fun z => (Q.q.word z).length)
    (Finset.mem_univ z)
  refine ⟨L*(W.b+1),?_⟩
  intro n m small w
  rw [Nat.mul_assoc]
  exact (Q.q.length high w).trans (Nat.mul_le_mul_left L small)

def clock (ε : ℝ) (n : ℕ) := ⌊ε*n⌋₊

theorem times (pos : 0 < ε) (small : ε < 1/2) :
    Tendsto (clock ε) atTop atTop ∧ (∀ n, clock ε n ≤ n) ∧
    ∃ v : ℕ, ∀ᶠ n in atTop, n ≤ v*clock ε n := by
  have top := tendsto_natCast_atTop_atTop (R := ℝ)
  have grow : Tendsto (clock ε) atTop atTop :=
    tendsto_nat_floor_atTop.comp (top.const_mul_atTop pos)
  obtain ⟨v,big⟩ := exists_nat_gt (2/ε)
  refine ⟨grow,fun n => Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)),v,?_⟩
  filter_upwards [top.eventually (eventually_ge_atTop (2/ε))] with n large
  have a := (div_le_iff₀' pos).mp large
  have b := (div_lt_iff₀' pos).mp big
  have c : ε*n < (clock ε n:ℝ)+1 := Nat.lt_floor_add_one _
  have e : (n:ℝ) ≤ v*clock ε n := by
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [a,c] : ε*n ≤ 2*clock ε n)
      (Nat.cast_nonneg (α := ℝ) v),mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg n)]
  exact_mod_cast e

theorem half_gate {v : ℕ} (large : v ≤ n) : v*n ≤ depth (Layout.first n / 2) := by
  apply (large_first large).trans
  apply depth_mono
  have h : 0 ≤ Layout.first n := by unfold Layout.first Defect.resolution; positivity
  linarith only [h]

end Riser

end CutOverlaps.History.Sets
