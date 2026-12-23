import CutOverlaps.PacketGainBaseCells
import CutOverlaps.PacketGainBaseSelection
import CutOverlaps.ShortLists

/-! Marginal scores before choosing the markers. The law of a
coarse old-word label may have atoms of mass zero. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open Filter
open scoped Classical

variable (o : Source K) {m n : ℕ} {V X : Type*} {w : α → ℝ}

def oldPrice (v : Word o.A m → V) :=
  entropyOf (bernoulli o.ν) ((Dictionary.label v).read (measurable_block 0 m))

def logLetters (o : Source K) := bits (1/(Fintype.card o.A:ℝ))

theorem logLetters_nonneg : 0 ≤ logLetters o := by
  have h : (1:ℝ) ≤ Fintype.card o.A := by exact_mod_cast Fintype.card_pos
  exact bits_nonneg (by positivity) ((div_le_iff₀ (by positivity)).mpr (by simpa using h))

theorem old_bounds (v : Word o.A m → V) :
    0 ≤ oldPrice o v ∧ oldPrice o v ≤ logLetters o * m := by
  let U := (Dictionary.label v).read (measurable_block 0 m)
  have h : Lists U (blank _) (Fintype.card (Word o.A m)) := by
    intro z
    let f (x : Word o.A m) := {w : Path o.A | v (block 0 m w) = v x}
    refine ⟨Finset.univ.image f,Finset.card_image_le.trans (by simp),?_⟩
    exact fun w _ => Finset.mem_image.mpr ⟨block 0 m w,Finset.mem_univ _,rfl⟩
  have e : trivialCells o.A = blank _ := Cells.ext (fun z => (blank_at z).symm)
  rw [oldPrice,entropyOf,e]
  refine ⟨entropy_nonneg _ MeasurableSet.univ _ _,?_⟩
  have bound := h.price o.paths Fintype.card_pos MeasurableSet.univ
  rw [probReal_univ,one_mul] at bound
  refine bound.trans_eq ?_
  have card : Fintype.card (Word o.A m) = (Fintype.card o.A)^m := by
    simp [Word]
  rw [card,Nat.cast_pow,logLetters,bits,bits,one_div,one_div,Real.log_inv,
    Real.log_inv,Real.log_pow]
  ring

private theorem zero_entropy {Y : Type*} [Fintype Y] (p : Y → ℝ) (total : ∑ x, p x = 1) :
    CollisionSum.entropy p (fun _ => ()) = 0 := by
  simp [CollisionSum.entropy,CollisionSum.mass,total]

theorem target_bounds (target : S.Target n w) (v : Scale.Support S n → X) :
    0 ≤ CollisionSum.entropy (Scale.law S n w) v ∧
      CollisionSum.entropy (Scale.law S n w) v ≤ Pressure.bits S.letters.card * n := by
  have hp := Scale.law_positive target
  have hzero : CollisionSum.entropy (Scale.law S n w) (fun _ => ()) = 0 := by
    exact zero_entropy _ (Scale.law_total target)
  constructor
  · rw [← hzero]
    exact CollisionSum.entropy_mono hp (fun _ _ _ => rfl)
  refine (CollisionSum.entropy_mono hp (v := id) (fun _ _ h => congrArg v h)).trans ?_
  rw [Scale.law_entropy]
  exact target.entropy_upper

def combined (S : Pressure.System α) (w : α → ℝ)
    (r : Scale.Support S n → X) (v : Word o.A m → V) :=
  CollisionSum.entropy (Scale.law S n w) r + oldPrice o v

theorem combined_bound {b : ℝ} (hb : 0 < b) (large : o.data.slots ≤ n)
    (target : S.Target n w) (r : Scale.Support S n → X)
    (v : Word o.A (o.data.copies b n) → V) :
    0 ≤ combined o S w r v ∧ combined o S w r v ≤
      (Pressure.bits S.letters.card + (b+1) * logLetters o) * n := by
  obtain ⟨lo,hi⟩ := target_bounds target r
  obtain ⟨zero,cap⟩ := old_bounds o v
  have m := o.data.slots_upper hb.le large
  have one : (1:ℝ) ≤ o.data.slots := by exact_mod_cast o.data.slots_pos
  rw [Nat.cast_mul] at m
  have size := (le_mul_of_one_le_right (Nat.cast_nonneg (o.data.copies b n)) one).trans m
  refine ⟨add_nonneg lo zero,?_⟩
  unfold combined
  linarith only [hi,cap,mul_le_mul_of_nonneg_left size (logLetters_nonneg o)]

end DistinctPressure.PacketGain
