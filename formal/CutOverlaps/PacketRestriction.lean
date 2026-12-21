import CutOverlaps.PacketOneCopy

/-! Restricting one row and then taking a finer conditional mean gives
the original finer conditional mean. The normalising factor cancels. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L T : Type*} (p : Law E) (f : E → L) (i : Fin p.size)

def partLaw := Kernel.push (rowLaw p f i) p.value

theorem part_known (a : Fin (partLaw p f i).size) :
    f ((partLaw p f i).value a) = f (p.value i) :=
  row_known p f i a

def related (g : E → T) (f : E → L) :=
  ∀ x y, g x = g y → f x = f y

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

def raw (p : Law E) (g : E → T) (z : E) (Y : E → V) :=
  ∑ a, Cell.part p g z a • Y (p.value a)

theorem restrict_raw {g : E → T} (h : related g f) {z : E} (hz : f z = f (p.value i))
    (Y : E → V) :
    raw (partLaw p f i) g z Y =
      (Cell.size p f (p.value i))⁻¹ • raw p g z Y := by
  let W (x : E) := if g x = g z then Y x else 0
  calc
    _ = ∑ a, (rowLaw p f i).weight a • W (p.value ((rowLaw p f i).value a)) := by
      refine sum_congr rfl fun a _ => ?_
      change (if g (p.value ((rowLaw p f i).value a)) = g z then
        (rowLaw p f i).weight a else 0) • Y (p.value ((rowLaw p f i).value a)) = _
      unfold W
      split <;> simp
    _ = _ := by
      rw [row_mean,raw,smul_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases e : g (p.value a) = g z
      · have d := (h _ _ e).trans hz
        rw [Cell.fraction,Cell.part,Cell.part,if_pos d,if_pos e,div_eq_inv_mul,mul_smul]
        simp [W,e]
      simp [Cell.part,W,e]

theorem row_size {g : E → T} (h : related g f) {z : E} (hz : f z = f (p.value i)) :
    Cell.size (partLaw p f i) g z =
      (Cell.size p f (p.value i))⁻¹ * Cell.size p g z := by
  simpa only [raw,smul_eq_mul,mul_one,Cell.size] using
    restrict_raw p f i h hz (fun _ => (1:ℝ))

theorem scale_raw (p : Law E) (g : E → T) (z : E) (Y : E → V) :
    (Cell.size p g z)⁻¹ • raw p g z Y =
      ∑ a, Cell.fraction p g z a • Y (p.value a) := by
  simp only [raw,smul_sum,Cell.fraction,div_eq_inv_mul,mul_smul]

theorem restrict_mean {g : E → T} (h : related g f) {z : E} (hz : f z = f (p.value i))
    (Y : E → V) :
    (∑ a, Cell.fraction (partLaw p f i) g z a • Y ((partLaw p f i).value a)) =
      ∑ a, Cell.fraction p g z a • Y (p.value a) := by
  rw [←scale_raw,←scale_raw,restrict_raw p f i h hz,row_size p f i h hz,
    ←mul_smul,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ (Cell.positive p f i).ne',mul_one]

end CutOverlaps.Dictionary.Packet
