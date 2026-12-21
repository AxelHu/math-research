import CutOverlaps.ShortLists
import CutOverlaps.StaticTrace

/-! It suffices to bound the two geometric error events at
O(1/N) per letter, together with a uniform finite list length.
There is no requirement of an exponential rate for these errors. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {p : Process A} {g : Scales A} {C : ℝ} {q N i m : ℕ}

structure Recovery (g : Scales A) (p : Process A) (N i q : ℕ) (C : ℝ) where
  input : Set (Path A)
  output : Set (Path A)
  small : p.law.real input + p.law.real output ≤ C/((N:ℝ)+1)
  inputList : Lists (moved (g.atLevel (low N)) i) ((words A i).pair (g.atLevel (mid N))) q
  outputList : Lists (g.atLevel (fine N))
    ((words A i).pair (moved (g.atLevel (highLevel N)) i)) q
  backward : ∀ x ∉ input, ((words A i).pair (g.atLevel (mid N))).atPoint x ⊆
    (moved (g.atLevel (low N)) i).atPoint x
  forward : ∀ x ∉ output, ((words A i).pair (moved (g.atLevel (highLevel N)) i)).atPoint x ⊆
    (g.atLevel (fine N)).atPoint x

theorem list_price_nonneg (hq : 0 < q) : 0 ≤ bits (1/q) := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  exact bits_nonneg (by positivity)
    ((div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr (by rwa [one_mul]))

theorem Recovery.bound (h : Recovery g p N i q C) (hq : 0 < q) :
    g.loss p N i ≤ C/((N:ℝ)+1) * bits (1/q) := by
  have a := h.inputList.rare p.law hq h.backward
  have d := h.outputList.rare p.law hq h.forward
  refine (add_le_add a d).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right h.small (list_price_nonneg hq)

def allowance (C : ℝ) (q : ℕ) := C + (1 + C*C) * bits (1/q)

theorem allowance_length (hq : 0 < q) (C : ℝ) : C ≤ allowance C q :=
  le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one (mul_self_nonneg _))
    (list_price_nonneg hq))

theorem allowance_rough (hC : 0 ≤ C) (hq : 0 < q) : bits (1/q) ≤ allowance C q := by
  unfold allowance
  linarith only [hC,mul_nonneg (mul_self_nonneg C) (list_price_nonneg hq)]

theorem recovery_total (hC : 0 ≤ C) (hq : 0 < q) (size : (m:ℝ) ≤ C*N)
    (r : ∀ i < m, Nonempty (Recovery g p N i q C)) :
    (∑ i ∈ Finset.range m, g.loss p N i) ≤ allowance C q := by
  refine (Finset.sum_le_sum (fun i hi => (r i (Finset.mem_range.mp hi)).some.bound hq)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,←mul_div_assoc]
  have b : (m:ℝ)*C/((N:ℝ)+1) ≤ C*C :=
    (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right size hC,mul_self_nonneg C])
  unfold allowance
  linarith only [hC,list_price_nonneg hq,mul_le_mul_of_nonneg_right b (list_price_nonneg hq)]

end CutOverlaps.Grid
