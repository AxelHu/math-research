import CutOverlaps.PacketBlock

/-! All conditional blocks can be sampled independently given their
fine labels, with the exact total reference variance. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)

def tiles (x : Samples p) (i : Fin m) := row (p i) (f i) (x i)

def cells (x : Samples p) := box p (tiles p f x)

def blocks (u : ℕ) (x : Samples p) (i : Fin m) :=
  block (p i) (f i) (x i) (Y i) u

def positions (u : ℕ) (x : Samples p) (y : Samples (blocks p f Y u x)) : Samples p :=
  fun i => (rowLaw (p i) (f i) (x i)).value (y i)

def drift (u : ℕ) (x : Samples p) := ∑ i, shift (p i) (f i) (x i) (Y i) u

def old (z : Samples p) := ∑ i, Y i ((p i).value (z i))

def totalVariance (n : ℕ) (x : Samples p) :=
  ∑ i, variance (p i) (f i) (x i) (Y i) n

theorem blocks_live (u : ℕ) (x : Samples p) :
    localLaw (Narrow.copies p) (cells p f x)
      (Narrow.copies (blocks p f Y u x)) (positions p f Y u x) :=
  local_pi p (blocks p f Y u x) (tiles p f x)
    (fun i => (rowLaw (p i) (f i) (x i)).value)
    (fun i => block_live (p i) (f i) (x i) (Y i) u)

theorem blocks_zero (u : ℕ) (x : Samples p) : zeroMean (blocks p f Y u x) :=
  fun i => block_zero (p i) (f i) (x i) (Y i) u

theorem blocks_value (u : ℕ) (x : Samples p) (y : Samples (blocks p f Y u x)) :
    (2:ℝ)^u • old p Y (positions p f Y u x y) =
      drift p f Y u x + aggregate (blocks p f Y u x) y := by
  rw [old,smul_sum,drift,aggregate,←sum_add_distrib]
  exact sum_congr rfl fun i _ => block_value (p i) (f i) (x i) (Y i) u (y i)

theorem blocks_trace (u b : ℕ) (x : Samples p) :
    (4:ℝ)^b * energy (blocks p f Y u x) = totalVariance p f Y (u+b) x := by
  rw [energy,mul_sum,totalVariance]
  exact sum_congr rfl fun i _ => block_trace (p i) (f i) (x i) (Y i) u b

def diameter (n : ℕ) :=
  ∀ i a b, f i ((p i).value a) = f i ((p i).value b) →
    (2:ℝ)^n * dist (Y i ((p i).value a)) (Y i ((p i).value b)) ≤ extent K

theorem blocks_short {u b k : ℕ} (h : diameter p f Y (u+b))
    (hb : 2 * Fintype.card K * 2^k ≤ 2^b) (x : Samples p) :
    short (blocks p f Y u x) (2^k) := by
  intro i a
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^b by positivity)
  have d : extent K ^ 2 = Fintype.card K := Real.sq_sqrt (Nat.cast_nonneg _)
  have r := refined_of_diameter (p i) (f i) (x i) (Y i) (u+b) (h i)
  have s := mul_le_mul_of_nonneg_left (block_width _ _ _ _ (b := b) r a)
    (show 0 ≤ 2*(extent K*(2:ℝ)^k) by unfold extent; positivity)
  have e : 2*(Fintype.card K:ℝ)*2^k ≤ (2:ℝ)^b := by exact_mod_cast hb
  rw [←d] at e
  unfold blocks
  linarith only [e,s]

end CutOverlaps.Dictionary.Packet
