import PeakCoeff.Escape.Potential

/-! Close a word containing a single changed gap among k equal gaps.
The gain telescopes for every finite k. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Filter Topology

def pin (s r n k : ℕ) :=
  fixed s r + (weight s r)^k*(gapMap s n (fixed s r)-fixed s r) /
    (1-(weight s r)^k*weight s n)

def insertion (s r n : ℕ) (δ x : ℝ) :=
  potential s r δ (gapMap s n x) - potential s r δ (gapMap s r x)
    - ((n:ℝ)-r)*pure s δ r

variable {s r n : ℕ} (hs : 3≤s) (hr : Odd r) (hn : Odd n)
include hs hr hn

theorem pin_closes (k : ℕ) :
    train s r (gapMap s n (pin s r n k)) k = pin s r n k := by
  have hp := pow_le_one₀ (weight_pos hs r).le (weight_lt hs hr.pos).le (n:=k)
  have hq := (mul_le_of_le_one_left (weight_pos hs n).le hp).trans_lt (weight_lt hs hn.pos)
  have hd := sub_pos.mpr hq
  rw [train,pin,gap_formula,gap_formula]
  field_simp
  ring

theorem changed_path (δ x : ℝ) (k : ℕ) :
    Walk s δ (n+k*r) x (train s r (gapMap s n x) k)
      (((k:ℝ)+1)*reward s δ (fixed s r) + potential s r δ (gapMap s n x) -
       potential s r δ (gapMap s r (train s r (gapMap s n x) k))) := by
  induction k with
  | zero =>
    rw [train_zero,Nat.zero_mul,add_zero,Nat.cast_zero,zero_add,one_mul]
    convert Walk.one hs δ x hn using 1
    linarith only [potential_step hs hr.pos δ (gapMap s n x)]
  | succ k ih =>
    rw [Nat.succ_mul,←add_assoc,←train_last hs hr.pos]
    have h := ih.append (Walk.one hs δ _ hr)
    convert h using 1
    rw [Nat.cast_succ]
    linarith only [potential_step hs hr.pos δ (gapMap s r (train s r (gapMap s n x) k))]

theorem changed_cycle (δ : ℝ) (k : ℕ) :
    2*mean s δ+2*(pure s δ r + insertion s r n δ (pin s r n k)/(↑(n+k*r:ℕ):ℝ))
      ≤ average s (-angle s+δ) := by
  have h := changed_path hs hr hn δ (pin s r n k) k
  rw [pin_closes hs hr hn] at h
  have hrp := hr.pos
  have hnp := hn.pos
  have ht : 0<n+k*r := by omega
  refine le_trans (le_of_eq ?_) (h.closed hs ht)
  unfold insertion pure
  have hd : (0:ℝ)< (↑(n+k*r:ℕ):ℝ) := by positivity
  have hp : (0:ℝ)<r := by positivity
  congr 1
  field_simp
  push_cast
  ring

end PeakEscape
