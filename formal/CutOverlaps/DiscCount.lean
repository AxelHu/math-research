import CutOverlaps.ClusterScale
import MobiusOverlaps.Blocks

/-! Simultaneous targets are indexed by two spellings and a disk
number. The exponential base depends on the height cutoff and
the number of disks per unit height, before any choice of radius. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Avoid

abbrev Discs (A : Type*) (b q B N : ℕ) :=
  Word A b × Word A b × Fin (q*2^(B*N))

def countBase (A : Type*) [Fintype A] (q B : ℕ) : ℝ :=
  (Fintype.card A:ℝ) * Fintype.card A * (q * (2:ℝ)^B)

variable {b q N : ℕ}

theorem count_nonneg (A : Type*) [Fintype A] (q B : ℕ) : 0 ≤ countBase A q B := by
  unfold countBase
  positivity

theorem count_discs (A : Type*) [Fintype A] [Nonempty A] (n : 0 < N)
    (size : b ≤ N) (hq : 0 < q) (B : ℕ) :
    (Fintype.card (Discs A b q B N) : ℝ) ≤ countBase A q B ^ N := by
  have pos : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have step := pow_le_pow_right₀ pos size
  have qpos : (1:ℝ) ≤ q := by exact_mod_cast hq
  simp only [Discs,Fintype.card_prod,Word,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,countBase,mul_pow,pow_mul]
  rw [mul_assoc ((Fintype.card A:ℝ)^N)]
  exact mul_le_mul step (mul_le_mul step
    (mul_le_mul_of_nonneg_right (le_self_pow₀ qpos n.ne') (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)

end CutOverlaps.Avoid
