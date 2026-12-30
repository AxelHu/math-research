module

public import PricePattern.Histogram

/-! A deterministic sublinear address budget. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern




def block (m n : ℕ) := Nat.log m n / 3
def size (m n : ℕ) := m ^ block m n
def tables (m n : ℕ) := (n+1) ^ size m n
def addr (m n : ℕ) := Nat.clog m (3 * (tables m n + 1))
def copies (m n : ℕ) := (n - addr m n) / block m n

theorem block_grows {m : ℕ} (hm : 1 < m) : Tendsto (block m) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (m^(b*3)),eventually_gt_atTop 0] with n hn hn'
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    ((Nat.le_log_iff_pow_le hm hn'.ne').mpr hn)

theorem size_grows {m : ℕ} (hm : 1 < m) : Tendsto (size m) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hm).comp (block_grows hm)

theorem size_cube {m n : ℕ} (hm : 1 < m) (hn : n ≠ 0) : size m n ^ 3 ≤ n := by
  unfold size block
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self _ hn)

theorem address_count {m : ℕ} (hm : 1 < m) (n : ℕ) :
    3 * (tables m n + 1) ≤ m ^ addr m n := Nat.le_pow_clog hm _

theorem addr_bound {m : ℕ} (hm : 1 < m) (n : ℕ) :
    addr m n + block m n ≤ 7 * size m n ^ 2 := by
  have hb : block m n + 1 ≤ size m n := Nat.lt_pow_self hm
  have hd : 1 ≤ size m n := by omega
  have he : Nat.log m n + 1 ≤ 3 * (block m n + 1) := by unfold block; omega
  have hn : n + 1 ≤ m ^ (3 * (block m n + 1)) :=
    le_trans (Nat.lt_pow_succ_log_self hm n)
      (Nat.pow_le_pow_right (by omega) he)
  have hh : 1 ≤ tables m n := Nat.one_le_pow _ _ (by omega)
  have hc : 6 ≤ m^3 := le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left hm _)
  have hr : addr m n ≤ 3 + 3 * (block m n + 1) * size m n := by
    refine (Nat.clog_le_iff_le_pow hm).mpr ?_
    rw [pow_add,pow_mul m (3 * (block m n + 1))]
    exact le_trans (by omega : 3 * (tables m n + 1) ≤ 6 * tables m n)
      (Nat.mul_le_mul hc (Nat.pow_le_pow_left hn _))
  have h1 := Nat.mul_le_mul_right (size m n) hb
  have h2 := Nat.mul_le_mul_right (size m n) hd
  nlinarith

theorem address_embedding {C : Type*} [Fintype C] [DecidableEq C]
    (hm : 1 < Fintype.card C) (n : ℕ) :
    Nonempty (Option (Hist (Fin (block (Fintype.card C) n) → C)
      (copies (Fintype.card C) n)) ↪ (Fin (addr (Fintype.card C) n) → C)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_option,hist_card,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin]
  have hl : copies (Fintype.card C) n ≤ n :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hd := Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) (size (Fintype.card C) n)
  apply le_trans _ (address_count hm n)
  unfold tables size at *
  omega

end Pattern
end PhasePrices
