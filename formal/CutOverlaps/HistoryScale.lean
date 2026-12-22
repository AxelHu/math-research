import CutOverlaps.HistoryCount

/-! Choose a single lower threshold for the size of a target. The
initial precision t = 2^N controls all prefix inverses of length at
most N and the final precision is a fixed multiple of t³. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

open Filter Topology
variable {N K D J m : ℕ} {B T₀ : ℝ}

def budget (K N : ℕ) : ℝ := magnitude N ^ 3 / (2 * K)

theorem square {n : ℕ} (h : 4 ≤ n) : (n:ℝ)^2 ≤ magnitude n := by
  have hn : n^2 ≤ (2:ℕ)^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ (2:ℕ)]
      nlinarith
  unfold magnitude
  exact_mod_cast hn

theorem budget_pos (hK : 0 < K) (N : ℕ) : 0 < budget K N := by
  unfold budget magnitude
  positivity

theorem budget_eq (hK : 0 < K) (N : ℕ) :
    2 * K * budget K N = magnitude N ^ 3 := by
  unfold budget
  rw [mul_div_cancel₀ _ (by positivity)]

theorem budget_growth (hK : 0 < K) (T₀ : ℝ) :
    ∀ᶠ N in atTop, T₀ ≤ budget K N := by
  obtain ⟨b,hb⟩ := exists_nat_gt (T₀ * (2*K:ℝ))
  filter_upwards [eventually_ge_atTop b] with N hN
  rw [budget, le_div_iff₀ (by positivity : (0:ℝ) < 2 * K)]
  have h : (N:ℝ) ≤ magnitude N := by linarith only [twice N, Nat.cast_nonneg (α := ℝ) N]
  have t : 1 ≤ magnitude N := one_le_pow₀ (by norm_num)
  exact hb.le.trans ((Nat.cast_le.mpr hN).trans
    (h.trans (le_self_pow₀ t (show 3 ≠ 0 by decide))))

def Ample (K D J N : ℕ) :=
  (K:ℝ) * (D * (N:ℝ) + J) + N ≤ magnitude N

theorem ample (K D J : ℕ) : ∀ᶠ N in atTop, Ample K D J N := by
  filter_upwards [eventually_ge_atTop (K*(D+J)+1),eventually_ge_atTop 4] with N lo hi
  have h : (K:ℝ) * (D+J) + 1 ≤ N := by exact_mod_cast lo
  have hd : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have e : (J:ℝ) ≤ J * (N:ℝ) := le_mul_of_one_le_right (by positivity) hd
  refine le_trans ?_ (square hi)
  calc
    _ ≤ (K:ℝ) * (D * (N:ℝ) + J*N) + N :=
      add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right e _) (by positivity)) _
    _ = ((K:ℝ) * (D+J) + 1)*N := by ring
    _ ≤ (N:ℝ)^2 := by rw [sq]; gcongr

theorem ample_early (a : Ample K D J N) {M : ℕ} (hm : M ≤ N) (hd : m ≤ N) :
    (M:ℝ) * tolerance (magnitude N) ≤ tolerance (K * (D*m+J) : ℕ)
    := by
  have h : (M:ℝ) ≤ (2:ℝ)^N :=
    (Nat.cast_le.mpr hm).trans (by exact_mod_cast N.lt_two_pow_self.le)
  refine (mul_le_mul_of_nonneg_right h (tolerance_pos _).le).trans ?_
  rw [tolerance_cost]
  apply tolerance_anti
  simp only [Nat.cast_mul,Nat.cast_add]
  unfold Ample at a
  exact le_sub_iff_add_le.mpr (le_trans (by gcongr) a)

theorem Ample.upper (a : Ample K D J N) (hJ : 0 < J) (hm : m ≤ N) :
    (K:ℝ)*(D*(m:ℝ)+1) ≤ magnitude N^3 := by
  have hi : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have ht : 1 ≤ magnitude N := one_le_pow₀ (by norm_num)
  have ho : (K:ℝ)*(D*(m:ℝ)+1) ≤ K*(D*(N:ℝ)+J) := by gcongr
  refine ho.trans ((le_add_of_nonneg_right (Nat.cast_nonneg N)).trans ?_)
  exact a.trans (le_self_pow₀ ht (show 3 ≠ 0 by decide))

theorem Ample.prefix_cost (a : Ample K D J N) (hJ : 0 < J) (hK : 0 < K)
    (hB : 1 ≤ B) (hm : m ≤ N) : (D:ℝ)*m ≤ B^m * magnitude N^3 := by
  have lo : (1:ℝ) ≤ K := by exact_mod_cast hK
  calc
    _ ≤ (D:ℝ)*m+1 := le_add_of_nonneg_right zero_le_one
    _ ≤ K*((D:ℝ)*m+1) := le_mul_of_one_le_left (by positivity) lo
    _ ≤ magnitude N^3 := a.upper hJ hm
    _ ≤ _ := le_mul_of_one_le_left (by unfold magnitude; positivity) (one_le_pow₀ hB)

def need (B : ℝ) (m N K : ℕ) := ⌈2*(B^m * budget K N)⌉₊

theorem need_pos (hB : 1 ≤ B) (hK : 0 < K) (m N : ℕ) : 0 < need B m N K := by
  have hb := zero_lt_one.trans_le hB
  have ht := budget_pos hK N
  unfold need
  positivity

theorem Ample.last (a : Ample K D J N) (hJ : 0 < J) (hK : 0 < K)
    (hB : 1 ≤ B) (hm : m ≤ N) :
    (K * (D*m + need B m N K) : ℕ) ≤ 2 * B^m * magnitude N^3 := by
  have hb := zero_lt_one.trans_le hB
  have ht := budget_pos hK N
  have hn : (need B m N K : ℝ) ≤ 2*(B^m * budget K N)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hc := a.upper hJ hm
  simp only [Nat.cast_mul,Nat.cast_add]
  calc
    _ ≤ (K:ℝ)*(D*(m:ℝ)+(2*(B^m*budget K N)+1)) := by gcongr
    _ = (K:ℝ)*(D*(m:ℝ)+1) + B^m * (2 * K * budget K N) := by ring
    _ ≤ magnitude N^3 + B^m * magnitude N^3 := by rw [budget_eq hK]; gcongr
    _ ≤ _ := by
      have h := le_mul_of_one_le_left (show 0 ≤ magnitude N^3 by unfold magnitude; positivity)
        (one_le_pow₀ hB (n := m))
      linarith

end CutOverlaps.History
