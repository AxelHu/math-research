import CutOverlaps.ClockMesh

noncomputable section

/-! Uniform time bounds from a finite contracting
alphabet. The required number of superblocks can be
arbitrarily large compared to the mesh of one word. -/

open MobiusOverlaps.Cuts Filter
namespace CutOverlaps.Dictionary
open Transfer

structure ClockRange {A K : Type*} [Fintype K] (s : A → RatioMark K) where
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  ordered : lo ≤ hi
  lower : ∀ b, lo ≤ RatioMark.timeOf s b
  upper : ∀ b, RatioMark.timeOf s b ≤ hi

namespace ClockRange

variable {A K : Type*} [Fintype K] {s : A → RatioMark K}

def make [Fintype A] [Nonempty A] (s : A → RatioMark K)
    (contract : ∀ a, (s a).ratio < 1) : ClockRange s :=
  let f := RatioMark.timeOf s
  let small := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let big := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  ⟨f small.choose, f big.choose, RatioMark.positive s contract _,
    big.choose_spec.2 _ (Finset.mem_univ _),
    fun a => small.choose_spec.2 a (Finset.mem_univ a),
    fun a => big.choose_spec.2 a (Finset.mem_univ a)⟩

variable (r : ClockRange s)

def horizon (N : ℕ) := ⌈r.hi*N⌉₊

def long (N d : ℕ) := 2*((d:ℝ)+1) ≤ r.lo*N

theorem eventually_long {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, r.long (8*n*m) d := by
  have po : 0 < r.lo*(8*n) := mul_pos r.positive (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*((d:ℝ)+1)/(r.lo*(8*n))))] with m hm
  unfold long
  push_cast
  rw [←mul_assoc,mul_comm _ (m:ℝ)]
  exact (div_le_iff₀ po).mp hm

theorem upper_bound (N : ℕ) : (r.horizon N:ℝ) ≤ r.hi*N+1 :=
  (Nat.ceil_lt_add_one (mul_nonneg (r.positive.le.trans r.ordered) (Nat.cast_nonneg N))).le

end ClockRange
end CutOverlaps.Dictionary

/-! The final clock is always covered by the
deterministic horizon. For every test there is enough
time left for the entire relative mesh. -/

open MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {s : A → RatioMark K}
    {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S) (r : ClockRange s)

theorem room (v : Fin m → Path A) :
    (before (a.tags s v) m).level ≤ r.horizon N := by
  have e := (a.interval s v (Nat.zero_le m) le_rfl r.lower r.upper).2
  have z : a.elapsed s v 0 = 0 := by change bits 1 = 0; simp [bits]
  rw [z,a.zero,a.last,Nat.cast_zero,sub_zero,zero_add] at e
  exact Nat.ceil_mono e

theorem enough (v : Fin m → Path A) (i : ℕ) (hi : i ∈ S) {d : ℕ}
    (hd : r.long N d) :
    (before (a.tags s v) (a.pick i).val).level + d ≤ (before (a.tags s v) m).level := by
  have b := (a.interval s v (a.pick i).isLt.le le_rfl r.lower r.upper).1
  rw [a.last,a.atTest i hi] at b
  have bound : 2*(i:ℝ) ≤ N := by exact_mod_cast a.early i hi
  have low := mul_le_mul_of_nonneg_left bound r.positive.le
  have nn : 0 ≤ a.elapsed s v (a.pick i).val :=
    bits_nonneg (before (a.tags s v) (a.pick i).val).pos.le
      (before (a.tags s v) (a.pick i).val).small
  unfold ClockRange.long at hd
  change ⌈a.elapsed s v (a.pick i).val⌉₊ + d ≤ ⌈a.elapsed s v m⌉₊
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add]
  linarith only [b,low,hd,Nat.ceil_lt_add_one nn,Nat.le_ceil (a.elapsed s v m)]

end CutOverlaps.Dictionary.Layout
