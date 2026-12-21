import CutOverlaps.LagScore

/-! Replacing the post-cut path by a shifted independent
copy aligns every later block at the origin. As the later
position increases the clock reads the common past in
reverse, one new positive increment at a time. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

variable {A : Type*} {i j n b : ℕ}

def time (τ : A → ℝ) (x : Path A) (i : ℕ) := ∑ k ∈ range i, τ (x k)

def tick (τ : A → ℝ) (x : Path A) (i : ℕ) := ⌈time τ x i⌉

def aligned (b j : ℕ) (z : Path A × Path A) := splice b (z.1,shift (-(j:ℤ)) z.2)

theorem old (z : Path A × Path A) (j : ℕ) (before : i+n ≤ b) :
    block i n (aligned b j z) = block i n z.1 := by
  funext k
  have less : (i:ℤ) + k.val < b := by omega
  simp only [block,aligned,splice,less,if_true]

theorem current (z : Path A × Path A) (n : ℕ) (late : b ≤ j) :
    block j n (aligned b j z) = block 0 n z.2 := by
  funext k
  have high : ¬ (j:ℤ) + k.val < b := by omega
  simp only [block,aligned,splice,high,if_false,shift]
  apply congrArg z.2
  omega

theorem old_time (τ : A → ℝ) (z : Path A × Path A) (j : ℕ) (before : i ≤ b) :
    time τ (aligned b j z) i = time τ z.1 i := by
  refine sum_congr rfl ?_
  intro k hk
  have less : (k:ℤ) < b := by exact_mod_cast (mem_range.mp hk).trans_le before
  simp only [aligned,splice,less,if_true]

theorem reading (τ : A → ℝ) (z : Path A × Path A) (b r : ℕ) :
    time τ (aligned b (b+r) z) (b+r) =
      time τ z.1 b + ∑ k ∈ range r, τ (z.2 ((k:ℤ)-r)) := by
  rw [time,sum_range_add]
  apply congrArg₂ (· + ·)
  · exact old_time τ z _ le_rfl
  refine sum_congr rfl ?_
  intro k _
  have high : ¬ ((b+k:ℕ):ℤ) < b := by omega
  simp only [aligned,splice,high,if_false,shift]
  congr 2
  apply congrArg z.2
  omega

theorem reading_succ (τ : A → ℝ) (z : Path A × Path A) (late : b ≤ j) :
    time τ (aligned b (j+1) z) (j+1) =
      time τ (aligned b j z) j + τ (z.2 ((b:ℤ)-j-1)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le late
  rw [Nat.add_assoc,reading,reading,sum_range_succ',←add_assoc]
  apply congrArg₂ (· + ·)
  · apply congrArg (_ + ·)
    refine sum_congr rfl ?_
    intro k _
    congr 2
    apply congrArg z.2
    omega
  congr 2
  apply congrArg z.2
  omega

end CutOverlaps.Lags
