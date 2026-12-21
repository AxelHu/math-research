import TerminalDensity.LocalAdd.Track

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

/-- Finite samples at a sequence of horizons. The spatial entry is
normalised to a fraction of the ambient angular rank. -/
structure Samples where
  p : ℕ
  N : ℕ → ℕ
  α : ℕ → ℕ → ℝ
  R : ℕ → ℕ → ℕ
  E : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → ℝ
  grow : Tendsto N atTop atTop
  angle : ∀ n j, α n j ≤ p
  scale : ∀ n j, Y n j ∈ Icc (0 : ℝ) 1
  angle_cap : ∀ n j, (p : ℝ) * Y n j ≤ α n j
  rank_cap : ∀ n j, (p : ℝ) * Y n j ≤ R n j
  activity : ∀ n j, E n j ∈ Icc (0 : ℝ) 1
  stop : ∀ n j, N n ≤ j → E n j = 0
  deleted : ∀ n j, 0 < E n j → R n j = 0
  error : Tendsto (fun n => arrayError (N n) p (α n) (R n) (E n) / (N n : ℝ)^2)
    atTop (𝓝 0)
  smooth : Tendsto (fun n => arrayTV (N n) (α n) / (N n : ℝ)) atTop (𝓝 0)

def cut (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)

theorem cut_pos (k : ℕ) : 0 < cut k := by unfold cut; positivity

theorem cut_lower {i j : ℕ} (h : i ≤ j) : cut j ≤ cut i := by
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl)

theorem cut_limit : Tendsto cut atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem in_count (p : ℕ) (v e : ℝ) :
    min (p : ℝ) (v-e) ≤ ∑ i ∈ Finset.range p, (if (i : ℝ)+e < v then (1 : ℝ) else 0) := by
  induction p with
  | zero => simpa only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty] using
      min_le_left (0 : ℝ) (v-e)
  | succ p ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    split
    · rename_i h
      rw [min_eq_left (show (p : ℝ) ≤ v-e by linarith)] at ih
      exact (min_le_left _ _).trans (add_le_add ih le_rfl)
    · rename_i h
      rw [min_eq_right (show v-e ≤ (p : ℝ) by linarith)] at ih
      rw [add_zero]
      exact (min_le_right _ _).trans ih

theorem out_count (p r : ℕ) :
    (∑ i ∈ Finset.range p, (if i+r < p then (1 : ℝ) else 0)) = (↑(p-r) : ℝ) := by
  rw [← Finset.sum_filter]
  have he : (Finset.range p).filter (fun i => i+r < p) = Finset.range (p-r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

namespace Samples
variable (s : Samples)

def pre (i k n : ℕ) := arrayIn (s.N n) i (cut k) (s.α n)
def post (i n : ℕ) := arrayOut (s.N n) s.p i (s.R n)
def active (n : ℕ) := arrayActive (s.N n) (s.E n)
def space (n : ℕ) := arrayActive (s.N n) (s.Y n)
def value (n : ℕ) := arrayActive (s.N n) (s.α n)

theorem pre_order {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) (n : ℕ) (x : ℝ) :
    s.pre j k n x ≤ s.pre i l n x := by
  unfold pre arrayIn
  split
  · rename_i h
    rw [if_pos (lt_of_le_of_lt (add_le_add (Nat.cast_le.mpr hij) (cut_lower hkl)) h)]
  split <;> norm_num

theorem credit {i : ℕ} (hi : i < s.p) (n : ℕ) (x : ℝ) :
    s.active n x ≤ s.post i n x := by
  unfold active post arrayActive arrayOut
  split
  · exact (s.activity n _).2
  rename_i h
  exact le_of_not_gt fun he => h (by rw [s.deleted _ _ he,add_zero]; exact hi)

theorem pre_sum (n k : ℕ) (x : ℝ) :
    s.value n x ≤ rate s.p (fun i => s.pre i k n) x + cut k := by
  let u := ⌊(s.N n : ℝ)*x⌋₊
  have ha := in_count s.p (s.α n u) (cut k)
  rw [min_eq_right (by linarith only [s.angle n u,cut_pos k] :
    s.α n u-cut k ≤ (s.p : ℝ))] at ha
  exact (sub_le_iff_le_add.mp ha)

theorem rank_sum (n : ℕ) (x : ℝ) :
    s.p * s.space n x + rate s.p (fun i => s.post i n) x ≤ (s.p : ℝ) := by
  let u := ⌊(s.N n : ℝ)*x⌋₊
  change s.p * s.Y n u +
    (∑ i ∈ Finset.range s.p, (if i+s.R n u < s.p then (1 : ℝ) else 0)) ≤ (s.p : ℝ)
  rw [out_count]
  rcases le_total (s.R n u) s.p with h | h
  · rw [Nat.cast_sub h]
    linarith only [s.rank_cap n u]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (s.scale n u).2

end Samples

end TerminalDensity.LocalAdd
