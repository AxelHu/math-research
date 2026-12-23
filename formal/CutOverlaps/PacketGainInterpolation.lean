import DistinctPressure.PacketRate

/-! A fractional translation of the limiting entropy curve is the
mixture of its two adjacent integral translations. At every integer
observation level both the mean and the difference are exact. -/

noncomputable section
open Filter Topology
namespace DistinctPressure.PacketGain

def translate (k : ℕ) (w : ℝ) (lo : 0 ≤ w) (hi : w ≤ 1) : Profile.Loss where
  support := {k,k+1}
  p i := if i = k then 1-w else w
  nonneg _ _ := by split <;> [exact sub_nonneg.mpr hi; exact lo]
  total := by simp

def delay {x : ℝ} (hx : 0 ≤ x) : Profile.Loss :=
  translate ⌊x⌋₊ (x-⌊x⌋₊) (sub_nonneg.mpr (Nat.floor_le hx))
    (by linarith only [Nat.lt_floor_add_one x])

theorem delay_mean {x : ℝ} (hx : 0 ≤ x) : (delay hx).mean = x := by
  simp [Profile.Loss.mean,delay,translate]
  ring

theorem delay_gain {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (v : ℕ) :
    (delay hx).gain (fun k => k*s) v = min (x*s) (v*s) := by
  simp only [Profile.Loss.gain,delay,translate,Finset.sum_insert
    (show ⌊x⌋₊ ∉ ({⌊x⌋₊ + 1} : Finset ℕ) by simp), Finset.sum_singleton,
    if_true, if_neg (Nat.succ_ne_self _)]
  rcases le_or_gt v ⌊x⌋₊ with h|h
  · have vx := (Nat.cast_le.mpr h).trans (Nat.floor_le hx)
    rw [min_eq_right (mul_le_mul_of_nonneg_right vx hs),Nat.sub_eq_zero_of_le h,
      Nat.sub_eq_zero_of_le (h.trans (Nat.le_succ _))]
    simp
  · have le : ⌊x⌋₊ + 1 ≤ v := h
    have xv : x ≤ v := (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast le)
    rw [min_eq_left (mul_le_mul_of_nonneg_right xv hs),Nat.cast_sub h.le,
      Nat.cast_sub le,Nat.cast_add,Nat.cast_one]
    ring

theorem exact_delay {I χ : ℝ} (pos : 0 < χ) (nn : 0 ≤ I) (j : ℕ) :
    ∃ P : Profile.Prefix (fun v => v * (I/χ)) I χ 0 j,
      ∀ v, P.info v = min (j * I) (v * (I/χ)) := by
  have n := div_nonneg nn pos.le
  have x : 0 ≤ (j:ℝ)*χ := by positivity
  have eq : (j:ℝ)*χ*(I/χ) = j*I := by
    rw [mul_assoc,mul_div_cancel₀ _ pos.ne']
  refine ⟨⟨delay x,by rw [delay_mean,sub_self,abs_zero],fun v => min (j * I) (v * (I/χ)),
    ?_,?_⟩,fun _ => rfl⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈(j:ℝ)*χ⌉₊] with v hv
    exact (min_eq_left (eq.ge.trans (mul_le_mul_of_nonneg_right
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hv)) n))).symm
  · intro v
    rw [delay_gain x n,eq,sub_self,abs_zero]

end DistinctPressure.PacketGain
