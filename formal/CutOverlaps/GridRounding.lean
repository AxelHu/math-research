import CutOverlaps.PointGridSlopes

/-! Turning strict tests indexed by word lengths into bounds
for every sufficiently fine grid level. -/

noncomputable section
open Filter
namespace CutOverlaps.ProfileArithmetic

variable {a c t s χ : ℝ} {F : ℕ → ℝ}

theorem ceil_lower (mono : Monotone F) (ha : 0 < a) (ht : 0 < t) (gap : t*a < c)
    (low : ∀ᶠ n : ℕ in atTop, n*c ≤ F ⌈n*a⌉₊) :
    ∀ᶠ L : ℕ in atTop, L*t ≤ F L := by
  obtain ⟨N,ready⟩ := eventually_atTop.1 low
  have pos := (mul_pos ht ha).trans gap
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (N*c/t))
  filter_upwards [chunks ha ht.le gap Nat.one_pos 0,large] with L cover h
  obtain ⟨n,room,pay⟩ := cover
  rw [Nat.mul_one,add_zero] at room
  rw [Nat.cast_one,one_mul] at pay
  rw [mul_comm t] at pay
  have limit := ((div_le_iff₀ ht).mp h).trans pay
  have ge : N ≤ n := Nat.cast_le.mp (le_of_mul_le_mul_right limit pos)
  exact pay.trans ((ready n ge).trans (mono (Nat.ceil_le.mpr room)))

theorem floor_upper (mono : Monotone F) (ha : 0 < a) (hc : 0 < c) (gap : c < t*a)
    (up : ∀ᶠ n : ℕ in atTop, F ⌊n*a⌋₊ ≤ n*c) :
    ∀ᶠ L : ℕ in atTop, F L ≤ L*t := by
  obtain ⟨N,ready⟩ := eventually_atTop.1 up
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (max (N*a) (a*c/(t*a-c))))
  filter_upwards [large] with L h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  let n := ⌈(L:ℝ)/a⌉₊
  have enough : (L:ℝ) ≤ n*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have paid : (n:ℝ)*a ≤ L+a := by
    have b := Nat.ceil_lt_add_one (by positivity : 0 ≤ (L:ℝ)/a)
    apply (le_div_iff₀ ha).mp
    rw [add_div,div_self ha.ne']
    exact b.le
  have ge : N ≤ n := Nat.cast_le.mp (le_of_mul_le_mul_right (h₁.trans enough) ha)
  refine ((mono (Nat.le_floor enough)).trans (ready n ge)).trans ?_
  apply le_of_mul_le_mul_right _ ha
  linarith only [mul_le_mul_of_nonneg_right paid hc.le,(div_le_iff₀ (sub_pos.mpr gap)).mp h₂]

theorem upper_slopes (pos : 0 < χ) (nn : 0 ≤ s) (gt : s/χ < t) :
    ∃ a c : ℝ, 0 < a ∧ a < χ ∧ s < c ∧ c < t*a := by
  have ht := (div_nonneg nn pos.le).trans_lt gt
  have le : s/t < χ := (div_lt_iff₀ ht).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ pos).mp gt)
  obtain ⟨a,high,low⟩ := exists_between le
  have x := (div_lt_iff₀ ht).mp high
  rw [mul_comm] at x
  obtain ⟨c,hc,gap⟩ := exists_between x
  exact ⟨a,c,(div_nonneg nn ht.le).trans_lt high,low,hc,gap⟩

end CutOverlaps.ProfileArithmetic
