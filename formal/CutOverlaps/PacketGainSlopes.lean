import DistinctPressure.PacketRate

/-! Room for the old product. The report accuracy coefficient may
be fixed independently of the desired entropy error. -/

noncomputable section
open Filter
namespace DistinctPressure.PacketGain

theorem slopes {d I χ : ℝ} (pos : 0 < χ) (hd : 0 < d) (lt : d < I) :
    ∃ a b t η : ℝ, 0 < a ∧ a < b ∧ b < χ ∧ 0 < t ∧ 0 < η ∧
      t+η < I/χ ∧ d < t*a := by
  obtain ⟨t,low,high⟩ := exists_between (div_lt_div_of_pos_right lt pos)
  have pt := (div_pos hd pos).trans low
  obtain ⟨a,ha,above⟩ := exists_between (show d/t < χ from
    (div_lt_iff₀' pt).mpr ((div_lt_iff₀ pos).mp low))
  obtain ⟨b,hb,small⟩ := exists_between above
  obtain ⟨u,hu,hu'⟩ := exists_between high
  exact ⟨a,b,t,u-t,(div_pos hd pt).trans ha,hb,small,pt,sub_pos.mpr hu,
    by linarith only [hu'],(div_lt_iff₀' pt).mp ha⟩

theorem horizon {d a b t : ℝ} {C : ℕ}
    (pa : 0 < a) (ab : a < b) (bc : b < C) (pt : 0 < t) (gap : d < t*a)
    (v₀ : ℕ) (K B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∃ v : ℕ, v₀ ≤ v ∧ v+1 ≤ C*m ∧
      (v:ℝ)+K ≤ m*b ∧ m*d+B ≤ t*v := by
  have large {x y : ℝ} (hx : 0 < x) : ∀ᶠ m : ℕ in atTop, y ≤ m*x := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (y/x))] with m h
    exact (div_le_iff₀ hx).mp h
  filter_upwards [large (y := v₀) pa, large (y := 2) (sub_pos.mpr (ab.trans bc)),
    large (y := K+1) (sub_pos.mpr ab),large (y := B) (sub_pos.mpr gap)]
    with m h₀ h₁ h₂ h₃
  let v := ⌈(m:ℝ)*a⌉₊
  have lo : (m:ℝ)*a ≤ v := Nat.le_ceil _
  have hi : (v:ℝ) < m*a + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨v,Nat.cast_le.mp (h₀.trans lo),?_,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hi,h₁]
  · linarith only [hi,h₂]
  · linarith only [h₃,mul_le_mul_of_nonneg_left lo pt.le]

end DistinctPressure.PacketGain
