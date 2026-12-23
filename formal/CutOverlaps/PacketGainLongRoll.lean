import CutOverlaps.PacketGainLongSat

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain.LongRow
open Components Phase Localization

variable {k l n v V N j : ℕ} {x y w ζ s p A C T : ℝ}
    {I : Type*} [Fintype I] [Nonempty I] {D : Charts s}

variable {W L R : ℕ}

theorem eventually_saturated (D : Charts s) (pos : 0 < W) (p M T : ℝ) (L R : ℕ)
    (hz : 0 < ζ) (tiny : ζ < 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, n ≤ x →
      let k := ⌈x^2⌉₊
      let m := n*k
      (2+2*ζ)*x ≤ Defect.resolution m 0/4 ∧
      Saturated D (T*m) (p*m) M (W*m) k (R*m) (L*m) x ζ := by
  obtain ⟨n₀,H⟩ := eventually_atTop.1 (roll D pos p M T L R)
  obtain ⟨x₀,K⟩ := eventually_atTop.1 (large_power hz)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop n₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max x₀ (2/ζ)))]
    with n big late large
  intro x hn k m
  have mx := rows_bound big hn
  have hx := (Nat.cast_nonneg _).trans hn
  have gap := (div_le_iff₀' hz).mp ((le_max_right _ _).trans (large.trans hn))
  have small : ζ*x ≤ x := mul_le_of_le_one_left hx (by linarith only [tiny])
  have live : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hn
  have n₁ : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  refine ⟨?_,H m (late.trans (Nat.le_mul_of_pos_right _ n₁)) k
    (Nat.le_mul_of_pos_left k (by omega)) x ζ gap small ?_⟩
  · rw [Defect.resolution,zero_add,pow_one]
    change (2+2*ζ)*x ≤ 32*(↑(n*⌈x^2⌉₊:ℕ):ℝ)/4
    linarith only [small,mx.1,hx]
  refine (mul_self_le_mul_self (Nat.cast_nonneg _) mx.2).trans ?_
  rw [←pow_add]
  exact K x ((le_max_left _ _).trans (large.trans hn))


end DistinctPressure.PacketGain.LongRow
