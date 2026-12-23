import CutOverlaps.PlaceSelectBalanceLimit
import CutOverlaps.PlaceSelectBalancePressure

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

variable [Fintype A] {d p ε : ℝ}

/-- Divide the available margin between the quadratic tilt, the
polynomial type loss, and the positive growth rate that must remain. -/
theorem Peak.select (h : Peak F s d p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ W w, Pool F W w ∧ N ≤ w.length ∧ (∀ u ∈ W, even ε u) ∧
        δ * w.length ≤ height q s W w := by
  let k := Fintype.card A
  let δ := (p-d*k)/4
  have margin : 0 < δ := div_pos (sub_pos.mpr h.gap) (by norm_num)
  refine ⟨δ,margin,?_⟩
  intro ε he N
  let t := min δ (d*ε^2/5)
  have hd := h.pos
  have ht : 0 < t := lt_min margin (by positivity)
  obtain ⟨C,_,cap⟩ := h.cap (p+t) (by linarith)
  obtain ⟨M,bound⟩ := eventually_atTop.mp
    ((sublinear k ht).and (((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ht).eventually
      (eventually_ge_atTop (2*C))))
  obtain ⟨W,w,pool,len,high⟩ := h.near (p-t) (by linarith) (max M N)
  obtain ⟨low,cut⟩ := bound w.length (le_trans (le_max_left _ _) len)
  change 2*C ≤ t * w.length at cut
  let V := W.filter (even ε)
  have many : W.card ≤ 2 * V.card := by
    by_contra few
    have no := pool.limit he hd.le cap few
    have short : t ≤ d*ε^2/5 := min_le_right _ _
    change Real.log (loss (Fintype.card A) _) ≤ _ at low
    linarith [mul_le_mul_of_nonneg_right short (Nat.cast_nonneg (α:=ℝ) w.length)]
  have sub : V ⊆ W := Finset.filter_subset _ _
  have nonempty : V.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_pos.mpr pool.live
    omega)
  have good : Pool F V w := ⟨nonempty,pool.inj.mono sub,fun _ e => pool.same _ (sub e)⟩
  refine ⟨V,w,good,(le_max_right M N).trans len,fun _ e => (Finset.mem_filter.mp e).2,?_⟩
  have big : (W.card:ℝ) ≤ loss k w.length * V.card :=
    (show (W.card:ℝ) ≤ 2 * V.card by exact_mod_cast many).trans
      (mul_le_mul_of_nonneg_right (loss_ge _ _) (Nat.cast_nonneg _))
  have ratio := Real.log_le_log pool.pos big
  rw [Real.log_mul (lt_of_lt_of_le (by norm_num) (loss_ge _ _)).ne' good.pos.ne'] at ratio
  have slim : t ≤ (p-d*k)/4 := min_le_left _ _
  have cost : d * energy w ≤ d * (k * (w.length:ℝ)) :=
    mul_le_mul_of_nonneg_left (energy_bound _) hd.le
  unfold score height at high
  unfold δ height
  linarith [mul_le_mul_of_nonneg_right slim (Nat.cast_nonneg (α:=ℝ) w.length),
    mul_nonneg margin.le (Nat.cast_nonneg (α:=ℝ) w.length)]

end Balance

end CutOverlaps.History.Sets.Guard
