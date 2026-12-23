import CutOverlaps.HistoryTailBounds

/-! Choose the minimum testing coefficient before the separated
subsystem and before the packet length. The full derivative and
alphabet constants can enter only the final lower bound on n. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {C L N : ℕ} {θ β : ℝ} {q : Source K}

structure Room (C L : ℕ) (d θ β : ℝ) : Prop where
  positive : 0 < L
  tight : 3*(C:ℝ) ≤ L
  power : d = 0 ∨ 4*(C:ℝ) ≤ d*L
  wide : d < θ
  budget : 38*(C:ℝ) ≤ β/2*(θ-d)*L

theorem room (C : ℕ) (nn : 0 ≤ d) (wide : d < θ) (err : 0 < β) :
    ∀ᶠ L : ℕ in atTop, Room C L d θ β := by
  have large := tendsto_natCast_atTop_atTop (R := ℝ)
  have cost : 0 < β/2*(θ-d) := mul_pos (by positivity) (sub_pos.mpr wide)
  have power : ∀ᶠ L : ℕ in atTop, d = 0 ∨ 4*(C:ℝ) ≤ d*L := by
    rcases nn.eq_or_lt with e | p
    · exact Eventually.of_forall (fun _ => Or.inl e.symm)
    filter_upwards [large.eventually (eventually_ge_atTop (4*C/d))] with L le
    exact Or.inr ((div_le_iff₀' p).mp le)
  filter_upwards [eventually_gt_atTop 0,large.eventually (eventually_ge_atTop (3*(C:ℝ))),
    power,large.eventually (eventually_ge_atTop (38*C/(β/2*(θ-d))))] with L pos fee pow size
  exact ⟨pos,fee,pow,wide,(div_le_iff₀' cost).mp size⟩

theorem Room.ample (r : Room C L d θ β) (large : L ≤ k) :
    d = 0 ∨ 4*ratio C k ≤ d := by
  rcases r.power with eq | paid
  · exact Or.inl eq
  have pk := r.positive.trans_le large
  have product : 4*(C:ℝ) ≤ d*k := by
    have nn : 0 ≤ d := nonneg_of_mul_nonneg_left
      ((show 0 ≤ 4*(C:ℝ) by positivity).trans paid) (by exact_mod_cast r.positive : (0:ℝ) < L)
    exact paid.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large) nn)
  right
  rw [ratio,←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact product

omit [Fintype σ] [Nonempty σ] in
theorem Room.ready (r : Room C L d θ β) (D : Distortion.Data G.map Line.segment)
    (large : L ≤ k) (base : 1 ≤ C) (small : d ≤ 1)
    (pos : 0 ≤ a) (below : a ≤ d) (approx : (d-a)*k ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Ready D n k C a d := by
  have hk := r.positive.trans_le large
  have ratio_pos : 0 < ratio C k := div_pos (by exact_mod_cast base) (by positivity)
  have room : 3*ratio C k ≤ 1 := by
    rw [ratio,←mul_div_assoc,div_le_one (by positivity)]
    exact r.tight.trans (Nat.cast_le.mpr large)
  have pay : d ≤ a+ratio C k := by
    have gap : d-a ≤ (C:ℝ)/k := (le_div_iff₀ (by positivity)).mpr
      (approx.trans (by exact_mod_cast base))
    unfold ratio
    linarith only [gap]
  have lim : Tendsto (fun n => 3*period n) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul 3
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (toll D)),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop three),lim.eventually_lt_const ratio_pos] with n hn toll three near
  exact ⟨base,hk,hn,pos,pay,below,small,toll,three,near.le,room⟩

end CutOverlaps.History.Tail
