import CutOverlaps.PlaceSelectSplitReady

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

variable {C L N : ℕ} {θ β : ℝ}

structure Room (C L : ℕ) (δ θ β : ℝ) : Prop where
  positive : 0 < L
  tight : 5*(C:ℝ) ≤ L
  power : δ = 0 ∨ 6*(C:ℝ) ≤ δ*L
  wide : δ < θ
  budget : 63*(C:ℝ) ≤ β/2*(θ-δ)*L

theorem room (C : ℕ) (nn : 0 ≤ δ) (wide : δ < θ) (err : 0 < β) :
    ∀ᶠ L : ℕ in atTop, Room C L δ θ β := by
  have large := tendsto_natCast_atTop_atTop (R := ℝ)
  have cost : 0 < β/2*(θ-δ) := mul_pos (by positivity) (sub_pos.mpr wide)
  have power : ∀ᶠ L : ℕ in atTop, δ = 0 ∨ 6*(C:ℝ) ≤ δ*L := by
    rcases nn.eq_or_lt with e | p
    · exact Eventually.of_forall (fun _ => Or.inl e.symm)
    filter_upwards [large.eventually (eventually_ge_atTop (6*C/δ))] with L le
    exact Or.inr ((div_le_iff₀' p).mp le)
  filter_upwards [eventually_gt_atTop 0,large.eventually (eventually_ge_atTop (5*(C:ℝ))),
    power,large.eventually (eventually_ge_atTop (63*C/(β/2*(θ-δ))))] with L pos fee pow size
  exact ⟨pos,fee,pow,wide,(div_le_iff₀' cost).mp size⟩

theorem Room.ample (room_data : Room C L δ θ β) (large : L ≤ k) :
    δ = 0 ∨ 6*ratio C k ≤ δ := by
  rcases room_data.power with eq | paid
  · exact Or.inl eq
  have pk := room_data.positive.trans_le large
  have product : 6*(C:ℝ) ≤ δ*k := by
    have nn : 0 ≤ δ := nonneg_of_mul_nonneg_left
      ((show 0 ≤ 6*(C:ℝ) by positivity).trans paid) (by exact_mod_cast room_data.positive : (0:ℝ) < L)
    exact paid.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large) nn)
  right
  rw [ratio,←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact product

theorem Room.ready (room_data : Room C L δ θ β) (d : Disks.Ground F K D I V i r)
    (large : L ≤ k) (base : 1 ≤ C) (small : δ ≤ 2)
    (pos : 0 ≤ a) (below : a ≤ δ) (approx : (δ-a)*k ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Ready d n k C a δ := by
  have hk := room_data.positive.trans_le large
  have ratio_pos : 0 < ratio C k := div_pos (by exact_mod_cast base) (by positivity)
  have room : 5*ratio C k ≤ 1 := by
    rw [ratio,←mul_div_assoc,div_le_one (by positivity)]
    exact room_data.tight.trans (Nat.cast_le.mpr large)
  have pay : δ ≤ a+ratio C k := by
    have gap : δ-a ≤ (C:ℝ)/k := (le_div_iff₀ (by positivity)).mpr
      (approx.trans (by exact_mod_cast base))
    unfold ratio
    linarith only [gap]
  have lim : Tendsto (fun n => 9*period n) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul 9
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (tax d + reach d + 1)),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (price d)),lim.eventually_lt_const ratio_pos] with n hn toll three near
  exact ⟨base,hk,hn,pos,pay,below,small,toll,three,near.le,room⟩

end Split

end CutOverlaps.History.Sets
