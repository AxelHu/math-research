import CutOverlaps.HistoryBridgeLink

/-! Uniform scales for the polynomial connection. The two
powers of the anchor multiplier are fixed in the order required
by marker recognition. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open DistinctPressure Metric
variable {C : MarkerChart seg} {X Y : ℝ → ℝ}
open Phase

structure Speed (q : ℕ → ℝ) (d D E N : ℕ) : Prop where
  tends : Tendsto (fun m => |q m|) atTop (𝓝 0)
  live : ∀ m, 0 < |q m|
  low : ∀ᶠ m in atTop, |q m|^d ≤ period ((E+1)*m)
  high : ∀ᶠ m in atTop, |q m|^D ≤ period ((N+1)*m)

structure Enough (K L M r z δ q σ h ε : ℝ) (d D : ℕ) : Prop where
  pos : 0 < |q|
  unit : |q| ≤ 1
  room : |q| * L ≤ r
  shift : offset K * (|q| * L) ≤ r
  nn : 0 ≤ σ
  small : σ ≤ 1/2
  tag : δ ≤ 1
  scale : 2*K^2*σ ≤ δ
  tiny : M * (|q| * L) ≤ δ
  coef : 8*L*δ ≤ z
  upper : M * |q|^d ≤ h
  approx : L * (M * L^(D+1) * |q|^D + 2*K^2*L*σ) ≤ ε
  bound : ε ≤ 1

theorem choose {q : ℕ → ℝ} {E N : ℕ} (speed : Speed q d D E N)
    (K : ℝ) (l : 1 ≤ L) (big : 1 ≤ M) (pr : 0 < r) (pz : 0 < z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, Enough K L M r z δ (q m)
      (period ((N+1)*m)) (period (E*m)) (period (N*m)) d D := by
  have l0 := zero_lt_one.trans_le l
  have m0 := zero_lt_one.trans_le big
  let δ := min 1 (z/(8*L))
  have p : 0 < δ := lt_min zero_lt_one (by positivity)
  have paid : 8*L*δ ≤ z := (le_div_iff₀' (by positivity : 0 < 8*L)).mp (min_le_right _ _)
  have a := speed.tends.mul_const L
  rw [zero_mul] at a
  have b := a.const_mul (offset K)
  have c := a.const_mul M
  have t := Jet.decay (N+1) (Nat.succ_pos _)
  have e := t.const_mul (2*K^2)
  rw [mul_zero] at b c e
  let W := L * (M*L^(D+1) + 2*K^2*L)
  refine ⟨δ,p,?_⟩
  filter_upwards [speed.low,speed.high,speed.tends.eventually (gt_mem_nhds zero_lt_one),
    a.eventually (gt_mem_nhds pr),b.eventually (gt_mem_nhds pr),
    c.eventually (gt_mem_nhds p),t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    e.eventually (gt_mem_nhds p),Jet.absorb (Nat.lt_succ_self E) M,
    Jet.absorb (Nat.lt_succ_self N) W] with m lo hi unit room shift tiny small scale s u
  refine ⟨speed.live _,unit.le,room.le,shift.le,(period_pos _).le,small.le,
    min_le_left _ _,scale.le,tiny.le,paid,(mul_le_mul_of_nonneg_left lo m0.le).trans s,
    ?_,Jet.unit _⟩
  refine le_trans ?_ u
  unfold W
  rw [mul_assoc L,add_mul (M*L^(D+1))]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi
    (by positivity)) le_rfl) l0.le

end CutOverlaps.History.Scaled
