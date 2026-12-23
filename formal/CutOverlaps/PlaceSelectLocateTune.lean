import CutOverlaps.PlaceSelectLocateCap
import CutOverlaps.PacketGainLongRoll

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ

variable {c : Atlas I V} {X : Type*} [Fintype X] [Nonempty X]
    {p w o T N G u : ℕ} {s z₀ : ℝ}

structure Gaps (n : ℕ) (s t : ℝ) (w : ℕ) : Prop where
  pos : 0 ≤ s
  order : s ≤ t
  start : (n:ℝ)*n ≤ Scale.resolution s
  middle : Scale.resolution s * ((n:ℝ)*n) ≤ Scale.resolution t
  stop : depth t + n*n ≤ w

theorem gap (g : Gaps n s t w) (le : p+1 ≤ n*n) (room : c.K*4*(5+v) ≤ n*n) :
    c.K*(depth s+p+1)*(5+v) ≤ depth t := by
  have len : (p:ℝ)+1 ≤ (n:ℝ)*n := by exact_mod_cast le
  have cost : (c.K:ℝ)*4*(5+v) ≤ (n:ℝ)*n := by exact_mod_cast room
  have r := Scale.resolution_pos s
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ c.K*(4*Scale.resolution s)*(5+v) := by
      gcongr
      linarith only [depth_le g.pos,g.start,len,r]
    _ = Scale.resolution s * (c.K*4*(5+v)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left cost r.le).trans (g.middle.trans (depth_ge t))

structure Budget (d : Disks.Ground F K D I V i q) (c : Atlas I V) (C : ℝ)
    (n p e v o T N : ℕ) : Prop where
  fixed : Fixed d c C n
  cost : c.K*4*(5+v) ≤ n*n
  cap : p+n+o+4+e+T+N ≤ n*n
  time : n ≤ T+N
  small : n ≤ v

theorem budgets (c : Atlas I V) (C : ℝ) (P E J B L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v o T N, n ≤ v → v ≤ B*n → o ≤ J*n → T ≤ L*n →
      n ≤ N → N ≤ L*n → Budget d c C n (P*n) (E*n) v o T N := by
  filter_upwards [eventually_fixed d c C,
    eventually_ge_atTop (c.K*4*(5+B)),eventually_ge_atTop (P+1+J+4+E+L+L)]
    with n fixed long full
  intro v o T N hv lv lo lt hn ln
  have pos := fixed.large
  refine ⟨fixed,?_,?_,by omega,hv⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ long)
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  refine le_trans ?_ (Nat.mul_le_mul_right _ full)
  simp only [Nat.add_mul,one_mul]
  omega

end Locate

end CutOverlaps.History.Sets
