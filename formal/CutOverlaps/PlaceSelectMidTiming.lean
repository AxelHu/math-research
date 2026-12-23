import CutOverlaps.PlaceSelectMidWindow

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [Fintype X]
    [MeasurableSpace Y]
    [MeasurableSpace Γ]
    [MeasurableSpace U]
    {κ : Measure X} {ρ : Measure Y} {γ : Measure Γ} {ν : Measure U}
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ

variable {R S E L G H V₀ : ℕ}
    (d : Disks.Ground F K D I V i r) (c : Locate.Atlas I V)
    (a₀ : Lens.Precision D ε θ)

def roof (J : ℕ) : ℕ := 32^(J+1)

theorem height (h : j < J) :
    ⌈Defect.resolution n j/4⌉₊ ≤ roof J*n := by
  rw [roof]
  apply Nat.ceil_le.mpr
  rw [Defect.resolution,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (div_le_self (by positivity) (by norm_num)) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (Nat.cast_nonneg _)

structure Timing (d : Disks.Ground F K D I V i r) (c : Locate.Atlas I V)
    (a₀ : Lens.Precision D ε θ) (C : ℝ) (M S E L G V₀ n : ℕ) : Prop where
  big : 2 ≤ n
  bound : d.data.maximum ≤ (2:ℝ)^n
  budget : Locate.Budget d c C n (M*n) ((d.P*E)*n) (V₀*n) ((d.P*S+1)*n) (G*(L*n)) (L*n)
  count : Lens.Count d a₀ C M G L n

theorem timing (pc : 0 ≤ C) (long : 0 < L) (pos : 0 < V₀)
    (cap : (M:ℝ) ≤ a₀.κ/2*L) (S E G : ℕ) :
    ∀ᶠ n : ℕ in atTop, Timing d c a₀ C M S E L G V₀ n := by
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop d.data.maximum),
    Locate.budgets d c C M (d.P*E) (d.P*S+1) V₀ (G*L+L),
    Lens.count d a₀ pc long cap G] with n big bound pay count
  refine ⟨big,bound,pay _ _ _ _ (Nat.le_mul_of_pos_left _ pos) le_rfl le_rfl ?_
    (Nat.le_mul_of_pos_left _ long) ?_,count⟩
  · rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.le_add_right _ _
  · rw [Nat.add_mul]
    exact Nat.le_add_left _ _

def cost (d : Disks.Ground F K D I V i r) (E L G : ℕ) := 1+d.P*E+(G*L+L)

theorem early (enough : cost d E L G ≤ H) :
    n + ((d.P*E)*n) + (G*(L*n)+L*n) ≤ H*n := by
  simpa only [cost,Nat.add_mul,Nat.one_mul,Nat.mul_assoc G L n] using
    Nat.mul_le_mul_right n enough

end Mid

end CutOverlaps.History.Sets
