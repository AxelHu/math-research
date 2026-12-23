import CutOverlaps.PlaceSelectSplitLists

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

variable {μ : Measure K} [IsProbabilityMeasure μ]
    {u N v : ℕ} {γ : ℝ}

def Upper (μ : Measure K) (γ δ c : ℝ) :=
  ∀ u N : ℕ, level μ (u+N) ≤ level μ u + (γ+δ)*N + c

def WindowFloor (μ : Measure K) (γ δ c : ℝ) :=
  ∀ u N : ℕ, Tail.Lower μ (bins K (u+N)) (bins K u) (γ*N) (δ*N+c)

theorem diff (compact : IsCompact K) (μ : Measure K) [IsProbabilityMeasure μ] (u N : ℕ) :
    level μ (u+N) = level μ u + entropy μ univ (bins K (u+N)) (bins K u) :=
  Tail.difference (bins_nested compact (Nat.le_add_right _ _))

omit [IsProbabilityMeasure μ] in
theorem many_steps (step : ∀ u : ℕ, level μ (u+v) ≤ level μ u + γ*v)
    (u j : ℕ) : level μ (u+j*v) ≤ level μ u + γ*(j*v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,step (u+j*v)]

theorem WindowFloor.upper (compact : IsCompact K) (h : WindowFloor μ γ δ c) (nn : 0 ≤ δ) (pos : 0 < v)
    (step : ∀ u : ℕ, level μ (u+v) ≤ level μ u + (γ+δ)*v) :
    Upper μ γ δ (2*δ*v+c) := by
  intro u N
  let j := N/v+1
  have below : N ≤ j*v := by
    have e := Nat.mod_add_div N v
    have lt := Nat.mod_lt N pos
    rw [mul_comm v] at e
    rw [show j = N/v+1 from rfl,Nat.add_mul,Nat.one_mul]
    omega
  let m := j*v-N
  have small : m ≤ v := by
    have le := Nat.div_mul_le_self N v
    unfold m j
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have cap : (m:ℝ) ≤ v := by exact_mod_cast small
  have nm : N+m = j*v := Nat.add_sub_of_le below
  have fee := (h (u+N) m).total
  have high := many_steps step u j
  have eq : (N:ℝ)+m = j*v := by exact_mod_cast nm
  rw [←nm,←Nat.add_assoc,diff compact μ (u+N) m,←eq] at high
  linarith only [high,fee,mul_le_mul_of_nonneg_left cap nn]

theorem WindowFloor.lists (compact : IsCompact K) (h : WindowFloor μ γ δ c) (top : Upper μ γ δ e)
    (positive : 0 < N) {θ β : ℝ} (wide : γ < θ)
    (room : 2*δ*N+c+e ≤ β/2*((θ-γ)*N)) :
    Nonempty (Lens.Tails μ (fun x => x.val) N ⌊(2:ℝ)^(θ*N)⌋₊ β) := by
  refine short compact (a := γ*N) (b := δ*N+c) (c := (γ+δ)*N+e) (fun u => h u N) ?_
    (mul_lt_mul_of_pos_right wide (by exact_mod_cast positive)) ?_
  · intro u
    linarith only [top u N,diff compact μ u N]
  linarith only [room]

omit [IsProbabilityMeasure μ] in
theorem WindowFloor.weaken (h : WindowFloor μ γ δ c) (large : c ≤ e) : WindowFloor μ γ δ e :=
  fun u N => (h u N).mono le_rfl (add_le_add le_rfl large)

omit [IsProbabilityMeasure μ] in
theorem Upper.weaken (h : Upper μ γ δ c) (large : c ≤ e) : Upper μ γ δ e :=
  fun u N => (h u N).trans (add_le_add le_rfl large)

end Split

end CutOverlaps.History.Sets
