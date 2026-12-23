import CutOverlaps.HistoryScanExpense

/-! Each packet is assigned an actual loss and two-sided
estimates with the same additive width at every record. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks
variable (q : Pack A)

def charge (φ : A → ℂ → ℂ) (a : q.R) := bits ‖deriv (q.map φ a) 0‖

def width (φ : A → ℂ → ℂ) := ⌊Clock.mean (records q) (charge q φ)⌋₊

structure Costs (φ : A → ℂ → ℂ) (I : Set ℂ) (d m M : ℝ) : Prop where
  nonneg : 0 ≤ d
  positive : ∀ a, 0 ≤ charge q φ a
  bounded : ∀ a, charge q φ a ∈ Icc m M
  forward : ∀ a, MapsTo (q.map φ a) I I
  letter : ∀ a, ∀ x ∈ I, ∀ y ∈ I,
    tolerance (charge q φ a+d) * dist x y ≤ dist (q.map φ a x) (q.map φ a y) ∧
    dist (q.map φ a x) (q.map φ a y) ≤ tolerance (charge q φ a-d) * dist x y

theorem costs [Fintype A] (g : Ground F K D I V i r) {M : ℕ}
    (long : ∀ a, n ≤ (q.word a).length) (short : ∀ a, (q.word a).length ≤ M*n) :
    Costs q φ I (distortion g) (speed g*n) ((g.P*M:ℕ)*n) := by
  have bound (a : q.R) := expense g (q.word a) g.center
  have pos := speed_pos g
  refine ⟨distortion_nn g,fun a => (mul_nonneg (Nat.cast_nonneg _) pos.le).trans (bound a).1,
    fun a => ⟨?_,?_⟩,fun a => g.stays _,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (long a)) pos.le).trans (bound a).1
  · refine (bound a).2.trans ?_
    rw [Nat.cast_mul,mul_assoc,← Nat.cast_mul M n]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (short a)) (Nat.cast_nonneg (α := ℝ) g.P)
  intro a x hx y hy
  have r₀ : 0 < g.data.maximum^2 := pow_pos (zero_lt_one.trans_le g.data.large) _
  have lower : tolerance (distortion g) = (g.data.maximum^2)⁻¹ := by
    rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),distortion,pow_bits r₀]
  have upper : tolerance (-distortion g) = g.data.maximum^2 := by
    rw [tolerance,neg_neg,distortion,pow_bits r₀]
  have exact' : tolerance (charge q φ a) = ‖deriv (q.map φ a) 0‖ :=
    allowance (g.large _ g.center)
  obtain ⟨up,lo⟩ := g.on_zero (q.word a) (g.base.sys.sub hy) (g.base.sys.sub hx)
  rw [sub_eq_add_neg,Grid.tolerance_add,Grid.tolerance_add,lower,upper,exact',
    mul_comm _ ((g.data.maximum^2)⁻¹),mul_assoc,inv_mul_le_iff₀ r₀,
    mul_comm _ (g.data.maximum^2)]
  exact ⟨lo,up⟩


end CutOverlaps.History.Sets.Scan
