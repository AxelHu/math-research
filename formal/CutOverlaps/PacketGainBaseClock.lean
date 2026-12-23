import CutOverlaps.PacketGainBaseForward

/-! Choose the component scale before fixing any of the public
data. At each requested clock scale the same subsequence and the
same coarse indices work for all source alphabets and packet shapes. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter

theorem stable_clock
    (G : Generators σ) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (size k : ℕ → ℕ) (grows : Tendsto size atTop atTop)
    (d : ∀ i, Scale.Support G.family.system (k i))
    (o : Source K) {b δ : ℝ} (hb : 0 < b)
    {p : ℕ → LipEnd unitInterval → ℝ} (target : ∀ n, G.family.system.Target n (p n))
    (start : ℕ) (pos : 0 < δ) :
    ∃ c ≥ start, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ C : ℕ, ∀ᶠ i in atTop,
        let n := size (j i)
        let m := o.data.copies b n
        ∀ (q : Source K) (u : q.A → Scale.Support G.family.system n)
            (π : q.A → Word o.A m) {B : Type} (g : q.A → B),
          Frame G o q (d (j i)) u π g →
          (∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law G.family.system n (p n) x) →
          MeasurePreserving π q.ν (Clock.row o m) →
          Clock.LowCost q (threeLabel G analytic o q (d (j i)) u π g c) (C*n) (δ*n) := by
  let m := fun i => o.data.copies b (size i)
  let r := fun i => front G analytic (d i) (size i)
  let v := fun i => oldTag o (d i).val (m := m i) (size i)
  obtain ⟨c,large,j,mono,bill⟩ :=
    stable_base o size grows hb target r v start pos
  refine ⟨c,large,j,mono,?_⟩
  intro C
  let a := max c (C+1)
  have positive := (grows.comp mono.tendsto_atTop).eventually (eventually_gt_atTop 0)
  filter_upwards [positive,bill a (le_max_left _ _)] with i big fine
  intro n l q u π B g frame law mp
  have room : C*n+1 ≤ a*n := by
    have h := Nat.mul_le_mul_right n (le_max_right c (C+1))
    rw [Nat.succ_mul] at h
    exact (Nat.add_le_add_left (show 1 ≤ n from big) _).trans h
  exact frame.lowCost analytic law mp (le_max_left _ _) room fine

theorem old_scale (o : Source K) {b : ℝ} (hb : 0 < b) (a : ℕ) :
    ∃ start : ℕ, ∀ c ≥ start, ∀ n ≥ o.data.slots, a * o.data.copies b n ≤ c*n := by
  obtain ⟨start,hs⟩ := exists_nat_ge ((a:ℝ)*(b+1))
  refine ⟨start,fun c hc n hn => ?_⟩
  have upper := o.data.slots_upper hb.le hn
  have one : (1:ℝ) ≤ o.data.slots := by exact_mod_cast o.data.slots_pos
  rw [Nat.cast_mul] at upper
  have bound := (le_mul_of_one_le_right (Nat.cast_nonneg (o.data.copies b n)) one).trans upper
  have big := hs.trans (Nat.cast_le.mpr hc)
  have val : (a:ℝ)*o.data.copies b n ≤ (c:ℝ)*n := by
    exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg a)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right big (Nat.cast_nonneg n)))
  exact_mod_cast val

end DistinctPressure.PacketGain
