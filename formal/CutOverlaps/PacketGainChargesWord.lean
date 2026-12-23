import CutOverlaps.PacketGainCharges

/-! Every distinct product has a spelling at the stated length.
In particular, its basic inverse charge does not depend on a
choice of representative. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise Topology

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k : ℕ} {B : Type*}
    {u v : unitInterval → unitInterval} {a b : ℝ}

variable {g : LipEnd unitInterval}

private theorem lastIn {α : Type*} [Monoid α] (S : System α) {g : α}
    (h : g ∈ S.maps (n+1)) : ∃ w ∈ S.maps n, ∃ i ∈ S.letters, w * i = g := by
  classical
  rw [System.maps,pow_succ] at h
  exact Finset.mem_mul.mp h

theorem last_letter (h : g ∈ G.family.system.maps (n+1)) :
    ∃ w ∈ G.family.system.maps n, ∃ i, w * G.letter i = g := by
  obtain ⟨w,hw,y,hy,eq⟩ := lastIn G.family.system h
  obtain ⟨i,rfl⟩ := G.mem_letters.mp hy
  exact ⟨w,hw,i,eq⟩

theorem spelling (h : g ∈ G.family.system.maps n) :
    ∃ w : Path σ, Extends (fun x => g • x) (composeMaps G.map n w) := by
  classical
  induction n generalizing g with
  | zero =>
    have eq : g = 1 := Finset.mem_one.mp (by simpa only [System.maps,pow_zero] using h)
    subst g
    exact ⟨fun _ => Classical.arbitrary σ,fun _ => rfl,fun _ _ => differentiableAt_id⟩
  | succ n ih =>
    obtain ⟨z,hz,i,rfl⟩ := last_letter h
    obtain ⟨w,hw⟩ := ih hz
    let w' := Function.update w (n:ℤ) i
    have same : block 0 n w' = block 0 n w := by
      funext j
      exact Function.update_of_ne (by have := j.isLt; omega : 0+(j.val:ℤ) ≠ (n:ℤ)) _ _
    have last : w' (n:ℤ) = i := Function.update_self _ _ _
    refine ⟨w',?_⟩
    rw [composeMaps,maps_agree G.map n same,last]
    exact hw.compose (G.extends_map i)

omit [Fintype σ] [Nonempty σ] in
theorem step_charge (G : Generators σ) (i : σ) :
    Charge (G.restrict i) (-Pressure.bits G.lo) := by
  intro x y
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),pow_bits G.lo_pos]
  exact (le_inv_mul_iff₀ G.lo_pos).mpr (G.lower i x y)

theorem raw_charge (h : g ∈ G.family.system.maps n) :
    Charge (fun x => g • x) (n * (-Pressure.bits G.lo)) := by
  induction n generalizing g with
  | zero =>
    have eq : g = 1 := Finset.mem_one.mp (by simpa only [System.maps,pow_zero] using h)
    rw [eq,Nat.cast_zero,zero_mul]
    exact Charge.id
  | succ n ih =>
    obtain ⟨z,hz,i,rfl⟩ := last_letter h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih hz).comp (step_charge G i)

theorem generator_cost_nn (G : Generators σ) : 0 ≤ -Pressure.bits G.lo := by
  have bound : G.lo ≤ 1 := G.family.system.lo_le_hi.trans G.hi_lt.le
  exact neg_nonneg.mpr ((Pressure.bits_le G.lo_pos bound).trans_eq Pressure.bits_one)

end DistinctPressure.PacketGain
