import CutOverlaps.ProfileLevel

/-! One offset in the physical window. The current row may be read
at its later level, and the level change is an injection on starts.
Zero-length clock intervals contribute nothing. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ) (t : ℕ) (x : Samples q)

def stage :=
  ∑ j, if a.current s c q x k t j then a.errorNow s c q θ t x j k δ else 0

theorem stage_zero (bad : ¬(a.frames s c).interior q k t x) :
    a.stage s c q θ k δ t x = 0 := by
  have e (j) : ¬a.current s c q x k t j := fun h => bad h.interior
  simp only [stage,e,if_false,sum_const_zero]

theorem stage_eq {j : Fin m} (ok : a.current s c q x k t j) :
    a.stage s c q θ k δ t x = a.errorNow s c q θ t x j k δ := by
  rw [stage,sum_eq_single j,if_pos ok]
  · exact fun i _ hi => if_neg fun h => hi (h.unique ok)
  exact fun hi => (hi (mem_univ _)).elim

theorem stage_range (pos : 0 ≤ δ) :
    0 ≤ a.stage s c q θ k δ t x ∧ a.stage s c q θ k δ t x ≤ maxError K k δ := by
  by_cases h : (a.frames s c).interior q k t x
  · obtain ⟨j,hj⟩ := interior_iff.mp h
    rw [a.stage_eq s c q θ k δ t x hj]
    exact ⟨row_nn _ _ _ _ _ _ _ _,row_cap _ _ _ _ _ _ _ pos _⟩
  rw [a.stage_zero s c q θ k δ t x h]
  exact ⟨le_rfl,zero_le_one.trans (maxError_one _ _ pos)⟩

theorem stage_known {y : Samples q}
    (hy : y ∈ ((a.frames s c).history q θ t).atPoint x) :
    a.stage s c q θ k δ t y = a.stage s c q θ k δ t x := by
  refine sum_congr rfl fun j _ => ?_
  have e : a.current s c q y k t j ↔ a.current s c q x k t j := by
    unfold current tickAt productAt
    rw [(a.frames s c).same q θ hy]
  simp only [e,a.now_known s c q θ t x j hy]

variable (b : Frames.Pace (Fintype.card K)) (i : ℕ)

def tracked :=
  if (a.frames s c).interior q b.span t x then a.stage s c q θ b.k b.δ (t+i*b.k) x else 0

theorem tracked_range :
    0 ≤ a.tracked s c q θ t x b i ∧ a.tracked s c q θ t x b i ≤ maxError K b.k b.δ := by
  unfold tracked
  split
  · exact a.stage_range s c q θ b.k b.δ (t+i*b.k) x b.margin.le
  exact ⟨le_rfl,zero_le_one.trans (maxError_one _ _ b.margin.le)⟩

theorem shift_current {j : Fin m} (hi : i < b.q) (h : a.current s c q x b.span t j) :
    a.current s c q x b.k (t+i*b.k) j := by
  have e : (i+1)*b.k ≤ b.q*b.k := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at e
  unfold current at h ⊢
  unfold Frames.Pace.span at h
  omega

theorem tracked_seen (hi : i < b.q) :
    History.adapted (fun u y => a.tracked s c q θ u y b i)
      ((a.frames s c).history q θ) (s := b.span) := by
  intro u z y hy
  let w := a.frames s c
  have hu := w.earlier q θ (Nat.le_add_right _ _) z hy
  have d : i*b.k ≤ b.span :=
    (Nat.mul_le_mul_right _ hi.le).trans (Nat.le_add_right _ _)
  have hv := w.earlier q θ (Nat.add_le_add_left d u) z hy
  dsimp only
  rw [tracked,tracked,(a.frames s c).interior_known q b.span u z θ hu,
    a.stage_known s c q θ b.k b.δ (u+i*b.k) z hv]

end CutOverlaps.Dictionary.Layout
