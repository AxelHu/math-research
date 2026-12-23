import CutOverlaps.HistoryScanClimb

/-! On the typical set, the initial square also controls
each sampled node up to the common distortion allowance. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

variable [Fintype A] (p : Normal F K D I V i r)
    {J s : ℕ} {T : Set (Path q.R)}
    (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)

include cap p

theorem Band.tap (band : Band q φ I l (v-s) (v+s) T) (le : s ≤ v)
    (x : Path q.R) (hx : x ∈ T) {a : ℂ} (ha : a ∈ I) :
    dist (center q φ l x) (W (stem q l x) a) ≤ 2^(J+s)*period v := by
  have ho := interior_subset p.room
  rw [center,stem,q.row_path,pow_add,mul_assoc,Clock.shift_period le,mul_comm ((2:ℝ)^J)]
  exact (band.upper _ hx _ ho _ ha).trans
    (mul_le_mul_of_nonneg_left (cap _ _ ho ha) (period_pos _).le)

theorem Band.root (band : Band q φ I (k+t) (v-s) (v+s) T)
    (le : s ≤ v) (loc : ∀ j, z j ∈ I) (H : ℕ) :
    entropy q.paths univ (tier q φ k t v z (v+s+H)) (start q φ k t v) ≤
      ((J:ℝ)+2*s+H+4)*(2*d:ℕ) +
        (1+q.paths.real Tᶜ*((J:ℝ)+(v+s+H:ℕ)+2)*(2*d:ℕ)) := by
  have all (x y : Path q.R) (_ : y ∈ (start q φ k t v).atPoint x) (i : Fin (2*d)) :
      |samples q φ (k+t) z x i - samples q φ (k+t) z y i| ≤ 2^(J+(v+s+H))*period (v+s+H) := by
    rw [pow_add (2:ℝ) J,mul_assoc,Clock.shift_period le_rfl,Nat.sub_self]
    let w := z (slot d i).2
    have mem (u : Path q.R) : W (stem q (k+t) u) w ∈ I := by
      rw [stem,q.row_path]
      exact row_keeps q p u (k+t) (loc _)
    simpa only [period,tolerance_nat,pow_zero,mul_one] using
      (plane_dist _ _ (slot d i).1).trans (cap _ _ (mem x) (mem y))
  have good (x : Path q.R) (hx : x ∈ T) (y : Path q.R) (hy : y ∈ T)
      (same : y ∈ (start q φ k t v).atPoint x) (i : Fin (2*d)) :
      |samples q φ (k+t) z x i - samples q φ (k+t) z y i| ≤
        2^(J+s+2+(s+H))*period (v+s+H) := by
    have h := extra (band.tap p cap le x hx (loc (slot d i).2))
      (band.tap p cap le y hy (loc (slot d i).2)) (address_near q φ same.1)
    rw [pow_add (2:ℝ) (J+s+2),mul_assoc,Clock.shift_period (show s+H ≤ v+s+H by omega),
      show v+s+H-(s+H)=v by omega]
    exact (plane_dist _ _ (slot d i).1).trans h
  refine (vector_fee q.paths (inspected q φ k t v z _) band.meas all good).trans_eq ?_
  push_cast
  ring

end CutOverlaps.History.Sets.Scan
