import CutOverlaps.PlaceSelectMidRecord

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
namespace Cut
variable (f : Cut q a κ ρ γ ν) (p : Normal F K D I V i r)

def truePick (w : Path q.R) := f.target (w 0)

def bring (y : Y) (w : Path q.R) :=
  run (Locate.join a.word (f.short y) (f.truePick w))
    (run (f.door (f.joint p w).1) (f.seed (f.joint p w).2))

theorem inside (y : Y) (w : Path q.R) : f.bring p y w ∈ I :=
  Layout.keep p _ (Layout.keep p _ (f.seed_mem p _))

theorem predict (w : Path q.R) {y : Y} (hy : f.shown (w 0) = y) :
    run (f.front y) (f.bring p y w) = q.point φ w := by
  subst y
  have base : run (q.word (w 0)) (q.point φ (shift 1 w)) = q.point φ w := by
    have eq := q.split p 1 w
    simpa [Pack.row,List.ofFn_succ,block] using eq
  rw [f.spelling] at base
  simp only [bring,Locate.join,Shield.app] at base ⊢
  exact base

theorem visible {x y : Path q.R}
    (agree : f.shown (x 0) = f.shown (y 0))
    (same : y ∈ (q.location p v).atPoint x)
    (cost : ∀ a ∈ I, ∀ b ∈ I, dist a b ≤ (2:ℝ)^o *
      dist (run (f.front (f.shown (x 0))) a) (run (f.front (f.shown (x 0))) b)) :
    dist (f.bring p (f.shown (x 0)) x) (f.bring p (f.shown (x 0)) y) < Locate.error v o := by
  refine lt_of_le_of_lt (cost _ (f.inside p _ _) _ (f.inside p _ _)) ?_
  rw [f.predict p x rfl, f.predict p y agree.symm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (q.location_dist p same) (by positivity)) ?_
  rw [Locate.error,pow_add,←mul_assoc]
  apply mul_lt_mul_of_pos_right _ (period_pos _)
  exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)

end Cut

variable {d : Disks.Ground F K D I V i r}

theorem inverse (d : Disks.Ground F K D I V i r) {U : List A}
    (budget : d.P*U.length+n ≤ o) (big : d.data.maximum ≤ (2:ℝ)^n) :
    ∀ x ∈ I, ∀ y ∈ I, dist x y ≤ (2:ℝ)^o * dist (run U x) (run U y) := by
  intro x hx y hy
  have le := (d.lipschitz U (d.base.sys.sub hy) (d.base.sys.sub hx)).2
  have pos := d.slope U (d.base.sys.sub hy)
  calc
    _ = (2:ℝ)^(d.P*U.length)*(period (d.P*U.length)*dist x y) := by
      rw [←mul_assoc,Locate.multiply,one_mul]
    _ ≤ (2:ℝ)^(d.P*U.length)*(d.data.maximum*dist (run U x) (run U y)) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right pos.1 dist_nonneg).trans le) (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      exact (mul_le_mul_of_nonneg_left big (by positivity)).trans
        (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) budget)

end Mid

end CutOverlaps.History.Sets
