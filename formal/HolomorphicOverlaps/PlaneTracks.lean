import HolomorphicOverlaps.PlaneBranch

/-!
# Disk dynamics needed for interpolation

The two scale constants have different roles. The global lower bound
also compares starting points in distinct admissible disks. The upper
bound is needed only within a single disk.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric

variable {S I κ : Type*} {b : κ → κ} {F : κ → PartialEquiv I I}
  {A : Layout κ} {p : ℂ} {D : Set ℂ} {e r η τ c : ℝ}

lemma Layout.Room.gap (h : A.Room p r e) {i j : κ} (hij : i ≠ j) {x y : ℂ}
    (hx : x ∈ A.disk i 0) (hy : y ∈ A.disk j 0) : e ≤ ‖x - y‖ := by
  by_contra! he
  have he' := (norm_nonneg _).trans he.le
  have hxi := A.disk_mono i he' hx
  have hxj : x ∈ A.disk j e := by
    rw [Layout.disk, mem_closedBall]
    have hh : dist y (A.center j) ≤ A.radius j + 0 := mem_closedBall.mp hy
    rw [← dist_eq_norm] at he
    linarith [dist_triangle x y (A.center j)]
  exact disjoint_left.mp (h.apart i j hij) hxi hxj

lemma Layout.thick (A : Layout κ) (i : κ) {x y : ℂ} (hx : x ∈ A.disk i 0)
    (hy : ‖y - x‖ ≤ e) : y ∈ A.disk i e := by
  rw [Layout.disk, mem_closedBall]
  have hh : dist x (A.center i) ≤ A.radius i + 0 := mem_closedBall.mp hx
  rw [← dist_eq_norm] at hy
  linarith [dist_triangle y x (A.center i)]

namespace Arena

def zone (g : Arena S I κ b F) (A : Layout κ) (i : S) := A.disk (g.label i) 0

structure Tracks (g : Arena S I κ b F) (A : Layout κ)
    (G f : S → ℂ → ℂ) (e η τ c : ℝ) : Prop where
  radius : 0 < e
  positive : 0 < c
  small : c < 1 / 4
  error : 0 < τ
  bound : ∀ i, ∀ z ∈ g.zone A i, ‖f i z‖ ≤ η
  image : ∀ {i j}, g.join i j → MapsTo (G j) (g.zone A i) (g.zone A j)
  upper : ∀ {i j}, g.join i j → ∀ x ∈ g.zone A i, ∀ y ∈ g.zone A i,
    ‖G j x - G j y‖ ≤ (1/4) * ‖x - y‖
  lower : ∀ {i k j}, g.join i j → g.join k j → ∀ x ∈ g.zone A i, ∀ y ∈ g.zone A k,
    c * ‖x - y‖ ≤ ‖G j x - G j y‖
  push : ∀ {i j}, g.join i j → ∀ z ∈ g.zone A i,
    ‖f j (G j z)‖ ≤ τ + (1/4) * ‖f i z‖
  pull : ∀ {i j}, g.join i j → ∀ z ∈ g.zone A i,
    c * ‖f i z‖ ≤ τ + ‖f j (G j z)‖

end Arena
end HolomorphicOverlaps
