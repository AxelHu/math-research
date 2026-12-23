import Mathlib.Analysis.RCLike.Basic
import CutOverlaps.HistoryDirectMarker

/-! Scalar extension of #246, DirectTangent. -/

noncomputable section

open Set

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜]

variable {K : Set 𝕜} {I J : Type*} [Fintype J]

private def increment (a : I → MarkerChart K) (d : J → ℕ)
    (x : 𝕜) (u : I × J → 𝕜) (i : I) : 𝕜 :=
  ∑ j, u (i,j) * ((a i).C x ^ d j / deriv (a i).C x)

/-- At the identity, the inner variation is transported unchanged and
the new increment is exactly the polynomial pullback. -/
private theorem markerProduct_line (a : I → MarkerChart K) (d : J → ℕ)
    (u : I × J → 𝕜) (l : List I) {x : 𝕜} (hx : x ∈ K) :
    HasDerivAt (fun t : 𝕜 => markerProduct a d l (x, t • u))
      (l.map (increment a d x u)).sum 0 := by
  induction l with
  | nil => exact hasDerivAt_const 0 x
  | cons i l ih =>
    let f := fun t : 𝕜 => markerProduct a d l (x, t • u)
    let y := (a i).C ∘ f
    let b := (l.map (increment a d x u)).sum
    have hf : f 0 = x := by simp [f, markerProduct_zero a d l hx]
    have hy : y 0 = (a i).C x := congrArg (a i).C hf
    have hd : HasDerivAt (a i).C (deriv (a i).C x) (f 0) := by
      rw [hf]
      exact ((a i).analytic x hx).differentiableAt.hasDerivAt
    have dy : HasDerivAt y (deriv (a i).C x * b) 0 := hd.comp 0 ih
    let g := fun t : 𝕜 => ∑ j, (t * u (i,j)) * y t ^ d j
    let c := ∑ j, u (i,j) * (a i).C x ^ d j
    have dg : HasDerivAt g c 0 := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa [hy] using (((hasDerivAt_id' (0 : 𝕜)).mul_const (u (i,j))).mul (dy.pow (d j)))
    have di : HasDerivAt (a i).L (deriv (a i).L ((a i).C x)) ((y + g) 0) := by
      simp only [Pi.add_apply, g, zero_mul, Finset.sum_const_zero, add_zero, hy]
      exact ((a i).invAnalytic x hx).differentiableAt.hasDerivAt
    have he : deriv (a i).L ((a i).C x) * (deriv (a i).C x * b + c) =
        increment a d x u i + b := by
      have h := (a i).deriv_mul hx
      rw [mul_add, ← mul_assoc, h, one_mul, add_comm]
      congr 1
      unfold c increment
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eq_inv_of_mul_eq_one_left h, div_eq_mul_inv, mul_comm, mul_assoc]
    simpa only [he, List.map_cons, List.sum_cons] using di.comp 0 (dy.add dg)

variable [Fintype I]

/-- Differential of the actual nonlinear product of conjugated polynomials.
The ordering of the factors can be arbitrary, with each chart used once. -/
theorem markerProduct_direction (a : I → MarkerChart K) (d : J → ℕ)
    (u : I × J → 𝕜) (l : List I) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    {x : 𝕜} (hx : x ∈ K) :
    direction (0, u) (markerProduct a d l) (x, 0) =
      ∑ z : I × J, u z * ((a z.1).C x ^ d z.2 / deriv (a z.1).C x) := by
  classical
  have ht : HasDerivAt (fun t : 𝕜 => (x, t • u)) (0, u) 0 := by
    simpa using (hasDerivAt_const (0 : 𝕜) x).prodMk ((hasDerivAt_id' (0 : 𝕜)).smul_const u)
  have ha : AnalyticAt 𝕜 (markerProduct a d l) (x, (0 : 𝕜) • u) := by
    rw [zero_smul]
    exact markerProduct_analytic a d l hx
  have he := (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ht).unique
    (markerProduct_line a d u l hx)
  have hu : l.toFinset = Finset.univ := by ext i; simp [hall]
  rw [zero_smul, ← List.sum_toFinset _ hl, hu] at he
  rw [Fintype.sum_prod_type]
  exact he

end CutOverlaps.History.Direct
