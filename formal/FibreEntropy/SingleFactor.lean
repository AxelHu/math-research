import FibreEntropy.AxisBarrier
import FibreEntropy.StripHeat
import FibreEntropy.Clearing

/-!
# Reading one factor on its own two strips
-/

open TwoStrips Polynomial Real
open scoped Polynomial

namespace FibreEntropy
noncomputable section

variable {a L m D : ℕ} {U V : ℤ} {p g : ℤ[X]} {Y : GridValues} {x T W : ℝ}

def pairOfStrips (L m : ℕ) : Sites :=
  both (rect (5*m+6) (L+(5*m+6)))

@[simp] theorem mem_pair {i j : ℕ} :
    (i,j) ∈ pairOfStrips L m ↔
      (i < 5*m+6 ∧ j < L+(5*m+6)) ∨ (j < 5*m+6 ∧ i < L+(5*m+6)) := by
  unfold pairOfStrips both
  rw [Finset.mem_union, mem_rect]
  have he : (i,j) ∈ (rect (5*m+6) (L+(5*m+6))).image Prod.swap ↔
      (j,i) ∈ rect (5*m+6) (L+(5*m+6)) := by
    constructor
    · intro hm
      obtain ⟨p,hp,h⟩ := Finset.mem_image.mp hm
      have h' : p = (j,i) := by simpa using congrArg Prod.swap h
      exact h' ▸ hp
    · intro hm
      exact Finset.mem_image.mpr ⟨(j,i),hm,rfl⟩
  rw [he, mem_rect]

theorem pair_triangle
    (hs : ∀ q ∈ pairOfStrips L m, Sound a Y q.1 q.2)
    (hdeg : g.natDegree ≤ m)
    {i j : ℕ} (hij : (i < L ∧ j = 0) ∨ (i = 0 ∧ j < L) ∨ i+j < 2*m) :
    InTriangle (Sound a Y) i j (2*m+g.natDegree) := by
  intro u v huv
  exact hs (i+u,j+v) (mem_pair.mpr (by omega))

theorem pair_degrees (ha : 2 ≤ a) (hp : p ≠ 0) (hg : g ≠ 0)
    (hW : W = weight a p + weight a g) (hm : m = iterations (scale a) W) :
    p.natDegree ≤ m ∧ g.natDegree ≤ m := by
  have hA : 0 < scale a := by linarith [scale_ge_one ha]
  have h : 100*W ≤ (m : ℝ)*scale a := by
    rw [hm]
    exact (div_le_iff₀ hA).mp (Nat.le_ceil _)
  have hp₀ := cost_nonneg ha hp
  have hg₀ := cost_nonneg ha hg
  have hp' : (p.natDegree : ℝ) ≤ m := by
    apply le_of_mul_le_mul_right _ hA
    linarith [degree_cost a hp]
  have hg' : (g.natDegree : ℝ) ≤ m := by
    apply le_of_mul_le_mul_right _ hA
    linarith [degree_cost a hg]
  exact_mod_cast And.intro hp' hg'

theorem kill_projection (ha : 2 ≤ a) (hT : 1 ≤ T) (hD : 0 < D)
    (hUV : (a : ℤ)*U = 1+V)
    (hp : Irreducible p) (hg : g ≠ 0)
    (hzero : p.eval 0 ≠ 0) (hone : a = 2 → p.eval 1 ≠ 0)
    (hW : W = weight a p + weight a g) (hsmall : W ≤ 8*scale a*T)
    (hL : L = axisLength T (log D / weight a p)) (hm : m = iterations (scale a) W)
    (hdiv : (D : ℤ) ∣ p.eval U)
    (hl : Lifts U V x Y)
    (hd : IntegralReal ((D : ℝ) *
      (((g.eval U : ℤ) : ℝ) * ((liftMultiplier a U : ℝ)^m*x))))
    (hs : ∀ q ∈ pairOfStrips L m, Sound a Y q.1 q.2) :
    IntegralReal (((g.eval U : ℤ) : ℝ) * ((liftMultiplier a U : ℝ)^m*x)) := by
  obtain ⟨hr, hdeg⟩ := pair_degrees ha hp.ne_zero hg hW hm
  have hw : weight a p ≤ 8*scale a*T := by linarith [cost_nonneg ha hg]
  have hlo := (factor_cost ha hp U).1
  apply projected_residue ha hT hD hUV hp hzero hone hw hL
    (project_lifts (hl.filtered a m) g) hd (int_multiple hd hdiv)
  · intro i hi
    exact project_small ha hg hlo hW hm (pair_triangle hs hdeg (by omega))
  · intro j hj
    exact project_small ha hg hlo hW hm (pair_triangle hs hdeg (by omega))
  · intro i j hij
    exact project_heat (pair_triangle hs hdeg (by omega))

end
end FibreEntropy
