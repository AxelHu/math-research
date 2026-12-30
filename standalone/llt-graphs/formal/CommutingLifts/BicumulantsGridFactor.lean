module
public import CommutingLifts.BicumulantsPacked

/-!
# The grid determinant and the leading apolar coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Packed

open Matrix
variable {B G R : Type*} [CommRing R] [Fintype B] (D : Packed B G)
  (x y : G → ℕ → R)

open Equiv

def delta := ∏ j, Newton.basis (x (D.tag j)) (D.pos j).1 (D.pos j).1 *
    Newton.basis (y (D.tag j)) (D.pos j).2 (D.pos j).2

theorem triangle_det : (D.triangle x y).det = D.delta x y := by
  rw [det_apply',sum_eq_single_of_mem (Equiv.refl B) (mem_univ _)]
  · simp [triangle,delta]
  · intro σ _ hne
    suffices ∃ j, D.triangle x y (σ j) j = 0 by
      obtain ⟨j,hj⟩ := this
      rw [prod_eq_zero (f := fun i => D.triangle x y (σ i) i) (mem_univ j) hj,mul_zero]
    by_contra! hn
    have hi (j) := D.triangle_support x y (hn j)
    have h1 := (sum_eq_sum_iff_of_le (s := univ)
      (fun j _ => (hi j).2.1)).mp (Equiv.sum_comp σ (fun i => (D.pos i).1))
    have h2 := (sum_eq_sum_iff_of_le (s := univ)
      (fun j _ => (hi j).2.2)).mp (Equiv.sum_comp σ (fun i => (D.pos i).2))
    exact hne (Equiv.ext fun j => D.unique (hi j).1
      (Prod.ext (h1 j (mem_univ _)) (h2 j (mem_univ _))))

theorem raw_det (u : B → G) (e : B → Bi) :
    (D.raw x y u e).det = (D.series x y u e).det * D.delta x y := by
  rw [D.factorization,det_mul,D.triangle_det]

def size (e : B → Bi) := ∑ i, total (e i)

/-- A signed coefficient in the alternant in the label variables. -/
def trace (u : B → G) (e : B → Bi) : ℤ :=
  ∑ σ : Perm B, if ∀ i, u (σ i) = D.tag i ∧ e (σ i) = D.pos i
    then (Perm.sign σ : ℤ) else 0

theorem saturated {e : B → Bi} (h : size e ≤ size D.pos) (σ : Perm B)
    (hs : ∀ i, D.pos i ≤ e (σ i)) (i) : e (σ i) = D.pos i := by
  have ht (j) : total (D.pos j) ≤ total (e (σ j)) :=
    Nat.add_le_add (hs j).1 (hs j).2
  have he : (∑ j, total (D.pos j)) = ∑ j, total (e (σ j)) :=
    le_antisymm (sum_le_sum fun j _ => ht j)
      ((Equiv.sum_comp σ (fun j => total (e j))).le.trans h)
  have hx := (sum_eq_sum_iff_of_le (fun j _ => ht j)).mp he i (mem_univ _)
  have hl := (hs i).1
  have hr := (hs i).2
  unfold total at hx
  exact Prod.ext (by omega) (by omega)

theorem trace_zero (u : B → G) (e : B → Bi) (h : size e < size D.pos) :
    D.trace u e = 0 := by
  refine sum_eq_zero fun σ _ => ?_
  split
  · rename_i h'
    have he : (∑ i, total (e (σ i))) = ∑ i, total (D.pos i) :=
      sum_congr rfl fun i _ => congrArg total (h' i).2
    exact False.elim (h.ne ((Equiv.sum_comp σ (fun i => total (e i))).symm.trans he))
  · rfl

theorem leading (u : B → G) (e : B → Bi) (h : size e ≤ size D.pos) :
    (D.series x y u e).det = (D.trace u e : R) := by
  rw [det_apply',trace,Int.cast_sum]
  refine sum_congr rfl fun σ _ => ?_
  split
  · rename_i ht
    have ha (i) (_ : i ∈ univ) : D.series x y u e (σ i) i = 1 := by
      rw [series,of_apply,ite_eq_left (ht i).1,(ht i).2]
      simp
    rw [prod_eq_one ha,mul_one]
  · rename_i hn
    have hz : ∃ i, D.series x y u e (σ i) i = 0 := by
      by_contra! h'
      have hh (i) := D.series_support x y (h' i)
      exact hn (fun i => ⟨(hh i).1,D.saturated h σ (fun k => (hh k).2) i⟩)
    obtain ⟨i,hi⟩ := hz
    rw [prod_eq_zero (f := fun k => D.series x y u e (σ k) k) (mem_univ i) hi,mul_zero,Int.cast_zero]

end Packed

end Bicumulants

end
end CommutingLifts
