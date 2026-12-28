module
public import CommutingLifts.CollisionsRectTrail

/-!
# The matrix product enumerates all horizontal-strip walks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


variable (u v : Shape b c)

theorem sum_empty (x : Fin 0 → R) :
    walk b c x u v = ∑ p : Trail 0 u v, emission x p := by
  rw [no_steps,Matrix.one_apply]
  by_cases h : u = v
  · subst v
    let p : Trail 0 u u := ⟨fun _ => u,rfl,rfl,fun i => Fin.elim0 i⟩
    have he (q : Trail 0 u u) : q = p := by
      apply Subtype.ext
      funext i
      rw [show i = 0 by apply Fin.ext; simp]
      exact q.property.1
    rw [ite_eq_left rfl,sum_eq_single_of_mem p (mem_univ _)
      (fun _ _ hq => (hq (he _)).elim)]
    simp [emission]
  have : IsEmpty (Trail 0 u v) := ⟨fun p => h (p.property.1.symm.trans p.property.2.1)⟩
  rw [ite_eq_right h,Fintype.sum_empty]

theorem walk_sum (x : Fin n → R) :
    walk b c x u v = ∑ p : Trail n u v, emission x p := by
  induction n generalizing v with
  | zero => exact sum_empty u v x
  | succ n ih =>
    rw [← Equiv.sum_comp (unroll n u v) (emission x),Fintype.sum_sigma,snoc,Matrix.mul_apply]
    let z := x (Fin.last n)
    let y := x ∘ Fin.castSucc
    have he : (∑ i, walk b c y u i * strip b c z i v) =
        ∑ i : {w // Step w v}, walk b c y u i.val * z^(area v - area i.val) := by
      simp only [strip,Matrix.of_apply,mul_ite,mul_zero,← sum_filter]
      exact sum_subtype _ (fun _ => mem_filter.trans (and_iff_right (mem_univ _))) _
    rw [he]
    apply sum_congr rfl
    intro w _
    rw [ih,Finset.sum_mul]
    exact sum_congr rfl fun p _ => (last_weight x p w.property).symm

end Rect

end Collisions

end
end CommutingLifts
