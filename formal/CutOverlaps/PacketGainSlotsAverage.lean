import CutOverlaps.PacketGainSlotsKeep

/-! A guard witness is allowed to depend on all of the templates.
Thus the costly probability estimate need only be proved after
fixing them, with the inserted words as the only randomness. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace SlotLaw
open CollisionSum
open scoped Classical

variable {D U A X Y V : Type*} [Fintype D] [Fintype U] [Fintype A]
    (e : D × U ≃ A) {p : D → ℝ} {q : U → ℝ} {P : A → ℝ}
    {z : A → Row X k → Y} {v : X → V} {b : ℝ} {x y : Row X k}

theorem average_guards (w : ∀ d u, P (e (d,u)) = p d * q u)
    (nonneg : ∀ d, 0 ≤ p d) (total : ∑ d, p d = 1)
    (each : ∀ d, guardWitness q (fun u => z (e (d,u))) v b x y) :
    guardWitness P z v b x y := by
  choose active force bound using each
  let now := fun j a => active (e.symm a).1 j (e.symm a).2
  refine ⟨now,?_,?_⟩
  · intro a
    obtain ⟨⟨d,u⟩,rfl⟩ := e.surjective a
    simpa only [now,Equiv.symm_apply_apply] using force d u
  intro S
  unfold CollisionSum.prob
  rw [← e.sum_comp,Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (g := fun d => p d * (b^(2*S.card))) ?_).trans ?_
  · intro d _
    have h := mul_le_mul_of_nonneg_left (bound d S) (nonneg d)
    unfold CollisionSum.prob at h
    rw [Finset.mul_sum] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) h
    by_cases he : z (e (d,u)) y = z (e (d,u)) x ∧ ∀ j ∈ S, active d j u
    · simp only [now,Equiv.symm_apply_apply,w,mul_assoc,if_pos he]
    simp only [now,Equiv.symm_apply_apply,w,mul_assoc,if_neg he]
  rw [← Finset.sum_mul,total,one_mul]

def inRows (k : ℕ) : Row D k × Row U k ≃ Row A k where
  toFun z i := e (z.1 i,z.2 i)
  invFun v := (fun i => (e.symm (v i)).1,fun i => (e.symm (v i)).2)
  left_inv := by intro z; simp
  right_inv := by intro v; simp

theorem row_guards {z : Row A k → Row X k → Y}
    (w : ∀ d u, P (e (d,u)) = p d * q u)
    (nonneg : ∀ d, 0 ≤ p d) (total : ∑ d, p d = 1)
    (each : ∀ d : Row D k, guardWitness (wordLaw q k)
      (fun u => z (fun i => e (d i,u i))) v b x y) :
    guardWitness (wordLaw P k) z v b x y := by
  have all (d : Row D k) (u : Row U k) :
      wordLaw P k (inRows e k (d,u)) = wordLaw p k d * wordLaw q k u := by
    change (∏ i, P (e (d i,u i))) = _
    simp only [w,Finset.prod_mul_distrib,wordLaw]
  exact average_guards (inRows e k) all (fun d => Finset.prod_nonneg (fun _ _ => nonneg _))
    (wordLaw_total total k) each

end SlotLaw
end DistinctPressure.PacketGain
