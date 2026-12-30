module
public import CommutingLifts.Incidence

/-!
# Conservation and the cut argument
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix Tensor

namespace Network

variable {E V I K : Type*} [Field K] [Fintype I]

variable [Fintype E] [DecidableEq V]

lemma boundary (s t : E → V) (A : V → Matrix I I K) (Z : E → Matrix I I K) (v : V) :
    bracket (A v) (push s (incident t A Z) v) =
      push s (fun i => flow (A (s i)) (A (t i)) (Z i)) v := by
  unfold push
  rw [bracket,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · subst v
    rfl
  · simp

lemma conserve {s t : E → V} {A : V → Matrix I I K} {Z : E → Matrix I I K}
    (h : Compatible s t A) (v : V) (hb : balance s t A Z v = 0) :
    let H := fun i => flow (A (s i)) (A (t i)) (Z i)
    push s H v + push t H v = 0 := by
  have he : (fun i => flow (A (s i)) (A (t i)) (Z i)) =
      (fun i => flow (A (t i)) (A (s i)) (Z i)) := funext fun i => flow_flip (h i) _
  dsimp only
  rw [← boundary,he,← boundary]
  have hm := congrArg (bracket (A v)) hb
  simp only [balance,bracket,mul_add,add_mul,mul_zero,zero_mul,add_zero] at hm
  exact (add_add_add_comm _ _ _ _).trans hm

variable [Fintype V] [CharP K 2]

omit [Fintype I] in
/-- A matrix-valued circulation vanishes on every cut edge. -/
theorem cut_edge {s t : E → V} {H : E → Matrix I I K}
    (h : ∀ v, push s H v + push t H v = 0) {i : E} {S : Set V}
    (hs : s i ∈ S) (ht : t i ∉ S) (hc : ∀ j, j ≠ i → (s j ∈ S ↔ t j ∈ S)) :
    H i = 0 := by
  classical
  let U := Finset.univ.filter (· ∈ S)
  have hp (r : E → V) : ∑ v ∈ U, push r H v = ∑ j, if r j ∈ S then H j else 0 := by
    rw [show (∑ v ∈ U, push r H v) = ∑ j, ∑ v ∈ U, if r j = v then H j else 0
        from Finset.sum_comm]
    simp [Finset.sum_ite_eq,U]
  have hx : ∑ v ∈ U, (push s H v + push t H v) = 0 := by simp only [h,Finset.sum_const_zero]
  rw [Finset.sum_add_distrib,hp,hp,← Finset.sum_add_distrib,Finset.sum_eq_single i] at hx
  · simpa [hs,ht] using hx
  · intro j _ hj
    simp only [hc j hj,matrix_twice]
  · simp

theorem cuts_flow {s t : E → V} (hc : Cuts s t) {A : V → Matrix I I K}
    (h : Compatible s t A) {Z : E → Matrix I I K} (hb : ∀ v, balance s t A Z v = 0) (i : E) :
    flow (A (s i)) (A (t i)) (Z i) = 0 := by
  obtain ⟨S,hs,ht,hc'⟩ := hc i
  exact cut_edge (fun v => conserve h v (hb v)) hs ht hc'

end Network

end
end CommutingLifts
