module
public import CommutingLifts.CommonGraphsLocal
public import CommutingLifts.CommonGraphsMoments

/-!
# Binomial inversion identifies the relevant linear statistics
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable [LinearOrder V] {s : Finset V} {P Q : Bag V R}

theorem freq_sum (G : Net V) (s : Finset V) (a b : ℕ) :
    G.freq s a b = ∑ U ∈ s.powersetCard a, hit (G.size U) b := by
  simp only [freq,blocks,hit,sum_boole,Nat.cast_id]

structure Twin (P Q : Bag V R) (s : Finset V) : Prop where
  one : P.Same Q (fun _ => 1)
  edge : P.Same Q (fun G => G.size s)
  partners : P.Same Q (fun G => G.partners s)
  block : ∀ U, U ⊆ s → ∀ j, P.Same Q (fun G => hit (G.size U) j)

namespace Twin
variable (h : Twin P Q s)
include h

theorem count (a b : ℕ) : P.Same Q (fun G => G.freq s a b) := by
  have he := Bag.same_total (s.powersetCard a)
    (fun U G => hit (G.size U) b) (fun U hu =>
      h.block U (mem_powersetCard.mp hu).1 b)
  exact he.transport (fun i => (freq_sum _ _ _ _).symm)
    (fun i => (freq_sum _ _ _ _).symm)

theorem removed (j : ℕ) : P.Same Q (fun G => G.removed s j) := by
  have he := Bag.same_total s (fun x G => hit (G.size (s.erase x)) j)
    (fun x _ => h.block _ (erase_subset _ _) j)
  exact he.transport (fun i => (sum_removed _ _ _).symm)
    (fun i => (sum_removed _ _ _).symm)

variable (p : ∀ i, (P.graph i).Width s 2 ((P.graph i).width s 2))
  (q : ∀ i, (Q.graph i).Width s 2 ((Q.graph i).width s 2))

include p q

theorem width_function (F : ℕ → ℕ) (hF : ∀ j, j < 2 → F j = 0) :
    P.Same Q (fun G => F (G.width s 2)) := by
  have hu : ∀ j, 2 ≤ j → P.Same Q (Bag.moment (fun G => G.width s 2) (fun _ => 1) j) := by
    intro j hj
    exact (h.count (2+j) (2*j)).transport
      (fun i => by simp only [Bag.moment,mul_one];exact (p i).2.2 j hj)
      (fun i => by simp only [Bag.moment,mul_one];exact (q i).2.2 j hj)
  have he := Bag.use_moments (n:=s.card) (fun i => (p i).1) (fun i => (q i).1) hu F hF
  simpa only [mul_one] using he

theorem width_size (hp : ∀ i, (P.graph i).NearMoment s)
    (hq : ∀ i, (Q.graph i).NearMoment s)
    (F : ℕ → ℕ) (hF : ∀ j, j < 2 → F j = 0) :
    P.Same Q (fun G => F (G.width s 2) * G.size s) := by
  have hu : ∀ j, 2 ≤ j → P.Same Q
      (Bag.moment (fun G => G.width s 2) (fun G => G.size s) j) := by
    intro j hj
    have ht := h.width_function p q (fun r => r.choose j * (2*r))
      (fun r hr => by simp [Nat.choose_eq_zero_of_lt (show r < j by omega)])
    exact ((h.count (j+3) (2*j+1)).plus ht).transport
      (fun i => (hp i j hj).symm) (fun i => (hq i j hj).symm)
  exact Bag.use_moments (n:=s.card) (fun i => (p i).1) (fun i => (q i).1) hu F hF

theorem heights :
    P.Same Q (fun G => hot 2 (G.width s 2)) :=
  h.width_function p q (hot 2) (fun _ e => ite_eq_right (not_le_of_gt e))

theorem costs :
    P.Same Q (fun G => G.leftOne s) ∧ P.Same Q (fun G => G.rightOne s) :=
  ⟨(h.removed 1).plus (h.heights p q),h.one.plus ((h.block s (Subset.refl _) 2).scale 3)⟩

end Twin

end Net

end CommonGraphs

end
end CommutingLifts
