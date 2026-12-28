module
public import CommutingLifts.CommonGraphsTwin

/-!
# Local rigidity forced by the unweighted and edge-weighted width distributions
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

theorem Width.truncate_eq {G : Net V} {k r : ℕ} (p : G.Width s k r) : truncate k r = r := by
  rw [truncate]
  split
  · rfl
  rcases p.2.1 with h|h
  · exact h.symm
  contradiction

namespace Twin

theorem costs_two (h : Twin P Q s)
    (p : ∀ i, (P.graph i).Width s 2 ((P.graph i).width s 2))
    (q : ∀ i, (Q.graph i).Width s 2 ((Q.graph i).width s 2))
    (hp : ∀ i, (P.graph i).NearMoment s)
    (hq : ∀ i, (Q.graph i).NearMoment s) :
    P.Same Q (fun G => G.leftTwo s) ∧ P.Same Q (fun G => G.rightTwo s) := by
  have tr (j : ℕ) (hj : j<2) : truncate 2 j = 0 := ite_eq_right (not_le_of_gt hj)
  have sf (f : ℕ → ℕ) (hf : f 0 = 0) : P.Same Q (fun g => f (g.width s 2)) :=
    (h.width_function p q (fun r => f (truncate 2 r)) (fun j e => by rw [tr j e,hf])).transport
      (fun i => by rw [(p i).truncate_eq]) (fun i => by rw [(q i).truncate_eq])
  have se (f : ℕ → ℕ) (hf : f 0 = 0) :
      P.Same Q (fun g => f (g.width s 2) * g.size s) :=
    (h.width_size p q hp hq (fun r => f (truncate 2 r))
      (fun j e => by rw [tr j e,hf])).transport
      (fun i => by rw [(p i).truncate_eq]) (fun i => by rw [(q i).truncate_eq])
  have two : P.Same Q (fun _ => 2) := by simpa using h.one.scale 2
  constructor
  · exact ((h.edge.scale 2).plus ((h.heights p q).scale 2)).plus (se (fun r => 2*r) rfl)
  exact (((h.partners.plus two).plus (sf (fun r => 2*r) rfl)).plus
    (sf (fun r => 2*r*r) rfl)).plus (se (fun r => 2*hot 2 r) rfl)

/-- Only the single-block histograms, total mass, mean edge count and
mean number of ordered two-edge matchings have to agree. -/
theorem rigidity (h : Twin P Q s)
    (hr : ∀ i, (P.graph i).Rank s 2)
    (ht : ∀ i, (P.graph i).TriangleFree s)
    (hc : ∀ i, (Q.graph i).Calibrated s) :
    ∀ i, (P.graph i).Rigid s := by
  have p := fun i => (hr i).width_two (ht i)
  have q := fun i => (hc i).width
  obtain ⟨ha,hb⟩ := h.costs p q
  have hf : ∀ i, (P.graph i).First s := ha.lock hb (fun i => (hr i).first_le (ht i))
    (fun i => (hc i).first)
  have hp (i) : (P.graph i).NearMoment s := by
    obtain ⟨a,b,z⟩ := (hr i).basis_if_tight (ht i) (hf i)
    exact z.moment
  obtain ⟨ha',hb'⟩ := h.costs_two p q hp (fun i => (hc i).moment)
  have hw : ∀ i, (P.graph i).Second s := ha'.lock hb'
    (fun i => (hr i).second_le (ht i) (hf i)) (fun i => (hc i).second)
  exact fun i => (hr i).force (ht i) (hf i) (hw i)

end Twin

end Net

end CommonGraphs

end
end CommutingLifts
