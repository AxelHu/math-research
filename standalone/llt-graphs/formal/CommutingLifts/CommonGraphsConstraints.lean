module
public import CommutingLifts.CommonGraphsReference
public import CommutingLifts.CommonGraphsCoefficients
public import CommutingLifts.CommonGraphsTypes

/-!
# Every present graph in a three-cell second row obeys the deletion constraints
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable {n k : ℕ}

theorem Bag.positive_hit (P : Bag V R) (f : Stat V) (i : P.I) :
    0 < P.mass (fun G => hit (f G) (f (P.graph i))) := by
  let g := fun j => P.weight j * (hit (f (P.graph j)) (f (P.graph i)) : R)
  have hi : 0 < g i := by simpa [g,hit] using P.pos i
  exact lt_of_lt_of_le hi (single_le_sum (s:=univ) (f:=g)
    (fun j _ => mul_nonneg (P.pos j).le (Nat.cast_nonneg _)) (mem_univ i))

theorem Full.nonzero {P : Bag (Fin n) R} (h : Full P k) (i : P.I) (c : Labels n) :
    (profile (complete n) k c).coeff ((P.graph i).observe c) ≠ 0 := by
  have a := P.positive_hit (fun G => G.observe c) i
  rw [h.coeff] at a
  intro e
  rw [e,Int.cast_zero] at a
  exact lt_irrefl _ a

theorem Full.rank {P : Bag (Fin n) R} (h : Full P k) (hn : 2*k ≤ n) (i : P.I) :
    (P.graph i).Rank univ k := by
  induction k generalizing n with
  | zero =>
    have hnz := h.nonzero i (one n)
    rw [observe_one,profile,Cuts.at_zero,ite_eq_left rfl,sub_zero,coeff_one] at hnz
    rw [Rank,← size_zero]
    split at hnz <;> simp_all
  | succ k ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [Rank]
    constructor
    · have hnz := h.nonzero i (one _)
      rw [observe_one] at hnz
      by_contra! ht
      exact hnz (by rw [(size_zero _ _).mpr ht]; exact Block.no_constant (by omega))
    have aux {x y} (l : x < y) (e : (P.graph i).Adj x y) :
        (P.graph i).Rank (drop univ x y) k := by
      obtain ⟨σ,hσ,hx,hy⟩ := extraction l
      let j : (P.kept σ).I := ⟨i,by rw [hx,hy]; exact e⟩
      have hr : ((P.graph i).pull (others σ)).Rank univ k :=
        ih (h.after hσ) (by omega) j
      have ht := hr.forward (others_inj σ)
      rwa [others_image,hx,hy] at ht
    intro x y e
    rcases lt_or_gt_of_ne e.ne with l|l
    · exact aux l e.edge
    rw [drop_symm]
    exact aux l e.symm.edge

theorem triangle_size [LinearOrder V] {G : Net V} {x y z : V}
    (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z x) : G.size {x,y,z} = 3 := by
  have h := G.degree_sum {x,y,z}
  have xy := G.ne a
  have yz := G.ne b
  have xz := (G.ne c).symm
  simp [degree,nb,xy,yz,xz,filter_insert,filter_singleton,a,b,c,G.flip a,G.flip b,G.flip c,G.irrefl] at h
  omega

theorem Full.triangle {P : Bag (Fin n) R} (h : Full P (k+1)) (hk : k+1 ≤ 3) (i : P.I) :
    (P.graph i).TriangleFree univ := by
  intro x y z a b c
  have hz := h.nonzero i (keep {x,y,z})
  rw [observe_keep,triangle_size a.edge b.edge c.edge] at hz
  exact hz (Block.triple (by simp [a.ne,b.ne,c.ne.symm]) hk)

theorem Full.local_rigidity {P : Bag (Fin n) R} (h : Full P 2) (hn : 4 ≤ n) (i : P.I) :
    (P.graph i).Rigid univ := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  let E := Cuts.Endpoints.lastThree (n:=m+2) (by omega)
  exact (h.twin (E.full (R:=R))).rigidity (h.rank hn)
    (h.triangle (k:=1) (by decide)) E.calibrated i

theorem Full.deck {P : Bag (Fin n) R} (h : Full P 3) (hn : 6 ≤ n) (i : P.I) :
    (P.graph i).Deck univ := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  refine ⟨h.rank hn i,h.triangle (k:=2) le_rfl i,?_⟩
  have aux {x y} (l : x < y) (e : (P.graph i).Adj x y) :
      (P.graph i).Rigid (drop univ x y) := by
    obtain ⟨σ,hσ,hx,hy⟩ := extraction l
    let j : (P.kept σ).I := ⟨i,by rw [hx,hy]; exact e⟩
    have hr : ((P.graph i).pull (others σ)).Rigid univ :=
      (h.after (k:=2) hσ).local_rigidity (by omega) j
    have ht := hr.forward (others_inj σ)
    rwa [others_image,hx,hy] at ht
  intro x y e
  rcases lt_or_gt_of_ne e.ne with l|l
  · exact aux l e.edge
  rw [drop_symm]
  exact aux l e.symm.edge

end Net

end CommonGraphs

end
end CommutingLifts
