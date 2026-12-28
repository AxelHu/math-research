module
public import CommutingLifts.CommonGraphsBalance

/-!
# From equality of two scalar tests to the local rigidity constraint
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} [LinearOrder V] {G : Net V}
variable {s t : Finset V} {u v w : V} {k : ℕ}

def NearMoment (G : Net V) (s : Finset V) :=
  ∀ j, 2 ≤ j → (G.width s 2).choose j * G.size s =
    G.freq s (j+3) (2*j+1) + (G.width s 2).choose j * (2 * G.width s 2)

theorem Two.moment {a b : V} (p : G.Two s a b) : G.NearMoment s := by
  intro j hj
  rw [p.width,p.almost hj,p.count,degree,degree]
  have h := priv_count (G.nb s a) (G.nb s b)
  unfold truncate
  split
  · rw [← h,mul_add]
  rename_i hn
  rw [Nat.choose_eq_zero_of_lt (show 0 < j by omega),zero_mul,zero_mul,
    Nat.choose_eq_zero_of_lt (show (G.nb s a ∩ G.nb s b).card < j by omega),zero_mul,
    zero_add]

theorem Rank.first_le (h : G.Rank s 2) (ht : G.TriangleFree s) :
    G.leftOne s ≤ G.rightOne s := by
  rcases h.pair_or_five ht with ⟨a,b,p⟩|⟨a,b,c,d,e,p⟩
  · rcases le_total (G.degree s a) (G.degree s b) with k|k
    · exact p.ordered_start h k
    exact p.symm.ordered_start h k
  exact (p.shortfall h ht).le

theorem Rank.second_le (h : G.Rank s 2) (ht : G.TriangleFree s)
    (hf : G.First s) : G.leftTwo s ≤ G.rightTwo s := by
  obtain ⟨a,b,p⟩ := h.basis_if_tight ht hf
  rcases le_total (G.degree s a) (G.degree s b) with k|k
  · exact (p.ordered_next h k hf).1
  exact (p.symm.ordered_next h k hf).1

theorem Rank.force (h : G.Rank s 2) (ht : G.TriangleFree s)
    (hf : G.First s) (hh : G.Second s) : G.Rigid s := by
  refine ⟨h.basis_if_tight ht hf,?_⟩
  intro a b p
  rcases le_total (G.degree s a) (G.degree s b) with k|k
  · exact (p.ordered_next h k hf).2 hh
  exact ((p.symm.ordered_next h k hf).2 hh).symm

/-- Data needed from the explicit family for the comparison. -/
structure Calibrated (G : Net V) (s : Finset V) : Prop where
  moment : G.NearMoment s
  width : G.Width s 2 (G.width s 2)
  first : G.First s
  second : G.Second s

namespace Two
variable {a b : V}

theorem calibration (p : G.Two s a b) (h : G.First s ∧ G.Second s) :
    G.Calibrated s :=
  ⟨p.moment,(p.basis.width (card_pair p.ne)).read,h.1,h.2⟩

theorem separated (p : G.Two s a b) (ha : G.degree s a = 1)
    (hb : 1 ≤ G.degree s b) (hd : Disjoint (G.nb s a) (G.nb s b)) :
    G.Calibrated s := p.calibration (p.light_tight ha hb hd)

theorem nested (p : G.Two s a b) (ha : 2 ≤ (G.nb s a).card)
    (hd : G.nb s a ⊆ G.nb s b) : G.Calibrated s := by
  have hb := ha.trans (card_le_card hd)
  have he := p.heavy ha hb
  have hr : 2 ≤ (G.nb s a ∩ G.nb s b).card := by rwa [inter_eq_left.mpr hd]
  refine p.calibration ⟨?_,?_⟩
  · rw [First,he.1,he.2,p.width,truncate,ite_eq_left hr,hot,ite_eq_left hr]
  rw [Second,p.residual hr,sdiff_eq_empty_iff_subset.mpr hd]
  simp

end Two

end Net

end CommonGraphs

end
end CommutingLifts
