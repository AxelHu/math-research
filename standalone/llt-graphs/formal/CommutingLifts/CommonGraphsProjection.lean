module
public import CommutingLifts.CommonGraphsRigid
public import CommutingLifts.CommonGraphsRename

/-!
# Positive measures on simple graphs with a prescribed binary profile
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

open scoped Classical
variable {n k : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Only distinct endpoints and the upper triangular entries are used. -/
def Multi.net (H : Multi n) : Net (Fin n) where
  Adj x y := x ≠ y ∧ edgeValue H.edge x y = 1
  flip := fun {x y} h => ⟨h.1.symm,(edge_symm H.edge y x).trans h.2⟩
  ne := fun h => h.1

namespace Net

def entries (G : Net (Fin n)) (x y : Fin n) : ℕ := if G.Adj x y then 1 else 0
def observe (G : Net (Fin n)) (c : Labels n) := internal c G.entries

theorem entries_comm (G : Net (Fin n)) (x y : Fin n) : G.entries x y = G.entries y x := by
  rw [entries,entries,G.swap]

theorem entries_edge (G : Net (Fin n)) (x y : Fin n) :
    edgeValue G.entries x y = G.entries x y := by
  rcases le_total x y with e|e
  · rw [edgeValue,min_eq_left e,max_eq_right e]
  rw [edgeValue,min_eq_right e,max_eq_left e,entries_comm]

def Full (P : Bag (Fin n) R) (k : ℕ) : Prop :=
  ∀ c : Labels n, (profile (complete n) k c).map (Int.castRingHom R) =
    ∑ i : P.I, C (P.weight i) * X ^ (P.graph i).observe c

def keep (U : Finset (Fin n)) : Labels n := fun i => if i ∈ U then 0 else i.val+1

theorem keep_eq {U : Finset (Fin n)} {x y : Fin n} (h : x < y) :
    keep U x = keep U y ↔ x ∈ U ∧ y ∈ U := by
  unfold keep
  split_ifs <;> simp_all
  omega

theorem observe_keep (G : Net (Fin n)) (U : Finset (Fin n)) :
    G.observe (keep U) = G.size U := by
  unfold observe internal size tally
  have he (f : Fin n → ℕ) : ∑ i ∈ U, f i = ∑ i, if i ∈ U then f i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx,he]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : x < y
    · simp only [keep_eq h,hx,h,true_and,entries]
    simp [h]
  refine (sum_eq_zero ?_).trans (ite_eq_right hx).symm
  intro y _
  by_cases h : x < y
  · simp [h,keep_eq h,hx]
  simp [h]

theorem observe_one (G : Net (Fin n)) : G.observe (one n) = G.size univ := by
  rw [show one n = keep univ by funext x;simp [one,keep],observe_keep]

theorem observe_sep (G : Net (Fin n)) : G.observe (discrete n) = 0 := by
  have h := discrete_score (Multi.mk 0 G.entries)
  rw [Multi.score,zero_add] at h
  exact h

variable {P : Bag (Fin n) R}

theorem Full.coeff (h : Full P k) (c : Labels n) (j : ℕ) :
    P.mass (fun H => hit (H.observe c) j) = ((profile (complete n) k c).coeff j : R) := by
  have e := congrArg (fun f : R[X] => f.coeff j) (h c)
  rw [coeff_map,finsetSum_coeff] at e
  refine Eq.trans ?_ e.symm
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases hu : (P.graph i).observe c = j
  · simp [hit,hu]
  simp [hit,hu,Ne.symm hu]

theorem Full.equal_blocks {Q : Bag (Fin n) R} (h : Full P k) (g : Full Q k)
    (U : Finset (Fin n)) (j : ℕ) : P.Same Q (fun G => hit (G.size U) j) := by
  simpa only [Bag.Same,observe_keep] using (h.coeff (keep U) j).trans (g.coeff (keep U) j).symm

end Net

theorem Fits.normalize {G : Multi n} {A : Attacks n} (h : Fits (profile A k) G)
    (c : Labels n) : G.net.observe c = G.score c := by
  rw [Multi.score,h.loopless,zero_add,Net.observe,internal,internal]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases he : x < y ∧ c x = c y
  · have hb := h.simple he.1
    rw [ite_eq_left he,ite_eq_left he,Net.entries]
    simp only [Multi.net,edge_of_lt _ he.1]
    split <;> omega
  simp [he]

theorem Expansion.full (h : Expansion R (profile (complete n) k)) :
    ∃ P : Net.Bag (Fin n) R, Net.Full P k := by
  obtain ⟨I,inst,G,w,hw,hg⟩ := h
  let P : Net.Bag (Fin n) R := ⟨I,inst,fun i => (G i).net,w,hw⟩
  refine ⟨P,fun c => (hg c).trans ?_⟩
  refine sum_congr rfl fun i _ => ?_
  dsimp [P]
  rw [(fits hw hg i).normalize]

end CommonGraphs

end
end CommutingLifts
