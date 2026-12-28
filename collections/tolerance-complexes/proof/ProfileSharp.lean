import ExtremalGrid
import Profile
import ToleranceClocks.Colourful

/-!
# Sharpness at each prescribed number of authorized labels

A new label carrying the entire ambient space can be authorized without
altering the induced obstruction on the original labels. We retain its
incidence cohomology class over every field.
-/
noncomputable section
namespace ToleranceBundle.Grid
open Finset ToleranceTrees ToleranceClocks TolerancePairs LerayColours.Example
open scoped Classical

variable {V : Type} [DecidableEq V] {r b a d m : ℕ}

def boundaryOn (L : Family V) (X : Finset V) : Prop :=
  ∀ S ⊆ X, S ∈ L ↔ S ≠ X

open LerayColours in
theorem obstruction [Fintype V] (k : Type*) [Field k] {L : ToleranceTrees.Family V} {X : Finset V}
    {n t : ℕ} (hc : Closed L) (hx : #X = n+1) (h : boundaryOn L X) (ht : t < n) :
    ¬LerayColours.Leray k (faces L) t := by
    intro he
    let u : Arrow V k := Arrow.ordinary
    have hv := Van.right (Lower.box X).middle ((ToleranceBundle.lower hc).initial (box X))
      (show Van u (box X) (n+1) by
        simpa using Regular.full (V:=V) k X u (n+1) (by omega)) (he X n ht)
    have hh : box X \ (faces L ∩ box X) = ({X} : LerayColours.Family V) := by
      ext S
      change (S ⊆ X ∧ ¬(S ∈ L ∧ S ⊆ X)) ↔ S = X
      constructor
      · exact fun ⟨hs,hn⟩ => by_contra fun e => hn ⟨(h S hs).mpr e,hs⟩
      rintro rfl
      exact ⟨Subset.rfl,fun e => (h S Subset.rfl).mp e.1 rfl⟩
    rw [hh,← hx] at hv
    exact top_class u X hv

abbrev More (r b a : ℕ) := Labels r b ⊕ Fin a

def leftTag (a : ℕ) (V : Type) : V ↪ V ⊕ Fin a :=
  ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩

def rightTag (a : ℕ) (V : Type) : Fin a ↪ V ⊕ Fin a :=
  ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

def enlarge (a : ℕ) (D : Finset V) := D.map (leftTag a V) ∪ univ.map (rightTag a V)

lemma size_enlarge (a : ℕ) (D : Finset V) : #(enlarge a D) = #D + a := by
  have h : Disjoint (D.map (leftTag a V)) (univ.map (rightTag a V)) := by
    rw [disjoint_left]
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    simp [leftTag,rightTag]
  rw [enlarge,card_union_of_disjoint h]
  simp

def sets (r b a : ℕ) : More r b a → Set (Space r b) :=
  Sum.elim test (fun _ => Set.univ)

def padded (r b a : ℕ) : Family (More r b a) := nerveOf (sets r b a)

theorem model (r b a : ℕ) : Realizes (sets r b a) (padded r b a) := by
  refine ⟨?_,fun _ => mem_nerveOf⟩
  rintro (p|_)
  · exact convex_test p
  exact convex_univ

theorem old_sets (a : ℕ) (S : Finset (Labels r b)) :
    S.map (leftTag a _) ∈ padded r b a ↔ S ∈ family r b := by
  rw [padded,mem_nerveOf,(realizes r b).nerve]
  apply exists_congr
  intro z
  rw [forall_mem_map]
  rfl

theorem old_deletions (a : ℕ) (S D : Finset (Labels r b)) :
    S.map (leftTag a _) ∈ allow (enlarge a D) (padded r b a) ↔
    S ∈ allow D (family r b) := by
  rw [mem_allow,mem_allow,old_sets]
  refine or_congr Iff.rfl ?_
  have hm (i : Labels r b) : leftTag a _ i ∈ enlarge a D ↔ i ∈ D := by
    simp [enlarge,leftTag,rightTag]
  constructor
  · rintro ⟨x,hx,hd,h⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    rw [← map_erase,old_sets] at h
    exact ⟨i,hi,(hm i).mp hd,h⟩
  rintro ⟨i,hi,hd,h⟩
  refine ⟨leftTag a _ i,mem_map.mpr ⟨i,hi,rfl⟩,(hm i).mpr hd,?_⟩
  rw [← map_erase,old_sets]
  exact h

theorem old_boundary {D X : Finset (Labels r b)}
    (h : boundaryOn (allow D (family r b)) X) (a : ℕ) :
    boundaryOn (allow (enlarge a D) (padded r b a)) (X.map (leftTag a _)) := by
  intro S hs
  let f := leftTag a (Labels r b)
  let T := X.filter fun i => f i ∈ S
  have e : T.map f = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (hs hx)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  rw [← e,old_deletions,h T (filter_subset _ _)]
  exact not_congr (map_injective f).eq_iff.symm

lemma centre_boundary (d : ℕ) :
    boundaryOn (allow ∅ (family d 0)) (C (d+1) 1) := by
  intro S hs
  rw [mem_allow]
  have hh : S ∈ family d 0 ↔ S ∈ K (d+1) 1 := by
    change S ∈ faces (family d 0) ↔ _
    rw [original]
  simp only [hh,notMem_empty,false_and,exists_false,and_false,or_false]
  constructor
  · intro hk e
    exact hk (.inl (by rw [e]))
  intro h
  rintro (hc|⟨i,_,he⟩)
  · exact h (Subset.antisymm hs hc)
  have hp : (i,1) ∈ E 1 i := inE.mpr (.inr ⟨rfl,by change (1 : Fin 2) ≠ 0; decide⟩)
  exact (by decide : (1 : Fin 2) ≠ 0) (inC.mp (hs (he hp)))

lemma core (d m : ℕ) :
    ∃ r b, ∃ D X : Finset (Labels r b), r+b = d ∧ #D ≤ m ∧
      #X = profile d m + 1 ∧ boundaryOn (allow D (family r b)) X := by
  by_cases hm : m ≤ 1
  · exact ⟨d,0,∅,C (d+1) 1,by omega,by simp,by simp [profile,hm],centre_boundary d⟩
  have hm' : 2 ≤ m := by omega
  by_cases hd : d = 0
  · subst d
    have h : peak 0 m = 1 := by unfold peak; omega
    have hs : #(univ : Finset (Labels 0 0)) = 2 := by simp [Labels,G]
    refine ⟨0,0,univ,univ,rfl,by rw [hs]; exact hm',?_,?_⟩
    · rw [profile_size _ hm',h,hs]
    have hp := presented 0 0
    obtain ⟨_,hc⟩ := hp
    rw [← tolerance_eq hc.closed]
    intro S _
    change S ∈ faces (ToleranceTrees.tolerance 1 (family 0 0)) ↔ S ≠ univ
    rw [(sharp_all 0 0).2]
    rfl
  let r := peak d m - 1
  let b := d - r
  obtain ⟨_,h1,h2,h3,_⟩ := peak_facts d hm'
  have hr : 1 ≤ r := by unfold r; omega
  have ht : r+1 = peak d m := by unfold r; omega
  have he : r+b = d := by unfold b; omega
  refine ⟨r,b,C (r+1) (b+1),univ,he,by rw [sizeC,ht];exact h1,?_,?_⟩
  · rw [profile_size _ hm',← ht,show d+3-(r+1) = b+1+1 by omega]
    simp [Labels,G]
  intro S _
  change S ∈ faces (allow (C (r+1) (b+1)) (family r b)) ↔ S ≠ univ
  rw [(sharp_centres hr b).2]
  rfl

/-- All dimensions and every exact cardinality of the authorized set. -/
theorem sharp_profile (d m : ℕ) :
    ∃ r b a, ∃ D X : Finset (More r b a),
      Module.finrank ℝ (Space r b) = d ∧
      Realizes (sets r b a) (padded r b a) ∧ #D = m ∧
      #X = profile d m + 1 ∧ boundaryOn (allow D (padded r b a)) X ∧
      Presented (allow D (padded r b a)) (profile d m) ∧
      ∀ n < profile d m, ¬Collapses n (allow D (padded r b a)) ∧
        ∀ (k : Type*) [Field k], ¬LerayColours.Leray k (faces (allow D (padded r b a))) n := by
  obtain ⟨r,b,D,X,hd,hm,hx,h⟩ := core d m
  let a := m - #D
  have eh : Module.finrank ℝ (Space r b) = d := (dimension r b).trans hd
  have hc := convex_clock (model r b a)
  rw [eh] at hc
  have hp := profile_clock hc (enlarge a D)
  have ed : #(enlarge a D) = m := by rw [size_enlarge]; unfold a; omega
  rw [ed] at hp
  have ex : #(X.map (leftTag a _)) = profile d m + 1 := by rw [card_map,hx]
  have hw := old_boundary h a
  refine ⟨r,b,a,_,_,eh,model _ _ _,ed,ex,hw,hp,?_⟩
  intro n hn
  obtain ⟨_,hs⟩ := hp
  exact ⟨fun he => obstruction ℚ hs.closed ex hw hn (collapse_leray ℚ hs.closed he),
    fun k _ => obstruction k hs.closed ex hw hn⟩

end ToleranceBundle.Grid
