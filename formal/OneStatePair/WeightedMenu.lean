import OneStatePair.WeightedRows

/-!
# Sparse tests on a finite sample

The number of tests used to name one candidate is bounded by a
difference in ranks, irrespective of how many lengths were pooled.
Only coincidences within one row at a time are used.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V W : Candidate p S} {s t : ℕ}

variable {J : Type*} (b : Sample J)

namespace Sample

def reading (s t : ℕ) (d : Scheme p E) := b.blend (read d s t)

def score (s t : ℕ) (T V : Candidate p S) :=
  (height s V : ℝ) - height s T + b.reading s t (S.scheme V) * factor p S

def first (s t : ℕ) (T : Candidate p S) := sInf (b.score s t T '' Ici T)

def second (s t : ℕ) (T : Candidate p S) :=
  sInf (Census.twoCosts (Ici T) (b.score s t T))

def tests (s t : ℕ) (V : Candidate p S) : Set (MenuTest A) :=
  {i | (∃ j ∈ b.indices, 0 < b.weight j ∧ b.size j = i.1) ∧
    i.2 ∈ available V (edge p s t i.1)ᶜ}

def list (s t : ℕ) (T : Candidate p S) : Set (Candidate p S) :=
  {W | ∃ F : Finset (MenuTest A), ↑F ⊆ b.tests s t W ∧
    F.card + height s T ≤ height s W ∧ IsLeast (pool T menuHit F) W}

def enlarged (s t : ℕ) (T : Candidate p S) := b.list s t T ∪ extra s '' b.list s t T

omit [Nonempty A] in
theorem selected (a : V ∈ b.list s t T) : T ≤ V := by
  obtain ⟨_,_,_,h⟩ := a
  exact h.1.1

omit [Nonempty A] in
theorem enlarged_selected (a : V ∈ b.enlarged s t T) : T ≤ V := by
  rcases a with h|⟨Y,y,rfl⟩
  · exact b.selected h
  exact (b.selected y).trans (next_exists s Y).choose_spec.1

omit [Nonempty A] in
theorem list_finite (ok : b.Valid p s t) (T : Candidate p S) : (b.list s t T).Finite := by
  let M := b.indices.sup b.size
  refine (menu_finite s t T 0 M).subset ?_
  rintro V ⟨F,sub,h,least⟩
  refine ⟨F,?_,h,least⟩
  intro i hi
  obtain ⟨⟨j,hj,pos,eq⟩,hit⟩ := sub hi
  refine ⟨Finset.mem_image.mpr ⟨(M-i.1,0),?_,?_⟩,hit⟩
  · have h₁ := (ok.live j hj pos).1
    have h₂ : b.size j ≤ M := Finset.le_sup hj
    simp only [pairs,Finset.mem_product,Finset.mem_range]
    omega
  · have h₂ : b.size j ≤ M := Finset.le_sup hj
    simp only [length]
    omega

omit [Nonempty A] in
theorem enlarged_bound (ok : b.Valid p s t) (T : Candidate p S) :
    (b.enlarged s t T).Finite ∧
    (b.enlarged s t T).ncard ≤ 2 * (b.list s t T).ncard := by
  have fin := b.list_finite ok T
  refine ⟨fin.union (fin.image _),?_⟩
  rw [two_mul]
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_image_le (f := extra s) fin) _)

omit [Nonempty A] in
theorem reading_le (V W : Candidate p S)
    (each : ∀ j ∈ b.indices, 0 < b.weight j →
      row (S.scheme W) s t (b.size j) ≤ row (S.scheme V) s t (b.size j)) :
    b.reading s t (S.scheme W) ≤ b.reading s t (S.scheme V) := by
  unfold reading blend
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) b.total_nn
  intro i hi
  rcases (b.nonneg i hi).eq_or_lt with h|h
  · simp only [← h,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (each i hi h)
      (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)))
    (mul_nonneg h.le (Nat.cast_nonneg _))

theorem decreasing (s t : ℕ) (h : V ≤ W) :
    b.reading s t (S.scheme W) ≤ b.reading s t (S.scheme V) :=
  b.reading_le V W (fun _ _ _ => row_le s t _ h)

theorem compress (hs : s ∈ p.active) (t : ℕ) (tv : T ≤ V) :
    ∃ W ∈ b.list s t T, W ≤ V ∧ b.reading s t (S.scheme W) = b.reading s t (S.scheme V) := by
  obtain ⟨W,wv,passes,F,sub,card,least⟩ :=
    extract (height_strict hs) menu_intersection (b.tests s t V) tv (fun _ h => h.2.2.2)
  have sub' : ↑F ⊆ b.tests s t W := by
    intro i hi
    obtain ⟨m,first,second,_⟩ := sub hi
    exact ⟨m,first,second,passes i (sub hi)⟩
  refine ⟨W,⟨F,sub',card,least⟩,wv,le_antisymm (b.reading_le V W ?_) (b.decreasing s t wv)⟩
  intro j hj pos
  apply row_transfer
  intro i hi
  exact passes ⟨b.size j,i⟩ ⟨⟨j,hj,pos,rfl⟩,hi⟩

theorem cheaper (hs : s ∈ p.active) (t : ℕ) (tv : T ≤ V) :
    ∃ W ∈ b.list s t T, W ≤ V ∧
      b.score s t T W + ((height s V : ℝ) - height s W) = b.score s t T V := by
  obtain ⟨W,w,wv,e⟩ := b.compress hs t tv
  refine ⟨W,w,wv,?_⟩
  rw [score,score,e]
  ring

theorem first_attained (hs : s ∈ p.active) (ok : b.Valid p s t) (T : Candidate p S) :
    IsLeast (b.score s t T '' Ici T) (b.first s t T) := by
  obtain ⟨W,w,_⟩ := b.compress hs t (le_refl T)
  obtain ⟨X,x,best⟩ := Set.exists_min_image _ (b.score s t T) (b.list_finite ok T) ⟨W,w⟩
  have low : IsLeast (b.score s t T '' Ici T) (b.score s t T X) := by
    refine ⟨⟨X,b.selected x,rfl⟩,?_⟩
    rintro _ ⟨Y,y,rfl⟩
    obtain ⟨U,u,uy,eq⟩ := b.cheaper hs t (show T ≤ Y from y)
    have rank : (height s U : ℝ) ≤ height s Y := by
      exact_mod_cast (height_strict hs).monotone uy
    exact (best U u).trans ((le_add_of_nonneg_right (sub_nonneg.mpr rank)).trans_eq eq)
  rw [first,low.csInf_eq]
  exact low

theorem on_list (hs : s ∈ p.active) (tv : T ≤ V)
    (best : ∀ W, T ≤ W → b.score s t T V ≤ b.score s t T W) : V ∈ b.list s t T := by
  obtain ⟨W,w,wv,eq⟩ := b.cheaper hs t tv
  rcases wv.eq_or_lt with e|lt
  · exact e ▸ w
  have rank : (height s W : ℝ) < height s V := by exact_mod_cast height_strict hs lt
  exact ((best _ (b.selected w)).not_gt
    ((lt_add_of_pos_right _ (sub_pos.mpr rank)).trans_eq eq)).elim

private theorem other_choice (hs : s ∈ p.active) (t : ℕ) {X : Candidate p S}
    (tv : T ≤ V) (ne : V ≠ X) :
    ∃ W ∈ b.enlarged s t T, W ≠ X ∧ b.score s t T W ≤ b.score s t T V := by
  obtain ⟨Y,y,yv,eq⟩ := b.compress hs t tv
  by_cases same : Y = X
  · subst Y
    obtain ⟨gt,rank⟩ := (next_exists s X).choose_spec.2 V (yv.lt_of_ne ne.symm)
    change X < extra s X at gt
    change height s (extra s X) ≤ height s V at rank
    refine ⟨extra s X,Or.inr ⟨X,y,rfl⟩,gt.ne',?_⟩
    exact add_le_add (sub_le_sub (by exact_mod_cast rank) le_rfl)
      (mul_le_mul_of_nonneg_right ((b.decreasing s t gt.le).trans_eq eq) (factor_pos p S).le)
  have rank := (height_strict hs).monotone yv
  exact ⟨Y,Or.inl y,same,add_le_add (sub_le_sub (by exact_mod_cast rank) le_rfl)
    (mul_le_mul_of_nonneg_right eq.le (factor_pos p S).le)⟩

/-- Ties count twice if they are witnessed by two distinct candidates. -/
theorem second_attained (hs : s ∈ p.active) (ok : b.Valid p s t) (two : (Ici T).Nontrivial) :
    IsLeast (Census.twoCosts (Ici T) (b.score s t T)) (b.second s t T) ∧
    IsLeast (Census.twoCosts (b.enlarged s t T) (b.score s t T)) (b.second s t T) := by
  obtain ⟨⟨X,x,eq⟩,low⟩ := b.first_attained hs ok T
  let f := b.score s t T
  have best (V) (tv : T ≤ V) : f X ≤ f V := eq.trans_le (low ⟨V,tv,rfl⟩)
  have listed := b.on_list hs (show T ≤ X from x) best
  let B := {Y ∈ b.enlarged s t T | Y ≠ X}
  have fin : B.Finite := (b.enlarged_bound ok T).1.subset fun _ h => h.1
  obtain ⟨V,tv,ne⟩ := two.exists_ne X
  obtain ⟨W,w,nw,_⟩ := b.other_choice hs t (show T ≤ V from tv) ne
  obtain ⟨Y,⟨y,ny⟩,least⟩ := Set.exists_min_image B f fin ⟨W,w,nw⟩
  have rest (U) (tu : T ≤ U) (nu : U ≠ X) : f Y ≤ f U := by
    obtain ⟨Z,z,nz,le⟩ := b.other_choice hs t tu nu
    exact (least Z ⟨z,nz⟩).trans le
  have pair : f Y ∈ Census.twoCosts (b.enlarged s t T) f :=
    ⟨X,Or.inl listed,Y,y,ny.symm,max_eq_right (best Y (b.enlarged_selected y))⟩
  have sub : Census.twoCosts (b.enlarged s t T) f ⊆ Census.twoCosts (Ici T) f := by
    rintro _ ⟨U,u,V,v,uv,rfl⟩
    exact ⟨U,b.enlarged_selected u,V,b.enlarged_selected v,uv,rfl⟩
  have all : IsLeast (Census.twoCosts (Ici T) f) (f Y) := by
    refine ⟨sub pair,?_⟩
    rintro _ ⟨U,u,V,v,uv,rfl⟩
    rcases eq_or_ne U X with rfl | nu
    · exact le_max_of_le_right (rest V v uv.symm)
    exact le_max_of_le_left (rest U u nu)
  have cost : b.second s t T = f Y := all.csInf_eq
  rw [cost]
  exact ⟨all,pair,fun _ h => all.2 (sub h)⟩

end Sample

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end
