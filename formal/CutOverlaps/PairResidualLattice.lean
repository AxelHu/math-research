import CutOverlaps.PairMetricNested

/-! A bounded-below submodular function on a finite-height lattice
has a least minimizer. No topology on the lattice or regularity of
the objective is required. -/

noncomputable section
open Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode

variable {X : Type*} [Lattice X] {D : Set X}

theorem least_minimizer (rank : X → ℕ) (mono : StrictMono rank)
    (bounded : ∃ N, ∀ V ∈ D, rank V ≤ N)
    (live : D.Nonempty)
    (meet : ∀ V ∈ D, ∀ W ∈ D, V ⊓ W ∈ D)
    (join : ∀ V ∈ D, ∀ W ∈ D, V ⊔ W ∈ D)
    (f : X → ℝ) (low : BddBelow (f '' D))
    (submod : ∀ V ∈ D, ∀ W ∈ D, f (V ⊓ W) + f (V ⊔ W) ≤ f V + f W) :
    ∃ V ∈ D, IsLeast (f '' D) (f V) ∧ ∀ W ∈ D, f W = f V → V ≤ W := by
  let B := sInf (f '' D)
  have lb (V) (h : V ∈ D) : B ≤ f V := csInf_le low (mem_image_of_mem f h)
  let near (k : ℕ) := ∀ ε : ℝ, 0 < ε → ∃ V ∈ D, rank V ≤ k ∧ f V < B + ε
  have exists_rank : ∃ k, near k := by
    obtain ⟨N,cap⟩ := bounded
    refine ⟨N,fun ε pos => ?_⟩
    obtain ⟨_,⟨V,h,rfl⟩,lt⟩ := exists_lt_of_csInf_lt (live.image f)
      (show B < B + ε from lt_add_of_pos_right _ pos)
    exact ⟨V,h,cap V h,lt⟩
  let k := Nat.find exists_rank
  have near_k : near k := Nat.find_spec exists_rank
  have exclude : ∃ η : ℝ, 0 < η ∧ ∀ V ∈ D, f V < B + η → k ≤ rank V := by
    by_contra! fail
    obtain ⟨V,_,_,small⟩ := fail 1 one_pos
    have pred : near (k-1) := by
      intro ε pos
      obtain ⟨W,w,lt,rk⟩ := fail ε pos
      exact ⟨W,w,by omega,lt⟩
    exact (show k - 1 < k by omega).not_ge (Nat.find_min' exists_rank pred)
  obtain ⟨η,pos,exclude⟩ := exclude
  obtain ⟨V,v,rankV,good⟩ := near_k (η/2) (half_pos pos)
  have contained (W) (w : W ∈ D) (small : f W < B + η/2) : V ≤ W := by
    have lt : f (V ⊓ W) < B + η := by
      linarith only [submod V v W w,lb _ (join V v W w),good,small]
    have h := exclude _ (meet V v W w) lt
    by_contra fail
    have strict : V ⊓ W < V := lt_of_le_not_ge inf_le_left (fun e =>
      fail (e.trans inf_le_right))
    exact (mono strict).not_ge (rankV.trans h)
  have eq : f V = B := by
    apply le_antisymm _ (lb V v)
    by_contra! gt
    obtain ⟨W,w,rk,lt⟩ := near_k (min (η/2) (f V - B))
      (lt_min (half_pos pos) (sub_pos.mpr gt))
    have high : f W < B + η/2 :=
      lt.trans_le (add_le_add le_rfl (min_le_left _ _))
    have below : f W < f V := by
      linarith only [lt,min_le_right (η/2) (f V - B)]
    have incl := contained W w high
    have strict := incl.lt_of_ne (fun e => below.ne (congrArg f e.symm))
    exact (mono strict).not_ge (rk.trans (exclude _ v (by linarith only [good,pos])))
  refine ⟨V,v,⟨mem_image_of_mem f v,?_⟩,?_⟩
  · rintro _ ⟨W,w,rfl⟩
    exact eq.trans_le (lb _ w)
  intro W w same
  exact contained W w (same.trans_lt good)


end CutOverlaps.Dictionary.MetricCode
