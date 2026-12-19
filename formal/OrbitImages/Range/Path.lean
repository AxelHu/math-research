import OrbitImages.Range.Loss

/-! The rank expression along the path joining an optimizing flag to
a full-dimensional cloud. The minimum is attained for every parameter. -/

noncomputable section
open Set OrbitFlags

namespace OrbitRange.Model

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
    {S : Sym r ι} (M : Model S) {s : ℝ} {p : Trial L}

def quotient (r : Rank L) (s : ℝ) (p : Trial L) (u : ℝ) (w : L) : ℝ :=
  (1-u) * (s - pair r p.a p.b s w) + u * (r.dim ⊤ - r.dim w)

def score (s : ℝ) (p : Trial L) (u : ℝ) (w : L) : ℝ :=
  M.rank w + min s (quotient r s p u w)

def path (s : ℝ) (p : Trial L) (u : ℝ) : ℝ :=
  sInf (M.score s p u '' {v | M.kernels v})

theorem finite_score (s : ℝ) (p : Trial L) (u : ℝ) :
    (range (M.score s p u)).Finite := by
  have hf := finite_pair r s (fun _ : L => p.a) (fun _ => p.b) id
  have hg := finite_combine (finite_const s) hf (· - ·)
  have hh := finite_combine (finite_const (r.dim ⊤)) (finite_dim r id) (· - ·)
  have hq := finite_combine
    (finite_combine (finite_const (1-u)) hg (· * ·))
    (finite_combine (finite_const u) hh (· * ·)) (· + ·)
  exact finite_combine (finite_nat _ M.rank M.rank_bound)
    (finite_combine (finite_const s) hq min) (· + ·)

theorem path_attain (s : ℝ) (p : Trial L) (u : ℝ) :
    ∃ w, M.kernels w ∧ M.score s p u w = M.path s p u := by
  obtain ⟨w,hw,hm⟩ := finite_min (M.finite_score s p u) M.kernels ⟨⊥,M.bot⟩
  have hL : IsLeast (M.score s p u '' {v | M.kernels v}) (M.score s p u w) := by
    refine ⟨⟨w,hw,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact hm q hq
  exact ⟨w,hw,hL.csInf_eq.symm⟩

theorem path_le (s : ℝ) (p : Trial L) (u : ℝ) {w : L} (hw : M.kernels w) :
    M.path s p u ≤ M.score s p u w :=
  csInf_le (((M.finite_score s p u).subset (image_subset_range _ _)).bddBelow) ⟨w,hw,rfl⟩

theorem score_zero (hp : M.valid s p) (w : L) :
    M.score s p 0 w = M.cost s ⟨w,p.a,p.b⟩ := by
  have h : s - pair r p.a p.b s w ≤ s := sub_le_self _ (pair_nonneg w hp.2)
  simp [score,quotient,cost,min_eq_right h]

theorem path_zero (hp : M.valid s p) (he : M.cost s p = M.lower s) :
    M.path s p 0 = M.lower s := by
  obtain ⟨w,hw,h⟩ := M.path_attain s p 0
  have hu := M.path_le s p 0 hp.1
  rw [M.score_zero hp] at h hu
  exact le_antisymm (hu.trans_eq he)
    ((M.compare (p := ⟨w,p.a,p.b⟩) ⟨hw,hp.2⟩).trans_eq h)

theorem path_one (s : ℝ) (p : Trial L) (hs : 0 ≤ s) (hd : s ≤ r.dim ⊤) :
    M.path s p 1 = M.upper s := by
  have hl := M.path_le s p 1 M.bot
  have hr := M.path_le s p 1 M.top
  have hbot : r.dim ⊥ = 0 := by simp [Rank.dim,M.zero]
  simp only [score,quotient,one_mul,sub_self,zero_mul,zero_add,hbot,sub_zero,
    M.rank_bot,Nat.cast_zero,min_eq_left hd,min_eq_right hs,add_zero] at hl hr
  refine le_antisymm (le_min hl hr) ?_
  obtain ⟨w,_,he⟩ := M.path_attain s p 1
  rw [← he]
  simp only [upper,score,quotient,sub_self,zero_mul,zero_add,one_mul,add_min]
  exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    ((min_le_right _ _).trans (M.rank_recovery w))

end OrbitRange.Model
