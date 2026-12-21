import CutOverlaps.LocalizedWords

/-! Evaluate at the actual point H(x). Both norms and the
evaluation belong to the original products, including spellings
that represent the same function. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {a N b m : ℕ} {L : ℝ} {H : Word A m}

def centerAt (r : RegularSystem g I J) (H : Word A m) (x : I) :=
  (point r.inner m H).map x

theorem eval_block (r : RegularSystem g I J) (b : ℕ) (w : Path A) (x : I) :
    composeMaps g b (extend (block 0 b w)) x = (((multiply r.inner b w).map x):𝕜) := by
  rw [←point_eq r.inner b w]
  exact (r.value b _ _).symm

theorem eval_contrast (r : RegularSystem g I J) (H : Word A m) (x : I)
    (b : ℕ) (u v : Path A) :
    ‖contrast g (block 0 b u) (block 0 b v) (composeMaps g m (extend H) x)‖ =
      dist ((multiply r.inner b u).map (centerAt r H x))
        ((multiply r.inner b v).map (centerAt r H x)) := by
  have e : composeMaps g m (extend H) x = (centerAt r H x : 𝕜) := (r.value _ _ _).symm
  rw [e,contrast,eval_block,eval_block,←dist_eq_norm]
  rfl

theorem norm_read {X : Type*} [MetricSpace X] [CompactSpace X] (f : A → Action X)
    (b : ℕ) (u v : Path A) :
    normGap f (block 0 b u) (block 0 b v) = difference f b u v := by
  rw [normGap,point_eq,point_eq,difference]

variable [CompactSpace I] [CompactSpace J]

theorem Localized.evaluation (h : Localized r (a+3) N b L H) (ha : 0 < a)
    (x : I) (u v : Path A)
    (perm : permitted a N (difference r.outer b u v) (difference r.inner b u v)) :
    difference r.inner b u v *
      tolerance (L*N*height (difference r.outer b u v) (difference r.inner b u v)) ≤
      dist ((multiply r.inner b u).map (centerAt r H x))
        ((multiply r.inner b v).map (centerAt r H x)) := by
  have needed : Relevant r (a+3) N (block 0 b u) (block 0 b v) := by
    rw [Relevant,pairHeight,norm_read,norm_read]
    exact ⟨perm.1,perm.2.resolve_left ha.ne'⟩
  have bound := (h _ _ needed x (r.sub x.property)).2.2
  simp only [Function.comp_apply,pairHeight,norm_read,eval_contrast r] at bound
  exact bound

end CutOverlaps.Geometric
