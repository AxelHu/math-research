import KleinGame.Isolate

/-!
# The span of the one-site slices is invariant

The family index may be used for an unobserved reference system.
All vectors in the family satisfy the same signed equations.
-/

noncomputable section
namespace KleinGame.Lower

variable {X : Q → Type} {R : Type}

def localSpan (Ψ : R → Labels X → ℂ) (i : Q) : Submodule ℂ (X i → ℂ) :=
  Submodule.span ℂ (Set.range (fun p : R × Labels X => slice (Ψ p.1) i p.2))

theorem slice_mem (Ψ : R → Labels X → ℂ) (i : Q) (r : R) (y : Labels X) :
    slice (Ψ r) i y ∈ localSpan Ψ i :=
  Submodule.subset_span ⟨(r,y), rfl⟩

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (i : Q)

theorem slice_site (M : Tuple X) (h : ∀ j, j ≠ i → M j = 1)
    (ψ : Labels X → ℂ) (y : Labels X) :
    slice ((joint M).mulVec ψ) i y = (M i).mulVec (slice ψ i y) := by
  have hu (t : X i) : slice ψ i (Function.update y i t) = slice ψ i y := by
    funext a
    simp [slice]
  funext t
  change (joint M).mulVec ψ (Function.update y i t) = _
  rw [joint_site i M h, hu, Function.update_self]

theorem slice_other (M : Tuple X) (h : M i = 1)
    (ψ : Labels X → ℂ) (y : Labels X) :
    slice ((joint M).mulVec ψ) i y = ∑ u, joint M y u • slice ψ i u := by
  funext t
  let e : Equiv.Perm (X i) := Equiv.swap (y i) t
  let f (u : Labels X) := Function.update u i (e (u i))
  have hf : Function.Involutive f := by
    intro u
    simp [f, e]
  have hj (u : Labels X) : joint M (Function.update y i t) (f u) = joint M y u := by
    simp only [joint, Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro j _
    by_cases he : j = i
    · subst j
      rw [h, Matrix.one_apply, Matrix.one_apply]
      have he : t = e (u i) ↔ y i = u i := by
        rw [← e.injective.eq_iff (a := y i) (b := u i)]
        simp [e]
      simp only [f, Function.update_self, he]
    simp only [f, Function.update_of_ne he]
  rw [Finset.sum_apply]
  change (∑ u, joint M (Function.update y i t) u * ψ u) = _
  symm
  refine Fintype.sum_bijective f hf.bijective _ _ (fun u => ?_)
  rw [hj, Pi.smul_apply, smul_eq_mul]
  by_cases he : u i = y i
  · simp [f, e, he, slice]
  have hz : joint M y u = 0 := by
    rw [joint, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, Ne.symm he])
  rw [hz, zero_mul, zero_mul]

variable (A : (j : Q) → Q → Mat (X j)) (Ψ : R → Labels X → ℂ)
  (hA : ∀ j s, A j s * A j s = 1) (h : ∀ r, Wins A (Ψ r))

include hA h in
theorem invariant (s : Q) :
    ∀ v ∈ localSpan Ψ i, Matrix.toLin' (A i s) v ∈ localSpan Ψ i := by
  let L : Tuple X := fun j => if j = i then A j s else 1
  let N : Tuple X := fun j => if j = i then 1 else A j s
  have hL (j : Q) (hj : j ≠ i) : L j = 1 := if_neg hj
  have hN : N i = 1 := if_pos rfl
  have he : (fun j => L j * A j s) = N := by
    funext j
    by_cases hj : j = i <;> simp [L, N, hj, hA]
  change localSpan Ψ i ≤ (localSpan Ψ i).comap (Matrix.toLin' (A i s))
  rw [localSpan, Submodule.span_le]
  rintro _ ⟨⟨r,y⟩,rfl⟩
  change (A i s).mulVec (slice (Ψ r) i y) ∈ localSpan Ψ i
  have ha : (joint N).mulVec (Ψ r) = (joint L).mulVec (Ψ r) := by
    have hw : (joint fun j => A j s).mulVec (Ψ r) = Ψ r := by
      simpa [target, ask] using h r (false,s)
    rw [← he, joint_mul, ← Matrix.mulVec_mulVec, hw]
  have hc := congrArg (fun v => slice v i y) ha
  dsimp only at hc
  rw [slice_other i N hN, slice_site i L hL, show L i = A i s from if_pos rfl] at hc
  rw [← hc]
  exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _ (slice_mem Ψ i r u))

end KleinGame.Lower
