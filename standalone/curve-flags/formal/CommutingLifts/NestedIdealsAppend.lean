module

public import CommutingLifts.NestedIdealsCompatibility

/-!
# Realization and independence in one length step

Option σ marks one fresh slot by none. The old slots are tagged some.
The proof realizes the new columns by multiplying the pullback of
the old selected-point polynomial by the indicated monomial in the
fresh variables. Together with independence, this proves the two
candidate assertions of Section 4 before the comparison of counts.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

variable {σ : Type*}

def retain : Selected σ ι R →+* Selected (Option σ) ι R :=
  eval₂Hom C (fun t => X (some t.1,t.2))

theorem retain_mem {P : Selected σ ι R} {I : Ideal (XYRing ι R)}
    (hp : P ∈ Ideal.map C I) : retain P ∈ Ideal.map C I := by
  have h : Ideal.map C I ≤ Ideal.comap (retain :
      Selected σ ι R →+* Selected (Option σ) ι R) (Ideal.map C I) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change retain (C a : Selected σ ι R) ∈ Ideal.map C I
    rw [retain,eval₂Hom_C]
    exact Ideal.mem_map_of_mem _ ha
  exact h hp

namespace Stage

variable {J W : Type*} {B : Stage ι R J W}

/-- Append an allowed label and keep every previous slot. -/
def appendWords (B : Stage ι R J W) (words : W → σ → ι)
    (x : B.Appended) : Option σ → ι
  | none => x.2.val
  | some s => words x.1 s

theorem pullback (words : W → σ → ι) (x : B.Appended) (P : Selected σ ι R) :
    specialize (B.appendWords words x) (retain P) = specialize (words x.1) P := by
  have he : (specialize (B.appendWords words x)).comp retain =
      (specialize (words x.1) : Selected σ ι R →+* XYRing ι R) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,retain,eval₂Hom_C,specialize_C,specialize_C]
    · intro t
      rw [RingHom.comp_apply,retain,eval₂Hom_X',specialize_X,specialize_X]
      rfl
  exact RingHom.congr_fun he P

variable [Fintype ι]

theorem candidate_in_product (words : W → σ → ι) {h : ℕ}
    (hprod : ∀ j, InProduct words B.a h (B.table j)) (c : B.Candidate) :
    InProduct (B.appendWords words) B.a h (candidate c) := by
  obtain ⟨P,hp,he⟩ := hprod c.group.2
  let M : Selected (Option σ) ι R :=
    C (C (monomial c.mon 1)) * X (none,true) ^ c.power
  refine ⟨M * (X (none,false) ^ c.group.1 * retain P),
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (retain_mem hp)),?_⟩
  intro x
  unfold M candidate entry shifted encode
  simp only [map_mul,map_pow,pullback,he,specialize_C,specialize_X,Polynomial.eval_monomial]
  rfl

/-- The old product realization and triangularity give independent
vectors in the next product, over the same coefficient ring. -/
theorem length_step [LinearOrder J] (words : W → σ → ι) (h : ℕ)
    (hprod : ∀ j, InProduct words B.a h (B.table j))
    (hdist : ∀ p ∈ B.edges, p.1 ≠ p.2)
    (hlead : ∀ j, (B.table j (B.word j)).coeff (B.power j) = B.diagonal j)
    (hearlier : ∀ j k, j < k → (B.table k (B.word j)).coeff (B.power j) = 0) :
    LinearIndependent R (candidate (B := B)) ∧
      ∀ c : B.Candidate, InProduct (B.appendWords words) B.a h (candidate c) :=
  ⟨product_candidates_independent words h hprod hdist hlead hearlier,
    candidate_in_product words hprod⟩

end Stage
end
end CommutingLifts.NestedIdeals
