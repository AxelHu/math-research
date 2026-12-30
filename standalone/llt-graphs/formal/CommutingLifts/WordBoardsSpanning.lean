module
public import CommutingLifts.WordBoardsPrefix

/-!
# Lexicographic reduction to the graphic exponents for all quadratic tree systems
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial ThreeLane.Step GraphicCuts GraphicCuts.Shift

universe u
variable {R S : Type u} [CommRing R] [CommRing S] {K : R[X]}

/-- Reduction in any receiving ring. To include the term u in D one
needs only the allowed monomials lexicographically no bigger than u.
The hypotheses on the tree are just the polynomial equations. -/
theorem lower (hK : K.Monic) (dK : K.natDegree = 2)
    (n : ℕ) (g : R →+* S) (t : Parents n) (z : Coordinates n → S)
    (L : Square (Labels n)) (hs : Sym L) (h : fits n (K.map g) t z L)
    (D : AddSubgroup S) (u : Orders n)
    (hd : ∀ v, Accepted n L v → Before n v u → ∀ a, g a * term n z v ∈ D) :
    ∀ a, g a * term n z u ∈ D := by
  induction n generalizing S with
  | zero => exact hd u True.intro True.intro
  | succ n ih =>
    let f := MvPolynomial.eval₂Hom g (suffix z)
    let x := z none
    obtain ⟨k,v⟩ := u
    induction k using Nat.strong_induction_on generalizing v with
    | ind k hk =>
      intro a
      have lo (j : ℕ) (hj : j < k) (b : Form n R) : f b * x^j ∈ D := by
        apply eval_span g n (suffix z) (D.comap (AddMonoidHom.mulRight (x^j))) _ b
        intro w c
        change g c * term n (suffix z) w * x^j ∈ D
        rw [mul_assoc]
        apply hk j hj w _ c
        intro p hp hb
        apply hd p hp
        apply Or.inl
        rw [Before] at hb
        exact lt_of_le_of_lt (hb.elim le_of_lt (fun h => le_of_eq h.1)) hj
      have e : g a * term (n+1) z (k,v) = f (coeff n a v) * x^k := by
        rw [term, ← mul_assoc, ← coeff_in]
      rw [e]
      apply layer_down f x k D lo
      by_cases hn : lead f x k = ⊤
      · exact layer_full _ _ _ _ _ hn
      let q := reduce f x k
      obtain ⟨hl,ho⟩ := prefix_fit hK dK hs h hn
      rw [coeff_out]
      apply ih (q.comp MvPolynomial.C) t.2 (q ∘ MvPolynomial.X) (project L k) (hs.project k)
        ho (layer f x k D) v _ a
      intro w hw hv c
      rw [← coeff_out]
      apply layer_up
      change MvPolynomial.eval₂Hom g (suffix z) (coeff n c w) * x^k ∈ D
      rw [coeff_in, mul_assoc]
      exact hd (k,w) ⟨hl,hw⟩ (Or.inr ⟨rfl,hv⟩) c

theorem spanning (hK : K.Monic) (dK : K.natDegree = 2)
    (n : ℕ) (g : R →+* S) (t : Parents n) (z : Coordinates n → S)
    (L : Square (Labels n)) (hs : Sym L) (h : fits n (K.map g) t z L)
    (D : AddSubgroup S)
    (hd : ∀ v, Accepted n L v → ∀ a, g a * term n z v ∈ D)
    (F : Form n R) : MvPolynomial.eval₂Hom g z F ∈ D :=
  eval_span g n z D (fun u => lower hK dK n g t z L hs h D u (fun v hv _ => hd v hv)) F

def good (n : ℕ) (z : Coordinates n → S) (L : Square (Labels n)) : Index n L → S :=
  fun a => term n z a.val

theorem span_eq_top [Algebra R S] (hK : K.Monic) (dK : K.natDegree = 2)
    (n : ℕ) (t : Parents n) (z : Coordinates n → S)
    (L : Square (Labels n)) (hs : Sym L) (h : fits n (K.map (algebraMap R S)) t z L)
    (hg : Function.Surjective (MvPolynomial.eval₂Hom (algebraMap R S) z)) :
    Submodule.span R (Set.range (good n z L)) = ⊤ := by
  let D := Submodule.span R (Set.range (good n z L))
  apply top_unique
  intro a _
  obtain ⟨F,rfl⟩ := hg a
  apply spanning hK dK n (algebraMap R S) t z L hs h D.toAddSubgroup _ F
  intro v hv c
  rw [← Algebra.smul_def]
  exact D.smul_mem c (Submodule.subset_span (Set.mem_range.mpr ⟨⟨v,hv⟩,rfl⟩))

end WordBoards

end
end CommutingLifts
