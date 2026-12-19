import MovingExceptions.Jacobian
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

/-! An affine subspace of dimension j meets the integral simplex of
degree at most D in at most (j+D choose D) exponent vectors. Read just
the coefficients at attainable leading exponents to bound a space of
polynomials without choosing an echelon basis. -/
namespace MovingExceptions

open Module Submodule MvPolynomial

variable {σ F : Type*} [Fintype σ] [Field F] [CharZero F]

theorem projected_sum {j : ℕ} (c : Fin j ↪ σ) (x : σ → ℕ) :
    ∑ i, x (c i) ≤ ∑ i, x i := by
  classical
  rw [← Finset.sum_image c.injective.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le (x i))

noncomputable def simplexCode {j D : ℕ} (x : Fin j → ℕ) (hx : ∑ i, x i ≤ D) :
    Sym (Option (Fin j)) D :=
  (Sym.equivNatSumOfFintype _ _).symm ⟨fun z => z.elim (D - ∑ i, x i) x,by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel hx⟩

theorem simplexCode_injective {j D : ℕ} {x y : Fin j → ℕ} {hx : ∑ i, x i ≤ D}
    {hy : ∑ i, y i ≤ D} (he : simplexCode x hx = simplexCode y hy) : x = y := by
  have he' := (Sym.equivNatSumOfFintype _ _).symm.injective he
  funext i
  exact congrArg (fun z : {p : Option (Fin j) → ℕ // ∑ i, p i = D} =>
    z.val (some i)) he'

theorem exponent_count (m : MonomialOrder σ) (S : Submodule F (MvPolynomial σ F))
    (W : Submodule F (σ → F)) {D : ℕ}
    (hs : ∀ p ∈ S, p ≠ 0 → ∑ i, m.degree p i ≤ D)
    (ha : ∀ p ∈ S, p ≠ 0 → ∀ q ∈ S, q ≠ 0 → initialVector m p - initialVector m q ∈ W) :
    finrank F S ≤ (finrank F W + D).choose D := by
  classical
  let b := {z : σ →₀ ℕ | ∃ p ∈ S, p ≠ 0 ∧ m.degree p = z}
  obtain ⟨c,hc⟩ := coordinate_pivots W
  have hm (z : b) : ∑ i, z.val (c i) ≤ D := by
    obtain ⟨p,hp,h0,he⟩ := z.property
    rw [← he]
    exact (projected_sum c (m.degree p)).trans (hs _ hp h0)
  let code (z : b) := simplexCode (fun i => z.val (c i)) (hm z)
  have hi : Function.Injective code := by
    intro x y h
    have he : (fun i => x.val (c i)) = fun i => y.val (c i) :=
      simplexCode_injective h
    obtain ⟨p,hp,hp0,ex⟩ := x.property
    obtain ⟨q,hq,hq0,ey⟩ := y.property
    rw [← ex,← ey] at he
    have hz := hc _ (ha p hp hp0 q hq hq0) (fun i => sub_eq_zero.mpr
      (congrArg (fun n : ℕ => (n : F)) (congrFun he i)))
    apply Subtype.ext
    rw [← ex,← ey]
    ext i
    exact (Nat.cast_inj (R := F)).mp (congrFun (sub_eq_zero.mp hz) i)
  letI := Fintype.ofInjective code hi
  let L : S →ₗ[F] (b → F) := LinearMap.pi fun z => (lcoeff F z.val).comp S.subtype
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hx0
    have hne : x.val ≠ 0 := fun he => hx0 (Subtype.ext he)
    let z : b := ⟨m.degree x.val,x.val,x.property,hne,rfl⟩
    exact (m.leadingCoeff_ne_zero_iff.mpr hne) (congrFun hx z)
  refine (LinearMap.finrank_le_finrank_of_injective hinj).trans ?_
  rw [finrank_pi]
  apply (Fintype.card_le_of_injective code hi).trans
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin,
    show finrank F W + 1 + D - 1 = finrank F W + D by omega]

end MovingExceptions
