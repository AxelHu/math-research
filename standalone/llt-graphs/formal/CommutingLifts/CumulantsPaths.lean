module
public import CommutingLifts.CumulantsRestrictions
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Path divisibility of alternating permutation splines
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Paths
open MvPolynomial Finset

variable {σ I K A : Type*} [CommRing K] [CommRing A] [Fintype I]

/-- A family of disjoint pairs of variables. For paths these are obtained
by grouping consecutive edges in twos, omitting a final unpaired edge. -/
def Covers (slot : I × Bool → σ) (m : σ →₀ ℕ) : Prop :=
  ∀ i, 0 < m (slot (i,false)) + m (slot (i,true))

theorem sum_bound (slot : I × Bool → σ) (m : σ →₀ ℕ) (hc : Covers slot m) :
    Fintype.card I ≤ ∑ e, m (slot e) := by
  rw [Fintype.sum_prod_type]
  calc
    Fintype.card I = ∑ _ : I, (1 : ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.sum_bool, add_comm]
      exact hc i

/-- After identifying all edge variables up to a common factor, one
factor is contributed by each disjoint pair. -/
theorem map_monomial (slot : I × Bool → σ) (hi : Function.Injective slot)
    (m : σ →₀ ℕ) (a : K) (hc : Covers slot m)
    (φ : MvPolynomial σ K →+* A) (x : A) (hx : ∀ e, x ∣ φ (X (slot e))) :
    x ^ Fintype.card I ∣ φ (monomial m a) := by
  classical
  let s := Finset.univ.image slot
  have hle : Fintype.card I ≤ ∑ j ∈ s, m j := by
    rw [Finset.sum_image hi.injOn]
    exact sum_bound slot m hc
  rw [monomial_eq, Finsupp.prod_of_support_subset m
    (show m.support ⊆ s ∪ m.support from Finset.subset_union_right) _
    (fun _ _ => pow_zero _), map_mul, map_prod]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow x hle).trans
  rw [← Finset.prod_pow_eq_pow_sum]
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset s (s ∪ m.support)
    (fun j => φ (X j ^ m j)) Finset.subset_union_left)
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
  rw [map_pow]
  exact pow_dvd_pow_of_dvd (hx e) _

theorem specialize (slot : I × Bool → σ) (hi : Function.Injective slot)
    (f : MvPolynomial σ K) (hf : ∀ m ∈ f.support, Covers slot m)
    (φ : MvPolynomial σ K →+* A) (x : A) (hx : ∀ e, x ∣ φ (X (slot e))) :
    x ^ Fintype.card I ∣ φ f := by
  rw [f.as_sum, map_sum]
  exact Finset.dvd_sum fun m hm => map_monomial slot hi m _ (hf m hm) φ x hx

theorem missing (f g : MvPolynomial σ K) (e : σ) (h : X e ∣ f - g)
    (m : σ →₀ ℕ) (hm : m e = 0) : f.coeff m = g.coeff m := by
  classical
  obtain ⟨b, hb⟩ := h
  have he := congrArg (fun p : MvPolynomial σ K => p.coeff m) hb
  change (f - g).coeff m = (X e * b).coeff m at he
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X_mul'] at he
  exact sub_eq_zero.mp (by simpa [hm] using he)


open Equiv

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Right alternation on the positions. The values are polynomials
in the independent edge coordinates of the paths and the complementary
coordinates. The signs are integral, including in characteristic two. -/
def alt (G : Finset (Perm V)) (f : Perm V → MvPolynomial σ K) (w : Perm V) :
    MvPolynomial σ K :=
  ∑ τ ∈ G, C (((Perm.sign τ : ℤ) : K)) * f (w * τ)

theorem alt_cancel (G : Finset (Perm V)) (f : Perm V → MvPolynomial σ K)
    (w : Perm V) (m : σ →₀ ℕ) {a c : V} (hac : a ≠ c)
    (hg : ∀ τ ∈ G, τ * swap c a ∈ G)
    (hf : ∀ v, (f v).coeff m = (f (v * swap c a)).coeff m) :
    (alt G f w).coeff m = 0 := by
  rw [alt, coeff_sum]
  apply Finset.sum_involution (fun τ _ => τ * swap c a)
  · intro τ _
    rw [coeff_C_mul, coeff_C_mul, map_mul, Perm.sign_swap hac.symm, ← mul_assoc,
      ← hf (w * τ)]
    simp
  · intro τ _ _ he
    have h : swap c a = (1 : Perm V) := mul_left_cancel (he.trans (mul_one τ).symm)
    have : c = a := by simpa using (DFunLike.congr_fun h a)
    exact hac this.symm
  · exact hg
  · intro τ _
    rw [mul_assoc]
    suffices swap c a * swap c a = (1 : Perm V) by rw [this, mul_one]
    exact swap_swap _ _

/-- The divisibility lemma on the actual alternating permutation sums.
An element i of I represents two successive edges of a path, and no
edge belongs to two such pairs. Positions may occur in several pairs.
The hypotheses encode the change to independent edge variables. -/
theorem path_divisibility (slot : I × Bool → σ) (hi : Function.Injective slot)
    (a b c : I → V) (hab : ∀ i, a i ≠ b i) (hac : ∀ i, a i ≠ c i)
    (G : Finset (Perm V)) (hg : ∀ i τ, τ ∈ G → τ * swap (c i) (a i) ∈ G)
    (f : Perm V → MvPolynomial σ K)
    (h₀ : ∀ i w, X (slot (i,false)) ∣ f w - f (w * swap (a i) (b i)))
    (h₁ : ∀ i w, X (slot (i,true)) ∣ f w - f (w * swap (b i) (c i)))
    (φ : MvPolynomial σ K →+* A) (x : A) (hx : ∀ e, x ∣ φ (X (slot e)))
    (w : Perm V) : x ^ Fintype.card I ∣ φ (alt G f w) := by
  refine specialize slot hi _ ?_ φ x hx
  intro m hm i
  by_contra hn
  have hz : m (slot (i,false)) = 0 := by omega
  have ho : m (slot (i,true)) = 0 := by omega
  apply mem_support_iff.mp hm
  refine alt_cancel G f w m (hac i) (hg i) ?_
  intro v
  rw [← swap_mul_swap_mul_swap (hab i) (hac i), ← mul_assoc, ← mul_assoc]
  exact (missing _ _ _ (h₁ i _) m ho).trans
    ((missing _ _ _ (h₀ i _) m hz).trans (missing _ _ _ (h₁ i _) m ho))


end Paths

end Cumulants

end
end CommutingLifts
