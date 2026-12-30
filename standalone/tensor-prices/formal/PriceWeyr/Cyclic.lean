module

public import PriceWeyr.Readout

/-!
# Primary counts on concrete binary cyclic blocks

Use multiplication by X on the quotient by a prime power. If a polynomial
Q divides the modulus P, multiplication by Q has image equal to the kernel
of reduction modulo Q. Rank-nullity then gives the desired nullity. A
coprime polynomial acts injectively.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

open Polynomial Binary

def cyclic (P : Bit[X]) : Module.End Bit (AdjoinRoot P) :=
  Algebra.lmul Bit _ (AdjoinRoot.root P)

theorem cyclic_size {P : Bit[X]} (hp : P ≠ 0) :
    Module.finrank Bit (AdjoinRoot P) = P.natDegree :=
  (AdjoinRoot.powerBasis hp).finrank.trans (AdjoinRoot.powerBasis_dim hp)

theorem cyclic_apply (P Q : Bit[X]) (x : AdjoinRoot P) :
    aeval (cyclic P) Q x = AdjoinRoot.mk P Q * x := by
  unfold cyclic
  rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]
  rfl

variable {P Q : Bit[X]}

theorem cyclic_injective (h : IsCoprime P Q) :
    Function.Injective (aeval (cyclic P) Q) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [cyclic_apply, ← map_mul, AdjoinRoot.mk_eq_zero] at hx
  exact AdjoinRoot.mk_eq_zero.mpr (h.dvd_of_dvd_mul_left hx)

theorem cyclic_zero (h : P ∣ Q) : aeval (cyclic P) Q = 0 := by
  ext x
  simp [cyclic_apply,AdjoinRoot.mk_eq_zero.mpr h]

/-- A quotient reduction, with a formula on every polynomial class. -/
private theorem reduction (h : Q ∣ P) :
    ∃ f : AdjoinRoot P →ₗ[Bit] AdjoinRoot Q,
      ∀ p, f (AdjoinRoot.mk P p) = AdjoinRoot.mk Q p := by
  have hh : aeval (AdjoinRoot.root Q) P = 0 := by
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
    exact h
  let f := AdjoinRoot.liftAlgHom P (Algebra.ofId Bit (AdjoinRoot Q)) (AdjoinRoot.root Q) hh
  refine ⟨f.toLinearMap,?_⟩
  intro p
  change f (AdjoinRoot.mk P p) = _
  exact (AdjoinRoot.liftAlgHom_mk P (Algebra.ofId Bit (AdjoinRoot Q))
    (AdjoinRoot.root Q) hh p).trans (AdjoinRoot.aeval_eq p)

theorem cyclic_nullity (hp : P ≠ 0) (h : Q ∣ P) : nullity (cyclic P) Q = Q.natDegree := by
  let _ := (AdjoinRoot.powerBasis hp).finite
  obtain ⟨f,hf⟩ := reduction h
  have hsur : Function.Surjective f := by
    intro x
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨_,hf p⟩
  have him : LinearMap.range (aeval (cyclic P) Q) = LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
      rw [LinearMap.mem_ker, cyclic_apply, ← map_mul, hf, AdjoinRoot.mk_eq_zero]
      exact dvd_mul_right _ _
    · intro hx
      obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
      rw [LinearMap.mem_ker, hf, AdjoinRoot.mk_eq_zero] at hx
      obtain ⟨g,rfl⟩ := hx
      exact ⟨AdjoinRoot.mk P g, by rw [cyclic_apply,map_mul]⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker (aeval (cyclic P) Q)
  have h₂ := f.finrank_range_add_finrank_ker
  rw [him] at h₁
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, cyclic_size (ne_zero_of_dvd_ne_zero hp h)] at h₂
  unfold nullity
  omega

theorem cyclic_primary (q : Label) (k j : ℕ) :
    nullity (cyclic (q.val ^ k)) (q.val ^ j) = min j k * deg q := by
  have hp : q.val ^ k ≠ 0 := pow_ne_zero _ q.property.1.ne_zero
  rcases le_total j k with hj|hj
  · rw [cyclic_nullity hp (pow_dvd_pow _ hj), natDegree_pow, min_eq_left hj]
    rfl
  · rw [nullity,cyclic_zero (pow_dvd_pow _ hj),LinearMap.ker_zero,
      finrank_top, cyclic_size hp, natDegree_pow, min_eq_right hj]
    rfl

theorem cyclic_other {q r : Label} (hne : q ≠ r) (k j : ℕ) :
    nullity (cyclic (q.val ^ k)) (r.val ^ j) = 0 := by
  have hc : IsCoprime q.val r.val := by
    apply q.property.2.1.coprime_iff_not_dvd.mpr
    intro hd
    have hd' := q.property.2.1.dvd_symm r.property.2.1 hd
    exact hne (Subtype.ext (eq_of_monic_of_associated q.property.1 r.property.1
      (associated_of_dvd_dvd hd hd')))
  rw [nullity, LinearMap.ker_eq_bot.mpr (cyclic_injective hc.pow)]
  simp

theorem cyclic_presents (q : Label) (k : ℕ) :
    Presents (cyclic (q.val ^ (k+1))) (column q k) := by
  constructor
  · rw [cyclic_size (pow_ne_zero _ q.property.1.ne_zero), natDegree_pow, column_size]
    simp [deg]
  · intro r j _
    by_cases he : q = r
    · subst r
      rw [cyclic_primary, Blocks.count_column, Nat.cast_mul, mul_comm]
    · have hz : cumulative (column q k) r j = 0 := by
        simp [cumulative, Blocks.other he]
      rw [cyclic_other he, hz]
      simp

end PhasePrices.Weyr.Probe
