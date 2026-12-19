import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.LinearCombination

/-! The two sharpness families in §1 of *Trace directions and parabola differences*.
They are actual Sidon subsets with one trace value, rather than estimates
conditional on realizing the configurations. -/

namespace TraceDirections.SharpExamples

open Module

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def point (x : E) : E × E := (x, x ^ 2)

def Sidon (A : Set (E × E)) : Prop :=
  ∀ ⦃p q u v⦄, p ∈ A → q ∈ A → u ∈ A → v ∈ A → p ≠ q →
    p - q = u - v → p = u ∧ q = v

def slope (p q : E × E) : E := (p.2 - q.2) / (p.1 - q.1)

theorem point_inj : Function.Injective (@point E _) := fun _ _ h => congrArg Prod.fst h

theorem slope_parabola {x y : E} (h : x ≠ y) :
    slope (point x) (point y) = x + y := by
  change (x^2-y^2)/(x-y) = x+y
  rw [sq_sub_sq, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)]

theorem sidon_parabola (S : Set E) (h2 : (2 : E) ≠ 0) : Sidon (point '' S) := by
  rintro _ _ _ _ ⟨x, _, rfl⟩ ⟨y, _, rfl⟩ ⟨u, _, rfl⟩ ⟨v, _, rfl⟩ hxy h
  have nxy : x ≠ y := fun e => hxy (congrArg point e)
  have hd : x-y = u-v := congrArg Prod.fst h
  have hv : x^2-y^2 = u^2-v^2 := congrArg Prod.snd h
  rw [sq_sub_sq, sq_sub_sq, ← hd] at hv
  have hs := mul_right_cancel₀ (sub_ne_zero.mpr nxy) hv
  have hxu : x = u := by
    apply mul_left_cancel₀ h2
    linear_combination hd + hs
  have hyv : y = v := by
    apply mul_left_cancel₀ h2
    linear_combination hs - hd
  exact ⟨congrArg point hxu, congrArg point hyv⟩

theorem card_parabola (S : Set E) :
    Nat.card ↥(point '' S) = Nat.card S :=
  Nat.card_congr (Equiv.Set.image point S point_inj).symm

private theorem finrank_ker_trace [FiniteDimensional k E] [Algebra.IsSeparable k E] :
    finrank k (LinearMap.ker (Algebra.trace k E)) = finrank k E - 1 := by
  have h := (Algebra.trace k E).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective k E), finrank_top,
    Module.finrank_self] at h
  omega

/-- For any suitable dimension, a trace-zero linear space gives the
entire second-exponent example, at actual cardinality q^j. -/
theorem trace_zero_sharp [Finite k] [Finite E] (h2 : (2 : E) ≠ 0)
    (j : ℕ) (hj : j < finrank k E) :
    ∃ (A : Set (E × E)) (W : Submodule k (E × E)),
      Sidon A ∧ A ⊆ W ∧ finrank k W = j + finrank k E ∧
      Nat.card A = Nat.card k ^ j ∧
      ∀ ⦃p q⦄, p ∈ A → q ∈ A → p.1 ≠ q.1 → Algebra.trace k E (slope p q) = 0 := by
  letI : FiniteDimensional k E := Module.Finite.of_finite
  haveI : Algebra.IsSeparable k E := inferInstance
  let K := LinearMap.ker (Algebra.trace k E)
  have hK : j ≤ finrank k K := by
    change j ≤ finrank k (LinearMap.ker (Algebra.trace k E))
    rw [finrank_ker_trace]
    omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := k) (M := K) hK
  have hv' : LinearIndependent k (K.subtype ∘ v) := hv.map' _ (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  let U := Submodule.span k (Set.range (K.subtype ∘ v))
  have hU : finrank k U = j := by
    change finrank k (Submodule.span k (Set.range (K.subtype ∘ v))) = j
    rw [finrank_span_eq_card hv', Fintype.card_fin]
  have hUK : U ≤ K := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v i).property)
  let f : U × E →ₗ[k] E × E := U.subtype.prodMap (LinearMap.id)
  have hfin : finrank k (LinearMap.range f) = j + finrank k E := by
    rw [LinearMap.finrank_range_of_inj (f := f), Module.finrank_prod, hU]
    intro x y hxy
    apply Prod.ext
    · exact U.subtype_injective (congrArg Prod.fst hxy)
    · exact congrArg (fun z : E × E => z.2) hxy
  refine ⟨point '' (U : Set E), LinearMap.range f, sidon_parabola _ h2, ?_, hfin, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(⟨x,hx⟩, x^2), rfl⟩
  · rw [card_parabola]
    change Nat.card U = Nat.card k ^ j
    rw [Module.natCard_eq_pow_finrank (K := k), hU]
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ h
    change x ≠ y at h
    rw [slope_parabola h, map_add]
    rw [LinearMap.mem_ker.mp (hUK hx), LinearMap.mem_ker.mp (hUK hy), zero_add]

private theorem trace_mul_subfield_zero (S : IntermediateField k E)
    [FiniteDimensional k S] [FiniteDimensional S E] {c : E}
    (hc : Algebra.trace S E c = 0) (x : S) :
    Algebra.trace k E (c * (x : E)) = 0 := by
  rw [← Algebra.trace_trace (S := S)]
  have hmul : c * (x : E) = x • c := by
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [hmul, map_smul, hc, smul_zero, map_zero]

/-- For every even degree, realize the first exponent by an actual
half-degree intermediate field and a nonzero trace-zero multiplier. -/
theorem half_subfield_sharp [Finite k] [Finite E] (h2 : (2 : E) ≠ 0)
    (r : ℕ) [NeZero r] (hdeg : finrank k E = 2*r) :
    ∃ (A : Set (E × E)) (W : Submodule k (E × E)) (c : E),
      c ≠ 0 ∧ Sidon A ∧ A ⊆ W ∧ finrank k W = finrank k E ∧
      Nat.card A = Nat.card k ^ r ∧
      ∀ ⦃p q⦄, p ∈ A → q ∈ A → p.1 ≠ q.1 →
        Algebra.trace k E (c * slope p q) = 0 := by
  let p := ringChar k
  haveI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let K := FiniteField.Extension k p r
  have hK : finrank k K = r := FiniteField.finrank_extension k p r
  obtain ⟨i⟩ : Nonempty (K →ₐ[k] E) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [hK, hdeg]
    exact dvd_mul_left r 2
  let S := i.fieldRange
  haveI : Finite S := Finite.of_injective S.val S.val.injective
  letI : FiniteDimensional k S := Module.Finite.of_finite
  letI : FiniteDimensional S E := Module.Finite.of_finite
  haveI : Algebra.IsSeparable S E := inferInstance
  have hS : finrank k S = r :=
    (AlgEquiv.ofInjective i i.injective).toLinearEquiv.finrank_eq.symm.trans hK
  have htower := Module.finrank_mul_finrank k S E
  rw [hS, hdeg, mul_comm 2 r] at htower
  have he : finrank S E = 2 :=
    Nat.eq_of_mul_eq_mul_left (NeZero.pos r) htower
  have hpos : 0 < finrank S (LinearMap.ker (Algebra.trace S E)) := by
    rw [finrank_ker_trace, he]
    decide
  obtain ⟨c₀, hcn₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let c : E := c₀
  have hcn : c ≠ 0 := fun h => hcn₀ (Subtype.ext h)
  have hc' := LinearMap.mem_ker.mp c₀.property
  let f : S × S →ₗ[k] E × E := S.val.toLinearMap.prodMap S.val.toLinearMap
  have hfin : finrank k (LinearMap.range f) = finrank k E := by
    rw [LinearMap.finrank_range_of_inj (f := f), Module.finrank_prod, hS, hdeg, two_mul]
    intro x y hxy
    apply Prod.ext
    · exact S.val.injective (congrArg Prod.fst hxy)
    · exact S.val.injective (congrArg Prod.snd hxy)
  refine ⟨point '' (S : Set E), LinearMap.range f, c, hcn, sidon_parabola _ h2, ?_, hfin, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(⟨x,hx⟩, ⟨x^(2:ℕ), pow_mem hx (2:ℕ)⟩), by simp [f, point]⟩
  · rw [card_parabola]
    change Nat.card S = Nat.card k ^ r
    rw [Module.natCard_eq_pow_finrank (K := k), hS]
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ h
    change x ≠ y at h
    rw [slope_parabola h]
    exact trace_mul_subfield_zero S hc' ⟨x+y, S.add_mem hx hy⟩

end TraceDirections.SharpExamples
