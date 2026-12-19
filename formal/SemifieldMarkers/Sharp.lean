import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.LinearCombination

/-! The exact half-dimensional example from §1 of *Common differences
of filtered semifield graphs*. Its retained graph is genuinely nonempty,
and one linear trace test eliminates all common nonzero differences. -/

namespace SemifieldMarkers.Sharp

open Module

variable {E : Type*} [Field E]

def parabola (x : E) : E × E := (x,x^2)
def graph (S : Set E) : Set (E × E) := parabola '' S

def Sidon (A : Set (E × E)) : Prop :=
  ∀ ⦃p q u v⦄, p ∈ A → q ∈ A → u ∈ A → v ∈ A →
    p ≠ q → p-q = u-v → p=u ∧ q=v

def diffs (A : Set (E × E)) : Set (E × E) :=
  {d | ∃ p ∈ A, ∃ q ∈ A, p≠q ∧ p-q=d}

theorem endpoints_unique {x y u v : E} (h2 : (2:E) ≠ 0) (hne : x≠y)
    (h : parabola x-parabola y = parabola u-parabola v) : x=u ∧ y=v := by
  have h₁ : x-y=u-v := congrArg Prod.fst h
  have h₂ : x^2-y^2=u^2-v^2 := congrArg Prod.snd h
  rw [sq_sub_sq,sq_sub_sq,←h₁] at h₂
  have hs := mul_right_cancel₀ (sub_ne_zero.mpr hne) h₂
  constructor
  · apply mul_left_cancel₀ h2
    linear_combination h₁+hs
  · apply mul_left_cancel₀ h2
    linear_combination hs-h₁

theorem sidon_graph (h2 : (2:E) ≠ 0) (S : Set E) : Sidon (graph S) := by
  rintro _ _ _ _ ⟨x,_,rfl⟩ ⟨y,_,rfl⟩ ⟨u,_,rfl⟩ ⟨v,_,rfl⟩ hn h
  obtain ⟨rfl,rfl⟩ := endpoints_unique h2 (fun he => hn (congrArg parabola he)) h
  exact ⟨rfl,rfl⟩

theorem separate_graphs (h2 : (2:E) ≠ 0) {S T : Set E} (hST : Disjoint S T) :
    Disjoint (diffs (graph S)) (diffs (graph T)) := by
  apply Set.disjoint_left.mpr
  rintro d ⟨_,⟨x,hx,rfl⟩,_,⟨y,_,rfl⟩,hne,hd⟩ ⟨_,⟨u,hu,rfl⟩,_,⟨v,_,rfl⟩,_,he⟩
  have hxy : x ≠ y := fun h => hne (congrArg parabola h)
  obtain ⟨rfl,_⟩ := endpoints_unique h2 hxy (hd.trans he.symm)
  exact Set.disjoint_left.mp hST hx hu

variable {f k : Type*} [Field f] [Field k] [Algebra f k] [Algebra k E]
  [Algebra f E] [IsScalarTower f k E] [Finite f] [Finite k] [Finite E]

def kept (f : Type*) [Field f] [Algebra f E] (c : E) : Set E :=
  {x | Algebra.trace f E (c*x) ≠ 0}

private theorem coefficient (S : IntermediateField k E) (hd : finrank S E = 2) :
    ∃ c : E, c ≠ 0 ∧ Algebra.trace S E c = 0 := by
  letI : Finite S := Finite.of_injective S.val S.val.injective
  letI : FiniteDimensional S E := Module.Finite.of_finite
  have h := (Algebra.trace S E).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective S E),finrank_top,
    Module.finrank_self,hd] at h
  have hpos : 0 < finrank S (LinearMap.ker (Algebra.trace S E)) := by omega
  obtain ⟨c,hc⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact ⟨c,fun e => hc (Subtype.ext e),LinearMap.mem_ker.mp c.property⟩

/-- The witness is a single nonzero absolute-trace linear functional.
It vanishes on the full lower subfield and attains 1 above it. Hence,
at exactly half dimension, the conclusion of the obstruction fails. -/
theorem half_dimension_example (S : IntermediateField k E) (hd : finrank S E = 2)
    (h2 : (2:E) ≠ 0) :
    ∃ c : E, c ≠ 0 ∧
      (∀ s : S, Algebra.trace f E (c * (s:E)) = 0) ∧
      (∃ x : E, Algebra.trace f E (c*x) = 1) ∧
      Sidon (graph (S:Set E)) ∧ Sidon (graph (kept f c)) ∧
      Disjoint (diffs (graph (S:Set E))) (diffs (graph (kept f c))) := by
  letI : Finite S := Finite.of_injective S.val S.val.injective
  letI : FiniteDimensional S E := Module.Finite.of_finite
  letI : FiniteDimensional f S := Module.Finite.of_finite
  letI : FiniteDimensional f E := Module.Finite.of_finite
  letI : IsScalarTower f S E := IsScalarTower.to₁₃₄ f k S E
  obtain ⟨c,hcn,hc⟩ := coefficient S hd
  have hf (s : S) : Algebra.trace f E (c*(s:E)) = 0 := by
    rw [← Algebra.trace_trace (S := S)]
    have hm : c*(s:E) = s • c := by rw [Algebra.smul_def,mul_comm]; rfl
    rw [hm,map_smul,hc,smul_zero,map_zero]
  have hsurj := Algebra.trace_surjective f E
  obtain ⟨a,ha⟩ := hsurj 1
  have hkept : ∃ x : E, Algebra.trace f E (c*x) = 1 := by
    refine ⟨c⁻¹*a,?_⟩
    rwa [← mul_assoc,mul_inv_cancel₀ hcn,one_mul]
  have hs : Disjoint (S:Set E) (kept f c) := by
    exact Set.disjoint_left.mpr fun {_} h₁ h₂ => h₂ (hf ⟨_,h₁⟩)
  exact ⟨c,hcn,hf,hkept,sidon_graph h2 _,sidon_graph h2 _,separate_graphs h2 hs⟩

/-- For every even-dimensional upper finite field an actual half-degree
intermediate field exists, not merely a hypothetical witness field. -/
theorem sharp_every_even (r : ℕ) [NeZero r] (he : finrank k E = 2*r) (h2 : (2:E) ≠ 0) :
    ∃ (S : IntermediateField k E) (c : E),
      finrank k S = r ∧ finrank S E = 2 ∧ c ≠ 0 ∧
      (∀ s : S, Algebra.trace f E (c * (s:E)) = 0) ∧
      (∃ x : E, Algebra.trace f E (c*x) = 1) ∧
      Sidon (graph (S:Set E)) ∧ Sidon (graph (kept f c)) ∧
      Disjoint (diffs (graph (S:Set E))) (diffs (graph (kept f c))) := by
  let p := ringChar k
  haveI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let K := FiniteField.Extension k p r
  have hK : finrank k K = r := FiniteField.finrank_extension k p r
  obtain ⟨i⟩ : Nonempty (K →ₐ[k] E) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [hK,he]
    exact dvd_mul_left r 2
  let S := i.fieldRange
  haveI : Finite S := Finite.of_injective S.val S.val.injective
  letI : FiniteDimensional k S := Module.Finite.of_finite
  letI : FiniteDimensional S E := Module.Finite.of_finite
  have hS : finrank k S = r :=
    (AlgEquiv.ofInjective i i.injective).toLinearEquiv.finrank_eq.symm.trans hK
  have ht := Module.finrank_mul_finrank k S E
  rw [hS,he,mul_comm 2 r] at ht
  have hd : finrank S E = 2 := Nat.eq_of_mul_eq_mul_left (NeZero.pos r) ht
  obtain ⟨c,hc⟩ := half_dimension_example (f := f) S hd h2
  exact ⟨S,c,hS,hd,hc⟩

end SemifieldMarkers.Sharp
