module

public import OrderedTranslation.Terms
public import OrderedPhases.Layers

@[expose] public section

/-!
# A representation of the ambient group from two cyclic subgroups

The normalized letter at s maps to b(s) a(s)⁻¹. The two cyclic
families need not commute with each other.
-/

namespace OrderedPhases.PolynomialUnits

open Translation Polynomial SemidirectProduct

variable {p : ℕ} {G : Type*} [Group G]

abbrev Cyclic (p : ℕ) (G : Type*) [Group G] := Multiplicative (ZMod p) →* G

def letters (a b : Cyclic p G) : Kernel (ZMod p) →* G :=
  FreeGroup.lift (fun s => b (Multiplicative.ofAdd s.val) * (a (Multiplicative.ofAdd s.val))⁻¹)

theorem letters_symbol (a b : Cyclic p G) (s : ZMod p) :
    letters a b (symbol 0 s) =
      b (Multiplicative.ofAdd s) * (a (Multiplicative.ofAdd s))⁻¹ := by
  by_cases hs : s = 0
  · simp [hs,symbol]
  rw [show symbol 0 s = FreeGroup.of ⟨s,hs⟩ from dite_eq_right hs]
  exact FreeGroup.lift_apply_of

def represent (a b : Cyclic p G) : Ambient (ZMod p) →* G :=
  SemidirectProduct.lift (letters a b) a (by
    intro g
    apply FreeGroup.ext_hom
    intro s
    rw [show FreeGroup.of s = symbol 0 s.val by simp [symbol,s.property]]
    change letters a b (twist g.toAdd (symbol 0 s.val)) =
      a g * letters a b (symbol 0 s.val) * (a g)⁻¹
    rw [twist_symbol,map_mul,map_inv,letters_symbol,letters_symbol,letters_symbol,
      show Multiplicative.ofAdd (g.toAdd + s.val) = g * Multiplicative.ofAdd s.val by rfl,
      show Multiplicative.ofAdd g.toAdd = g by rfl,map_mul,map_mul,
      mul_inv_rev,mul_inv_rev]
    simp [mul_assoc])

theorem represent_A (a b : Cyclic p G) (s : ZMod p) :
    represent a b (A s) = a (Multiplicative.ofAdd s) := by
  rw [A,represent,lift_inr]

theorem represent_u (a b : Cyclic p G) (s : ZMod p) :
    represent a b (u s) =
      b (Multiplicative.ofAdd s) * (a (Multiplicative.ofAdd s))⁻¹ := by
  rw [u,represent,lift_inl,letters_symbol]

variable {R : Type*} [Ring R]

theorem represent_terms [NeZero p] {a b : Cyclic p R[X]ˣ}
    (ha : ∀ t, ∃ x, Term 1 (a t) x) (hb : ∀ t, ∃ x, Term 1 (b t) x) :
    ∀ g, ∃ x, Term 1 (represent a b g) x := by
  let H := (congruence R 1 (by omega)).comap (represent a b)
  have hA (s : ZMod p) : A s ∈ H := by
    unfold H
    rw [Subgroup.mem_comap,represent_A]
    exact ha _
  have hN : N (ZMod p) ≤ H := by
    apply kernel_le
    intro s
    unfold H
    rw [Subgroup.mem_comap,represent_u]
    exact Subgroup.mul_mem _ (hb _) (Subgroup.inv_mem _ (ha _))
  intro g
  obtain ⟨k,y,hy,rfl⟩ := (cyclic p).decompose g
  rw [← A_nat]
  exact H.mul_mem (hN hy) (hA _)

variable (e : ZMod p →+ R) (he : ∀ s t, e s * e t = 0)

noncomputable def elementary (s : ZMod p) : R[X] := 1 + X * C (e s)

include he in
theorem elementary_add (s t : ZMod p) :
    elementary e (s+t) = elementary e s * elementary e t := by
  have hm : (X * C (e s)) * (X * C (e t)) = 0 := by
    rw [← mul_assoc,mul_assoc X,← X_mul,mul_assoc,mul_assoc,← map_mul,he,map_zero,
      mul_zero,mul_zero]
  simp only [elementary,map_add,mul_add,add_mul,one_mul,mul_one,hm,add_zero,add_assoc]

noncomputable def family : Cyclic p R[X]ˣ where
  toFun s :=
    { val := elementary e s.toAdd
      inv := elementary e (-s.toAdd)
      val_inv := by rw [← elementary_add e he]; simp [elementary]
      inv_val := by rw [← elementary_add e he]; simp [elementary] }
  map_one' := Units.ext (by change elementary e 0 = 1; simp [elementary])
  map_mul' s t := Units.ext (elementary_add e he _ _)

theorem family_term (s : Multiplicative (ZMod p)) :
    Term 1 (family e he s) (e s.toAdd) :=
  ⟨C (e s.toAdd),by rw [pow_one]; rfl,by simp⟩

end OrderedPhases.PolynomialUnits
