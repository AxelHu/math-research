module

public import OrderedPhases.Translation

@[expose] public section

/-!
# The concrete ambient group

At modulus p, the ambient group is the semidirect product of the free
group on nonzero letters with the cyclic group of translations. This
gives explicit coordinates for the two distinguished generators.
-/

namespace OrderedPhases.Translation

open SemidirectProduct
open scoped commutatorElement

variable (D : Type*) [AddGroup D] [DecidableEq D]

abbrev Ambient := SemidirectProduct (Kernel D) (Multiplicative D) action

abbrev N : Subgroup (Ambient D) :=
  (rightHom : Ambient D →* Multiplicative D).ker

variable {D}

def u (s : D) : Ambient D := inl (symbol 0 s)

def A (s : D) : Ambient D := inr (Multiplicative.ofAdd s)

theorem u_zero : u (0 : D) = 1 := by simp [u,symbol]

theorem A_zero : A (0 : D) = 1 := map_one _

theorem A_add (s t : D) : A (s+t) = A s * A t :=
  map_mul inr (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)

theorem A_neg (s : D) : A (-s) = (A s)⁻¹ := map_inv inr (Multiplicative.ofAdd s)

theorem conjugate (t s : D) : A t * u s * (A t)⁻¹ = (u t)⁻¹ * u (t+s) := by
  unfold A u
  rw [← map_inv,← inl_aut]
  change inl (twist t (symbol 0 s)) = _
  rw [twist_symbol,map_mul,map_inv]

theorem u_mem (s : D) : u s ∈ N D := rightHom_inl _

theorem kernel_eq : N D = (inl : Kernel D →* Ambient D).range :=
  range_inl_eq_ker_rightHom.symm

theorem inl_derived (x : Kernel D) :
    (inl x : Ambient D) ∈ ⁅N D,N D⁆ ↔ x ∈ commutator (Kernel D) := by
  rw [kernel_eq,MonoidHom.range_eq_map,← Subgroup.map_commutator,← commutator_def]
  exact Subgroup.mem_map_iff_mem inl_injective

theorem kernel_le {B : Subgroup (Ambient D)} (h : ∀ s, u s ∈ B) : N D ≤ B := by
  rw [kernel_eq]
  rintro _ ⟨x,rfl⟩
  induction x using FreeGroup.induction_on with
  | one => rw [map_one]; exact B.one_mem
  | of s => simpa [u,symbol,s.property] using h s.val
  | inv_of s ih => rw [map_inv]; exact B.inv_mem ih
  | mul x y hx hy => rw [map_mul]; exact B.mul_mem hx hy

variable {p : ℕ} [NeZero p]

def a (p : ℕ) [NeZero p] : Ambient (ZMod p) := A 1

theorem A_nat (n : ℕ) : A (n : ZMod p) = (a p)^n := by
  induction n with
  | zero => rw [Nat.cast_zero,A_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,A_add,ih,pow_succ]; rfl

theorem A_val (s : ZMod p) : A s = (a p)^s.val := by
  rw [← A_nat,ZMod.natCast_zmod_val]

theorem cyclic (p : ℕ) [NeZero p] : CyclicData (N (ZMod p)) (a p) := by
  constructor
  · intro g
    refine ⟨g.right.toAdd.val,inl g.left,rightHom_inl _,?_⟩
    rw [← A_val]
    exact (inl_left_mul_inr_right g).symm
  intro x hx h
  rw [kernel_eq] at hx
  obtain ⟨y,rfl⟩ := hx
  have hb : ⁅a p,(inl y : Ambient (ZMod p))⁆ = inl (twist 1 y * y⁻¹) := by
    rw [commutatorElement_def,a,A,← map_inv,← inl_aut,map_mul,map_inv]
    rfl
  rw [hb,inl_derived,← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,
    mul_inv_eq_one] at h
  exact (inl_derived y).mpr (fixed h)

end OrderedPhases.Translation
