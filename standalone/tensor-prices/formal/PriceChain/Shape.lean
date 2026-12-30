module
public import PriceChain.Recovery

@[expose] public section

/-!
# Chain bases in the extremal cases

The original auxiliary pencil, before any quotients, is regular at
the lower bound. For a fixed auxiliary the operator has one chain
of each length below n. In the minimal moving cases it is cyclic.
These are ordinary chain bases. Orthogonality between different
chains is not asserted.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
    {C D : Form K X} {G H : Form K Y} {n k : ℕ}

structure Staircase (C D : Form K X) (n : ℕ) extends Recovered C D n where
  gen : Fin (n-1) → X
  basis : Basis (Record.Slots (n-1)) K X
  position : ∀ i, basis i = (op ^ i.2.val) (gen i.1)
  finish : ∀ i, (op ^ (i.val+1)) (gen i) = 0
  unit : ∀ i, C ((op ^ i.val) (gen i)) (gen i) ≠ 0

structure Cyclic (C D : Form K X) (n k : ℕ) extends Recovered C D n where
  gen : X
  basis : Basis (Fin (k+1)) K X
  position : ∀ i, basis i = (op ^ i.val) gen
  finish : (op ^ (k+1)) gen = 0
  unit : C ((op ^ k) gen) gen ≠ 0

theorem fixed_shape [Finite K] [CharP K 2]
    (h : Congruent (block (base K n 0) C) (block (base K n 1) D)
      (block (twist K n 0) C) (block (twist K n 1) D))
    (hd : finrank K X = n * (n-1) / 2) : Nonempty (Staircase C D n) := by
  obtain ⟨R⟩ := recover_fixed h hd
  choose u hu using fun i : Fin (n-1) => pencil_witness h (k := i.val) (by omega)
  have hi := (traceRecord C D n).independent (moments_symm C D n) u
    (fun i => (hu i).1) (fun i => (hu i).2)
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' ((Record.slots_card n).trans hd.symm)).ge
  refine ⟨⟨R,fun i => (u i).val 0,b,fun i => (Basis.mk_apply _ _ i).trans (R.powers (u i.1) i.2.val).symm,?_,?_⟩⟩
  · intro i
    rw [R.powers]
    apply R.nondeg.1
    intro y
    obtain ⟨v,rfl⟩ := R.onto y
    exact (hu i).1 v
  intro i
  rw [R.powers]
  exact (hu i).2

theorem cyclic_shape (h : moments C D n k ≠ 0)
    (hd : finrank K X = k+1) : Nonempty (Cyclic C D n k) := by
  obtain ⟨R⟩ := recover_last h hd
  have hz (i : ℕ) (hi : k < i) : moments C D n i = 0 := by
    by_contra hn
    have h' := (traceRecord C D n).nonzero hn (moments_stop C D n).choose_spec
    omega
  obtain ⟨u,v,hv⟩ : ∃ u v, moments C D n k u v ≠ 0 := by
    by_contra! hn
    exact h (LinearMap.ext fun x => LinearMap.ext fun y => hn x y)
  have hi : LinearIndependent K (fun i : Fin (k+1) => u.val i.val) := by
    apply triangular C _ (fun i => v.val (k-i.val)) (fun i => i.val) (fun _ => 0)
    · exact fun _ _ hi _ => Fin.ext hi
    · intro i
      rw [u.property.1.slide v.property.1, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
      exact hv
    intro i j hij
    rw [u.property.1.slide v.property.1]
    exact LinearMap.congr_fun (LinearMap.congr_fun (hz _ (by omega)) u) v
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin _).trans hd.symm)).ge
  refine ⟨⟨R,u.val 0,b,fun i => (Basis.mk_apply _ _ i).trans (R.powers u i.val).symm,?_,?_⟩⟩
  · rw [R.powers]
    apply R.nondeg.1
    intro y
    obtain ⟨w,rfl⟩ := R.onto y
    exact LinearMap.congr_fun (LinearMap.congr_fun (hz _ (by omega)) u) w
  rw [R.powers]
  intro he
  have hh : C (u.val k) = 0 := by
    apply b.ext
    intro i
    rw [show b i = u.val i.val from Basis.mk_apply _ _ _, LinearMap.zero_apply]
    by_cases hi0 : i.val = 0
    · rwa [hi0]
    rw [u.property.1.slide u.property.1]
    exact LinearMap.congr_fun (LinearMap.congr_fun (hz _ (by omega)) u) u
  exact hv (LinearMap.congr_fun hh (v.val 0))

theorem moving_shape [Finite K] [CharP K 2] (hn : 2 ≤ n)
    (h : Congruent (block (base K n 0) C) (block (base K n 1) D)
      (block (twist K n 0) G) (block (twist K n 1) H))
    (hd : finrank K X = n-1) :
    Nonempty (Cyclic C D n (n-2)) ∧ Nonempty (Cyclic G H n (n-2)) := by
  have he := congruent_dim h
  have hm := extract_pencil (base_regular K n) (twist_regular K n) h
  obtain ⟨hl,hr⟩ := both_nonzero (moments_symm C D n) hm (k := n-2) (by omega)
  exact ⟨cyclic_shape hl (by omega),cyclic_shape hr (by omega)⟩

theorem odd_shape {ν : K} (hn : 0 < n) (hv : ¬ IsSquare ν)
    (h : Scaled (base K n) ν C D G H) (hd : finrank K X = n) :
    Nonempty (Cyclic C D n (n-1)) ∧ Nonempty (Cyclic G H n (n-1)) := by
  have he := congruent_dim h
  obtain ⟨hl,hr,_⟩ := regular_different (base_regular K n) (singleLeading K hn)
    (by rw [finrank_self]; exact odd_one) hv h
  exact ⟨cyclic_shape hl (by omega),cyclic_shape hr (by omega)⟩

end
end PhasePrices.Chain
