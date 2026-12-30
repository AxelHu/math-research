module
public import PriceChain.Bounds

@[expose] public section

/-!
# Nondegenerate forms with a self-adjoint operator

An isometry preserving the form and commuting with the full operator
gives simultaneous congruence of all the power pairings. A fixed
auxiliary then has an actual nilpotent chain of each required length.
The fixed-space argument does not require a nilpotence assumption.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E T : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup T] [Module K T] {n : ℕ}

def powers (B : Form K E) (P : End K E) : Series K E :=
  fun j => B.comp (P ^ j) LinearMap.id

lemma powers_apply (B : Form K E) (P : End K E) (i : ℕ) (x y : E) :
    powers B P i x y = B ((P ^ i) x) y := rfl

def Intertwines (n : ℕ) (B : Form K E) (P : End K E) (G : Form K T) (Q : End K T) : Prop :=
  ∃ e : (Vec K n × E) ≃ₗ[K] (Vec K n × T),
    (∀ x y, block (twist K n 0) G (e x) (e y) = block (base K n 0) B x y) ∧
    ∀ x, e (shift K n x.1, P x.2) = (shift K n (e x).1, Q (e x).2)

variable {B : Form K E} {P : End K E} {G : Form K T} {Q : End K T}

lemma powers_record (h : LinearMap.IsSelfAdjoint B P) : Nonempty (Record (powers B P) B) := by
  refine ⟨⟨fun i x => (P ^ i) x,?_,?_⟩⟩
  · intro i j x y
    induction j generalizing i with
    | zero => rw [pow_zero,one_apply_eq_self,Nat.add_zero,powers_apply]
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,← h,← mul_apply_eq_comp,← pow_succ',
        ih,Nat.succ_add,Nat.add_succ]
  intro y
  exact ⟨P y,fun i => by rw [pow_succ,mul_apply_eq_comp]⟩

lemma powers_symm (hb : B.IsSymm) (hp : LinearMap.IsSelfAdjoint B P) (i : ℕ) :
    (powers B P i).IsSymm := by
  constructor
  intro x y
  induction i generalizing x y with
  | zero => exact hb.eq x y
  | succ i ih =>
    rw [powers_apply,pow_succ',mul_apply_eq_comp,hp]
    change powers B P i x (P y) = _
    rw [ih,powers_apply,powers_apply,pow_succ,mul_apply_eq_comp]

lemma powers_stop (h : IsNilpotent P) (B : Form K E) :
    ∃ m, ∀ i, m ≤ i → powers B P i = 0 := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun i hi => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  ext x y
  simp [powers_apply,pow_add,hm]

lemma main_step (i : ℕ) (x y : Vec K n × E) :
    join (base K n) (powers B P) (i+1) x y =
      join (base K n) (powers B P) i (shift K n x.1,P x.2) y := by
  simp only [join, block_apply,shift_base,powers_apply,pow_succ,mul_apply_eq_comp]

lemma twist_step (i : ℕ) (x y : Vec K n × E) :
    join (twist K n) (powers B P) (i+1) x y =
      join (twist K n) (powers B P) i (shift K n x.1,P x.2) y := by
  simp only [join,block_apply,twist,LinearMap.add_apply,shift_base,powers_apply,pow_succ,
    mul_apply_eq_comp]

theorem Intertwines.all (h : Intertwines n B P G Q) :
    Equivalent (join (base K n) (powers B P)) (join (twist K n) (powers G Q)) := by
  obtain ⟨e,he,hs⟩ := h
  refine ⟨e,fun i x y => ?_⟩
  induction i generalizing x with
  | zero => exact he x y
  | succ i ih => rw [twist_step, ← hs, ih, main_step]

variable [Finite K] [CharP K 2] [FiniteDimensional K E]

theorem fixed_chains (hb : B.IsSymm) (hr : B.Nondegenerate)
    (hp : LinearMap.IsSelfAdjoint B P) (h : Intertwines n B P B P)
    {k : ℕ} (hk : k+2 ≤ n) :
    ∃ x, (P ^ (k+1)) x = 0 ∧ B ((P ^ k) x) x ≠ 0 := by
  obtain ⟨x,hx,hd⟩ := every_length _ (powers_symm hb hp) h.all hk
  exact ⟨x,hr.1 _ hx,hd⟩

/-- In particular the vector survives the intrinsic primitive quotient
at length k+1. This rules out obtaining it only as the end of a
longer chain. -/
theorem fixed_primitive (hb : B.IsSymm) (hr : B.Nondegenerate)
    (hp : LinearMap.IsSelfAdjoint B P) (h : Intertwines n B P B P)
    {k : ℕ} (hk : k+2 ≤ n) :
    ∃ x ∈ LinearMap.ker (P ^ (k+1) : End K E),
      x ∉ LinearMap.ker (P ^ k : End K E) ⊔
        (LinearMap.ker (P ^ (k+2) : End K E)).map P := by
  obtain ⟨x,hx,hne⟩ := fixed_chains hb hr hp h hk
  refine ⟨x,LinearMap.mem_ker.mpr hx,fun hz => hne ?_⟩
  obtain ⟨u,hu,v,hv,he⟩ := mem_sup.mp hz
  obtain ⟨w,_,rfl⟩ := mem_map.mp hv
  have hu' := LinearMap.mem_ker.mp hu
  have h1 : B ((P ^ k) x) u = 0 := by
    change powers B P k x u = 0
    rw [(powers_symm hb hp k).eq,powers_apply,hu',map_zero]
    rfl
  have h2 : B ((P ^ k) x) (P w) = 0 := by
    rw [← hp, ← mul_apply_eq_comp P, ← pow_succ', hx, map_zero]
    rfl
  exact (congrArg (B ((P ^ k) x)) he.symm).trans (by rw [map_add,h1,h2,add_zero])

theorem fixed_dimension (hb : B.IsSymm) (hp : LinearMap.IsSelfAdjoint B P)
    (h : Intertwines n B P B P) : n * (n-1) / 2 ≤ finrank K E :=
  fixed_size (powers_record hp).some (powers_symm hb hp) h.all

theorem different_dimension [FiniteDimensional K T]
    (hb : B.IsSymm) (hp : LinearMap.IsSelfAdjoint B P) (hq : LinearMap.IsSelfAdjoint G Q)
    (hnp : IsNilpotent P) (hnq : IsNilpotent Q) (h : Intertwines n B P G Q) :
    n-1 ≤ finrank K E ∧ n-1 ≤ finrank K T := by
  have he := h.choose.finrank_eq
  rw [finrank_prod,finrank_prod] at he
  exact different_size (powers_record hp).some (powers_record hq).some (powers_symm hb hp)
    (powers_stop hnp B) (powers_stop hnq G) (Nat.add_left_cancel he) h.all

end
end PhasePrices.Chain
