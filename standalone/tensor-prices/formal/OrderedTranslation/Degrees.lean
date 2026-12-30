module

public import OrderedTranslation.Taylor
public import OrderedTranslation.Parameters

@[expose] public section

/-!
# Finite dependence and intrinsic degree

Only the residue in one central layer is relevant. Its degree bound
can be tested with differences of exactly one length. Even on an
infinite input group, the relevant functions depend on finitely many
evaluations, so a finite list of parameters suffices.
-/

namespace OrderedPhases.Translation

open Calculus

variable {X : Type*} [AddGroup X] {p r b : ℕ} {F K : Functions X p}

def Bound (r b : ℕ) (F : Functions X p) : Prop :=
  ∀ js : List (Dual X p), r+2 ≤ b + js.length → Deep (r+1) (walk (addStep _) js F)

theorem bound_weight (r : ℕ) (h : Weight (addStep _) b F) : Bound r b F := by
  intro js hj ℓ
  exact level_mono hj (h js ℓ)

theorem bound_del (hb : Bound r b F) (v : Dual X p) (i : ℕ) :
    Bound r (b+i) (del v i F) := by
  induction i generalizing b F with
  | zero => exact hb
  | succ i ih =>
    rw [del,← Nat.add_assoc,Nat.add_right_comm]
    apply ih
    intro js hj
    exact hb (v::js) (by simp only [List.length_cons]; omega)

theorem bound_exact (h : ∀ js, List.length js = r+2 →
    Deep (r+1) (walk (addStep _) js F)) : Bound r 0 F := by
  suffices aux : ∀ n, ∀ K : Functions X p,
      (∀ js, List.length js = n → Deep (r+1) (walk (addStep _) js K)) →
      ∀ js, n ≤ List.length js → Deep (r+1) (walk (addStep _) js K) by
    exact fun js hj => aux _ F h js (by omega)
  intro n K hk js
  induction js generalizing n K with
  | nil =>
    intro hlen
    exact hk [] (by simp only [List.length_nil] at *; omega)
  | cons v js ih =>
    intro hlen
    rw [walk]
    cases n with
    | zero =>
      refine ih 0 _ ?_ (Nat.zero_le _)
      intro ts ht
      rw [List.length_eq_zero_iff.mp ht,walk]
      have hd : Deep (r+1) K := hk [] rfl
      exact fun ℓ => Subgroup.mul_mem _ (hd (v+ℓ)) (Subgroup.inv_mem _ (hd ℓ))
    | succ n =>
      exact ih n _ (fun ts ht => hk (v::ts) (by simp [ht])) (by simpa using hlen)

theorem walk_congr (he : ∀ ℓ, trunc _ r (F ℓ) = trunc _ r (K ℓ)) (js : List (Dual X p)) :
    ∀ ℓ, trunc _ r (walk (addStep _) js F ℓ) = trunc _ r (walk (addStep _) js K ℓ) := by
  induction js generalizing F K with
  | nil => exact he
  | cons v js ih =>
    rw [walk,walk]
    apply ih
    intro ℓ
    change trunc _ r (F (v+ℓ) * (F ℓ)⁻¹) = trunc _ r (K (v+ℓ) * (K ℓ)⁻¹)
    rw [map_mul,map_mul,map_inv,map_inv,he,he]

theorem bound_congr (h : Bound r b F)
    (he : ∀ ℓ, trunc _ (r+1) (F ℓ) = trunc _ (r+1) (K ℓ)) : Bound r b K := by
  intro js hj ℓ
  rw [← trunc_one,← walk_congr he]
  exact (trunc_one _ _).mpr (h js hj ℓ)

def FiniteDependence (r : ℕ) (F : Functions X p) : Prop :=
  ∃ S : Finset X, ∀ ℓ k : Dual X p, (∀ x ∈ S, ℓ x = k x) →
    trunc _ (r+1) (F ℓ) = trunc _ (r+1) (F k)

theorem band_dependence (r : ℕ) (h : F ∈ band X p) : FiniteDependence r F := by
  classical
  let U : Subgroup (Functions X p) :=
    { carrier := {K | FiniteDependence r K}
      one_mem' := ⟨∅,fun _ _ _ => rfl⟩
      mul_mem' := by
        rintro A B ⟨S,hS⟩ ⟨T,hT⟩
        refine ⟨S ∪ T,fun ℓ k he => ?_⟩
        rw [Pi.mul_apply,Pi.mul_apply,map_mul,map_mul,
          hS ℓ k (fun x hx => he x (Finset.mem_union_left _ hx)),
          hT ℓ k (fun x hx => he x (Finset.mem_union_right _ hx))]
      inv_mem' := by
        rintro A ⟨S,hS⟩
        refine ⟨S,fun ℓ k he => ?_⟩
        rw [Pi.inv_apply,Pi.inv_apply,map_inv,map_inv,hS ℓ k he] }
  suffices band X p ≤ U from this h
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨d,_,x,t,rfl⟩
  refine ⟨{x},fun ℓ k he => ?_⟩
  simp only [rotate,MonoidHom.coe_mk,OneHom.coe_mk,basisRow,scale,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,he x (Finset.mem_singleton_self _)]

end OrderedPhases.Translation
