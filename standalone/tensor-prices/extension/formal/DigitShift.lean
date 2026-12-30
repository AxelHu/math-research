module

public import DigitRoots

/-!
# Exact averaging of the prime-square phase over low-digit shifts
-/

@[expose] public section

noncomputable section
namespace OrderedPhases.Defect

open Finset Power

variable {p : ℕ} [hp : Fact p.Prime] {X D I N : Type}

theorem periodic (u v : ℕ) (h : (u : ZMod p) = v) :
    (root p ^ p)^u = (root p ^ p)^v := by
  have k (n : ℕ) : (root p ^ p)^n = (root p ^ p)^(n % p) := by
    have h1 : (root p ^ p)^p = 1 := by rw [← pow_mul,← sq,root_sq]
    calc
      _ = (root p ^ p)^(n % p + p * (n / p)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul (root p ^ p),h1,one_pow,mul_one]
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_natCast] at e
  rw [k u,k v,e]

theorem residue (S : ℕ) (b : ZMod p) (T : ℕ)
    (h : (((S + b.val) / p : ℕ) : ZMod p) = T) :
    (root p) ^ b.val * (root p) ^ S * ((root p ^ p) ^ T)⁻¹ =
      root p ^ ((S : ZMod p) + b).val := by
  rw [← periodic _ _ h,← pow_add,add_comm]
  have e : ((S : ZMod p) + b).val = (S+b.val)%p := by
    rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val]
  rw [e,mul_inv_eq_iff_eq_mul,← pow_mul,← pow_add,Nat.mod_add_div]

variable [Fintype I] [Fintype N]

def digitTest (C : I → (N → D) → ZMod p) (i : I) (v : N → D) : Ball :=
  ⟨(((root p ^ p) ^ (C i v).val)⁻¹ : Circle), (Circle.norm_coe _).le⟩

theorem corrected (τ : X → ZMod p) (L : I → X → D)
    (b : ZMod p) (C : I → (N → D) → ZMod p)
    (x : N → X)
    (h : ((((∑ i, (τ (x i)).val) + b.val) / p : ℕ) : ZMod p) =
       ∑ j, C j (L j ∘ x)) :
    (root p : ℂ)^b.val *
      (jointPhase (fun _ => phase τ) x : ℂ) *
      (∏ j, (digitTest C j (jointReadouts L j x)).val) =
    (root p : ℂ)^(((∑ i, (τ (x i)).val : ℕ) : ZMod p) + b).val := by
  let T := ∑ j, (C j (L j ∘ x)).val
  have ht : ((((∑ i, (τ (x i)).val) + b.val) / p : ℕ) : ZMod p) = T := by
    simp only [h,T,Nat.cast_sum,ZMod.natCast_zmod_val]
  have eq := congrArg (fun z : Circle => (z : ℂ)) (residue _ b T ht)
  have q : jointPhase (fun _ => phase τ) x = root p ^ (∑ i, (τ (x i)).val) :=
    prod_pow_eq_pow_sum _ _ _
  have r : (∏ j, (digitTest C j (jointReadouts L j x)).val) =
      Circle.coeHom (((root p ^ p) ^ T)⁻¹) := by
    unfold T
    rw [← prod_pow_eq_pow_sum,← prod_inv_distrib,map_prod]
    rfl
  rw [r,q]
  simp only [Circle.coe_mul,Circle.coe_pow] at eq
  exact eq

end OrderedPhases.Defect
