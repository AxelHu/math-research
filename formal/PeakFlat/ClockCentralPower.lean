import PeakFlat.DiscreteClockWords
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! A finite clock kernel forces a central positive power of the unit
clock shift. Consequently a positive power of the first label is a
central pure clock shift, as required by the phase comparison. -/
noncomputable section
namespace PeakFlat.ClockCentralPower
open PeakFlat.DiscreteClockWords
variable {G : Type*} [Group G]
variable (clk : G→ℤ) (hOne : clk 1=0) (hMul : ∀ x y,clk (x*y)=clk x+clk y)
include hOne hMul

private theorem clk_inv (x : G) : clk x⁻¹= -clk x := by
  have h := hMul x x⁻¹
  rw [mul_inv_cancel,hOne] at h
  omega

private theorem clk_natpow (x : G) (n : ℕ) : clk (x^n)=(n:ℤ)*clk x := by
  induction n with
  | zero => simp [hOne]
  | succ n ih => rw [pow_succ,hMul,ih,Nat.cast_succ]; ring

private def clockSubgroup : Subgroup G where
  carrier := {x | clk x=0}
  one_mem' := hOne
  mul_mem' := by intro x y hx hy; change clk (x*y)=0; rw [hMul,hx,hy,add_zero]
  inv_mem' := by intro x hx; change clk x⁻¹=0; rw [clk_inv clk hOne hMul,hx,neg_zero]

theorem conjugate_shift_iterate (A : G) (hA : clk A=1) (n : ℕ) (k : K clk) :
    ((((label clk hOne hMul A hA A 1 hA)^n) k).val)
      =(A^n)⁻¹*k.val*A^n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,Equiv.Perm.mul_apply,ih,pow_succ]
      change (A^n)⁻¹*(A^(-(1:ℤ))*k.val*A)*A^n = (A^n*A)⁻¹*k.val*(A^n*A)
      rw [zpow_neg_one]
      -- The natural power of A commutes with A and its inverse.
      rw [show A^n*A=A*A^n by rw [←pow_succ,←pow_succ']]
      group

theorem unit_shift_central_power [Fintype (K clk)] (A : G) (hA : clk A=1) :
    ∃ M : ℕ,0<M ∧ ∀ x : G,Commute (A^M) x := by
  let f := label clk hOne hMul A hA A 1 hA
  let M := orderOf f
  refine ⟨M,orderOf_pos f,?_⟩
  have hK (k : K clk) : Commute (A^M) k.val := by
    have H := conjugate_shift_iterate clk hOne hMul A hA M k
    change ((f^M) k).val=(A^M)⁻¹*k.val*A^M at H
    rw [show f^M=1 from pow_orderOf_eq_one f] at H
    change k.val=(A^M)⁻¹*k.val*A^M at H
    have J := congrArg (A^M*·) H
    change A^M*k.val=A^M*((A^M)⁻¹*k.val*A^M) at J
    have e : A^M*((A^M)⁻¹*k.val*A^M)=k.val*A^M := by group
    rw [e] at J
    exact J
  intro x
  obtain hpos|hneg := le_total 0 (clk x)
  · let r := (clk x).toNat
    have hr : (r:ℤ)=clk x := Int.toNat_of_nonneg hpos
    let k : K clk := ⟨(A^r)⁻¹*x,by rw [hMul,clk_inv clk hOne hMul,
      clk_natpow clk hOne hMul,hA,mul_one,hr,neg_add_cancel]⟩
    have he : x=A^r*k.val := by dsimp [k]; group
    rw [he]
    exact ((Commute.refl A).pow_pow M r).mul_right (hK k)
  · let r := (-clk x).toNat
    have hr : (r:ℤ)= -clk x := Int.toNat_of_nonneg (neg_nonneg.mpr hneg)
    let k : K clk := ⟨A^r*x,by rw [hMul,clk_natpow clk hOne hMul,hA,mul_one,hr,neg_add_cancel]⟩
    have he : x=(A^r)⁻¹*k.val := by dsimp [k]; group
    rw [he]
    exact (((Commute.refl A).pow_pow M r).inv_right).mul_right (hK k)

theorem label_power_is_central_shift [Fintype (K clk)]
    (A g : G) (hA : clk A=1) (d : ℕ) (hd : 0<d) (hg : clk g=d) :
    ∃ P L : ℕ,0<P ∧ 0<L ∧ g^P=A^L ∧ ∀ x : G,Commute (A^L) x := by
  obtain ⟨M,hM,hCent⟩ := unit_shift_central_power clk hOne hMul A hA
  let s := M*d
  have hS : 0<s := Nat.mul_pos hM hd
  have hAC (x : G) : Commute (A^s) x := by
    rw [show A^s=(A^M)^d from pow_mul A M d]
    exact (hCent x).pow_left _
  let F := clockSubgroup clk hOne hMul
  let b : F := ⟨(A^s)⁻¹*g^M,by
    change clk ((A^s)⁻¹*g^M)=0
    rw [hMul,clk_inv clk hOne hMul,clk_natpow clk hOne hMul,clk_natpow clk hOne hMul,hA,hg,mul_one]
    simp [s,Nat.cast_mul]⟩
  letI : Fintype F := (inferInstance : Fintype (K clk))
  let q := orderOf b
  have hq : 0<q := orderOf_pos b
  have hb : b.val^q=1 := by
    exact congrArg (fun x : F=>x.val) (pow_orderOf_eq_one b)
  have hG : g^M=A^s*b.val := by dsimp [b]; group
  refine ⟨M*q,s*q,Nat.mul_pos hM hq,Nat.mul_pos hS hq,?_,?_⟩
  · rw [pow_mul,pow_mul,hG,(hAC b.val).mul_pow,hb,mul_one]
  · intro x
    rw [pow_mul]
    exact (hAC x).pow_left _

#print axioms label_power_is_central_shift
end PeakFlat.ClockCentralPower
