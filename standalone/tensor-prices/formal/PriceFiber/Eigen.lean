module

public import PriceFiber.Parts
public import PriceWitt.Generate
public import PriceWitt.Congruence

/-! A generator on one scalar ray, with its cyclic eigenvalue. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p

def line (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : V) : K →+ V := AddMonoidHom.mk' (· • v) (fun x y => add_smul x y v)

def Gen (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    {V : Type*} [AddCommGroup V] [Module K V] (i : Fin a) (x : Table (WittVector p K) V) : Prop :=
  ∃ v : V, x = push (WittVector p K) (line K v) (Witt.theta p K (p^i.val))

omit [Fintype K] in
theorem push_line (L : V →ₗ[K] K) (v : V) :
    L.toAddMonoidHom.comp (line K v) = Witt.scale (L v) := by
  ext t
  change L (t • v) = L v * t
  rw [map_smul,smul_eq_mul,mul_comm]

variable {x : Table (WittVector p K) V} {M N : Marks a} {i : Fin a}

omit [NeZero a] in
theorem gen_aug (h : Gen p K i x) : x ∈ aug O V := by
  obtain ⟨v,rfl⟩ := h
  exact push_aug _ (Witt.theta_mem ..)

omit [NeZero a] in
theorem gen_scale (L : V →ₗ[K] K) (b : K) (h : Gen p K i x) :
    push O (Witt.scale b) (push O L.toAddMonoidHom x) =
      (χ b)^(p^i.val) • push O L.toAddMonoidHom x := by
  obtain ⟨v,rfl⟩ := h
  rw [push_push L.toAddMonoidHom,push_line]
  have he : 0 < p^i.val := pow_pos hp.out.pos _
  rw [Witt.eigen he,push_scale,Witt.eigen he,smul_comm]

omit [NeZero a] in
theorem word_aug (h : Word (Gen p K (V:=V)) M x) (hm : 0 < size M) : x ∈ aug O V := by
  cases h with
  | nil => simp at hm
  | snoc _ e => exact Ideal.mul_mem_left _ _ (gen_aug e)

theorem word_scale (L : V →ₗ[K] K) (b : K) (h : Word (Gen p K (V:=V)) M x) :
    push O (Witt.scale b) (push O L.toAddMonoidHom x) =
      (χ b)^(value p M 0) • push O L.toAddMonoidHom x := by
  induction h with
  | nil => simp
  | snoc _ e ih =>
    rw [map_mul,map_mul,ih,gen_scale _ _ e]
    simp only [value_add,value_mark,sub_zero,mul_one,pow_add,mul_smul,smul_mul_assoc,
      mul_smul_comm]
    exact smul_comm _ _ _

end PhasePrices.Fiber
