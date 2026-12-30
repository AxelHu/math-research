module

public import PricePolar.Generators

/-! The sum of all group elements annihilates the augmentation ideal. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]
variable {n d : ℕ}


variable [Fintype G]

def mass (R G : Type*) [CommRing R] [AddCommGroup G] [Fintype G] : Table R G :=
  ∑ x : G, pt R x

theorem pt_mass (v : G) : pt R v * mass R G = mass R G := by
  rw [mass,Finset.mul_sum]
  simp only [← pt_sum]
  exact Fintype.sum_equiv (Equiv.addLeft v) _ _ (fun _ => rfl)

theorem kill_mass {w : Table R G} (hw : w ∈ aug R G) : w * mass R G = 0 := by
  refine aug_ind (P := fun y => y * mass R G = 0) ?_ ?_ ?_ hw
  · intro a b ha hb
    rw [add_mul,ha,hb,add_zero]
  · intro c a ha
    rw [smul_mul_assoc,ha,smul_zero]
  · intro v
    rw [step,sub_mul,pt_mass,one_mul,sub_self]

def weight (R G : Type*) [CommRing R] [AddCommGroup G] [Fintype G] : Table R G :=
  (Fintype.card G : Table R G) - mass R G

theorem weight_aug : weight R G ∈ aug R G := by
  simp [mem_aug,weight,mass]

theorem mul_weight {x : Table R G} (hx : x ∈ aug R G) (r : ℕ) :
    x * weight R G ^ r = (Fintype.card G ^ r) • x := by
  induction r with
  | zero => simp
  | succ r ih =>
    unfold weight at ih ⊢
    rw [pow_succ',← mul_assoc,mul_sub,kill_mass hx,sub_zero,
      mul_comm x, mul_assoc,ih,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_pow,
      pow_succ',← mul_assoc]

end PhasePrices.Polar
