module

public import PricePlane.Sparse

/-!
# Exact three-station copy operation

Each local filter is a coordinate restriction along an explicit injection,
hence contractive. The input already contains two copies of a, together
with independent EPRs on AC and BC. The output contains a third copy of
a and an independent three-party diagonal tag of the size of the code.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real

theorem restriction_bound {X Y V : Type*} [Fintype X] [Fintype Y] [NormedAddCommGroup V]
    (e : X ↪ Y) (v : Y → V) : ∑ x, ‖v (e x)‖^2 ≤ ∑ y, ‖v y‖^2 := by
  rw [← Finset.sum_map Finset.univ e (fun y => ‖v y‖^2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

namespace Sparse

variable {Q : ℕ} (D : Sparse Q)
abbrev Output := Fin Q × Fin D.size

def left (x : D.Output) : Fin (4*Q) :=
  ⟨x.1.val+D.val x.2,by have := D.lt x.2; omega⟩

def right (x : D.Output) : Fin (4*Q) :=
  ⟨x.1.val+2*D.val x.2,by have := D.lt x.2; omega⟩

def atA : D.Output ↪ Fin Q × Fin (4*Q) where
  toFun x := (x.1,D.left x)
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have he : a.val+D.val i = a.val+D.val j := congrArg Fin.val h
    rw [D.unique (Nat.add_left_cancel he)]

def atB : D.Output ↪ Fin Q × Fin (4*Q) where
  toFun x := (x.1,D.right x)
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have he : a.val+2*D.val i = a.val+2*D.val j := congrArg Fin.val h
    rw [D.unique (show D.val i = D.val j by omega)]

def atC : D.Output ↪ Fin (4*Q) × Fin (4*Q) where
  toFun x := (D.left x,D.right x)
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have h3 : a.val+D.val i = b.val+D.val j := congrArg Fin.val h1
    have h4 : a.val+2*D.val i = b.val+2*D.val j := congrArg Fin.val h2
    rw [D.unique (show D.val i = D.val j by omega),show a = b by omega]

theorem support (x y z : D.Output) :
    (x.1 = y.1 ∧ D.left x = D.left z ∧ D.right y = D.right z) ↔ x = y ∧ x = z := by
  constructor
  · rcases x with ⟨a,i⟩
    rcases y with ⟨b,j⟩
    rcases z with ⟨c,l⟩
    rintro ⟨rfl,h1,h2⟩
    have h3 : a.val+D.val i = c.val+D.val l := congrArg Fin.val h1
    have h4 : a.val+2*D.val j = c.val+2*D.val l := congrArg Fin.val h2
    have hi : i = l := D.noAP i j l (by omega)
    subst l
    rw [D.unique (show D.val i = D.val j by omega),show a = c by omega]
    simp
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

def input (u : Fin Q → V) (x y : Fin Q × Fin (4*Q)) (z : Fin (4*Q) × Fin (4*Q)) :=
  if x.1 = y.1 ∧ x.2 = z.1 ∧ y.2 = z.2 then (1/(4*(Q : ℝ))) • u x.1 else 0

def target (u : Fin Q → V) (x y z : D.Output) :=
  if x = y ∧ x = z then (1/√(D.size : ℝ)) • u x.1 else 0

theorem copy (hd : 0 < D.size) (u : Fin Q → V) (x y z : D.Output) :
    input u (D.atA x) (D.atB y) (D.atC z) =
      (√(D.size : ℝ)/(4*(Q : ℝ))) • D.target u x y z := by
  change (if x.1 = y.1 ∧ D.left x = D.left z ∧ D.right y = D.right z then
    (1/(4*(Q : ℝ))) • u x.1 else 0) = _
  simp only [D.support,target]
  split
  · rw [← mul_smul,div_mul_eq_mul_div,mul_div_cancel₀ _ (by positivity)]
  · rw [smul_zero]

end Sparse
end PhasePrices.Plane
