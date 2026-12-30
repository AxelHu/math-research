module

public import FourClasses.Elementary

@[expose] public section

/-!
# Removing an arbitrary odd cofactor

If rm kills G and m is odd, restriction to G[r] preserves both rank
minima and detects the entire obstruction. No coprimality of r and m
is necessary. Taking r = 2 proves vanishing whenever 4 does not divide
a group annihilator.
-/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {A : Pairing G}

theorem Kernel.nsmul (h : Kernel D A) (n : ℕ) : Kernel D (n • A) := by
  induction n with
  | zero => rw [zero_smul]; exact Kernel.zero _
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem Admissible.odd_multiple (ha : Admissible D A) {m : ℕ} (hm : Odd m) :
    Kernel D (m • A - A) := by
  obtain ⟨n,rfl⟩ := hm
  rw [add_smul, one_smul, add_sub_cancel_right, mul_comm, mul_smul, two_nsmul]
  exact ha.two.nsmul n

def killed (r : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (r • AddMonoidHom.id G).ker

theorem killed_eq {r : ℕ} (x : killed r G) : r • (x : G) = 0 := x.property

def restrictEquiv (r : ℕ) (e : G ≃+ G) : killed r G ≃+ killed r G where
  toFun x := ⟨e x,by change r • e (x : G) = 0; rw [← map_nsmul,killed_eq,map_zero]⟩
  invFun x := ⟨e.symm x,by change r • e.symm (x : G) = 0; rw [← map_nsmul,killed_eq,map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add e (x : G) (y : G))

def part (r : ℕ) (D : Diagonal G) : Diagonal (killed r G) :=
  ⟨restrictEquiv r D.M, restrictEquiv r D.U,fun x => Subtype.ext (D.hU x)⟩

theorem inclusion (r : ℕ) (D : Diagonal G) :
    Intertwines (part r D) D (killed r G).subtype := fun _ => rfl

variable {r m : ℕ}

def toPart (hz : ∀ x : G, (r * m) • x = 0) : G →+ killed r G :=
  (m • AddMonoidHom.id G).codRestrict (killed r G) (by
    intro x
    change r • m • x = 0
    rw [← mul_smul,hz])

theorem toPart_intertwines (D : Diagonal G) (hz : ∀ x : G, (r * m) • x = 0) :
    Intertwines D (part r D) (toPart hz) := fun x => Subtype.ext (map_nsmul D.M m x).symm

theorem odd_pull (ha : Admissible D A) (hm : Odd m) (hz : ∀ x : G, (r * m) • x = 0) :
    Kernel D (pull (pull A (killed r G).subtype) (toPart hz) - A) := by
  have he : pull (pull A (killed r G).subtype) (toPart hz) = (m*m) • A := by
    ext x y
    change A (m • x) (m • y) = _
    rw [map_nsmul,AddMonoidHom.nsmul_apply,map_nsmul,AddMonoidHom.nsmul_apply,
      AddMonoidHom.nsmul_apply,mul_smul]
  rw [he]
  exact ha.odd_multiple (hm.mul hm)

theorem part_kernel_iff (ha : Admissible D A) (hm : Odd m)
    (hz : ∀ x : G, (r*m) • x = 0) :
    Kernel (part r D) (pull A (killed r G).subtype) ↔ Kernel D A := by
  refine ⟨fun h => ?_, (inclusion r D).kernel⟩
  simpa using ((toPart_intertwines D hz).kernel h).sub (odd_pull ha hm hz)

variable [Finite G]

theorem part_minima (ha : Admissible D A) (hm : Odd m) (hz : ∀ x : G, (r*m) • x = 0) :
    rho (part r D) (pull A (killed r G).subtype) = rho D A ∧
    least (part r D) (pull A (killed r G).subtype) = least D A := by
  have hi := inclusion r D
  have hf := toPart_intertwines D hz
  have he := (odd_pull ha hm hz).reverse
  refine ⟨le_antisymm (hi.rho_le ha) ?_, le_antisymm (hi.least_le _) ?_⟩
  · rw [rho_congr ha he]
    exact hf.rho_le (hi.admissible ha)
  · rw [least_congr he]
    exact hf.least_le _

theorem Admissible.no_four (ha : Admissible D A) (hm : ¬ 4 ∣ m)
    (hz : ∀ x : G, m • x = 0) : Kernel D A := by
  rcases Nat.even_or_odd m with h|h
  · obtain ⟨n,hn⟩ := h
    have he : m = 2*n := by omega
    have ho : Odd n := by rw [Nat.odd_iff]; omega
    rw [he] at hz
    apply (part_kernel_iff ha ho hz).mp
    exact ((inclusion 2 D).admissible ha).prime_exponent Nat.prime_two
      (fun x => Subtype.ext ((map_nsmul (killed 2 G).subtype 2 x).trans (killed_eq x)))
  · exact ha.odd_exponent h hz

theorem Admissible.squarefree (ha : Admissible D A) (hm : Squarefree m)
    (hz : ∀ x : G, m • x = 0) : Kernel D A :=
  ha.no_four (Nat.squarefree_iff_prime_squarefree.mp hm 2 Nat.prime_two) hz

end FourClasses
end
