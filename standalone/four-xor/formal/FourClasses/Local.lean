module

public import FourClasses.Forms

@[expose] public section

/-!
# Third differences of a local factor

At a fixed player, lift the three increments while setting a different
other question to zero each time. This proves that even an arbitrary local
factor has biadditive normalized coboundary.
-/

noncomputable section
namespace FourClasses

open FourGame

variable {G X : Type*} [AddCommGroup G] [AddCommGroup X]

def cob (f : X → Angle) (x y : X) := f x + f y - f (x+y) - f 0

def third (f : X → Angle) (x y z : X) := cob f (x+y) z - cob f x z - cob f y z

theorem cob_refines {Q : Pairing X} {q : X → Angle} (hq : Refines Q q) (x y : X) :
    cob q x y = Q x y := by
  have hz := hq 0 0
  simp at hz
  rw [cob, hq, hz]
  abel

theorem third_refines {Q : Pairing X} {q : X → Angle} (hq : Refines Q q) (x y z : X) :
    third q x y z = 0 := by
  simp only [third, cob_refines hq, map_add Q, AddMonoidHom.add_apply]
  abel

theorem third_zero {f : X → Angle} {x y z : X} (h : x = 0 ∨ y = 0 ∨ z = 0) :
    third f x y z = 0 := by
  rcases h with rfl | rfl | rfl <;> simp [third, cob]

theorem cob_comm (f : X → Angle) (x y : X) : cob f x y = cob f y x := by
  simp only [cob, add_comm x y, add_comm (f x)]

def polar (f : X → Angle) (h : ∀ x y z, third f x y z = 0) : Pairing X := by
  have h₁ (x y z : X) : cob f (x+y) z = cob f x z + cob f y z :=
    sub_eq_iff_eq_add'.mp (sub_eq_zero.mp (h x y z))
  have h₂ (x y z : X) : cob f x (y+z) = cob f x y + cob f x z := by
    rw [cob_comm, h₁, cob_comm f y, cob_comm f z]
  exact AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (cob f x) (h₂ x))
    (fun x y => AddMonoidHom.ext (h₁ x y))

theorem polar_apply (f : X → Angle) (h : ∀ x y z, third f x y z = 0) (x y : X) :
    polar f h x y = cob f x y := rfl

theorem local_expansion {D : Diagonal G} {q : G × G → Angle}
    {f : Fin 4 → G → Angle} (B : Fin 4 → Pairing G)
    (he : ∀ x, q x = f 0 x.1 + f 1 x.2 + f 2 (D.u x) + f 3 (D.v x)) (x : G × G) :
    q x = ∑ i, f i ((D.table B).read i x) := by
  rw [Fin.sum_univ_four]
  exact he x

theorem third_sum (f : Fin 4 → G → Angle) (P : Fin 4 → X →+ G)
    (x y z : X) :
    third (fun t => ∑ i, f i (P i t)) x y z =
      ∑ i, third (f i) (P i x) (P i y) (P i z) := by
  simp only [third, cob, map_add, map_zero, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

theorem local_third [Finite G] {D : Diagonal G} {q : G × G → Angle}
    {Q : Pairing (G × G)} {f : Fin 4 → G → Angle} (hq : Refines Q q)
    (he : ∀ x, q x = f 0 x.1 + f 1 x.2 + f 2 (D.u x) + f 3 (D.v x))
    (i : Fin 4) (x y z : G) : third (f i) x y z = 0 := by
  let B : Fin 4 → Pairing G := 0
  let P := (D.table B).read
  have lift (j : Fin 4) (h : i ≠ j) (u : G) : ∃ a, P i a = u ∧ P j a = 0 := by
    obtain ⟨a,ha⟩ := (D.pair_bijective B h).2 (u,0)
    exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  have choose : ∃ a b c : G × G, P i a = x ∧ P i b = y ∧ P i c = z ∧
      ∀ j, j ≠ i → P j a = 0 ∨ P j b = 0 ∨ P j c = 0 := by
    have hidx : ∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
        ∀ t, t ≠ i → t = j ∨ t = k ∨ t = l := by
      fin_cases i <;> decide
    obtain ⟨j,k,l,hj,hk,hl,ht⟩ := hidx
    obtain ⟨a,ha,ha'⟩ := lift j hj x
    obtain ⟨b,hb,hb'⟩ := lift k hk y
    obtain ⟨c,hc,hc'⟩ := lift l hl z
    refine ⟨a,b,c,ha,hb,hc,fun t h => ?_⟩
    rcases ht t h with rfl | rfl | rfl
    · exact .inl ha'
    · exact .inr (.inl hb')
    · exact .inr (.inr hc')
  obtain ⟨a,b,c,ha,hb,hc,ht⟩ := choose
  have ht' := third_refines hq a b c
  have hf : q = fun t => ∑ j, f j (P j t) := funext (local_expansion B he)
  rw [hf, third_sum, Finset.sum_eq_single i, ha, hb, hc] at ht'
  · exact ht'
  · exact fun j _ hj => third_zero (ht j hj)
  · simp

end FourClasses
end
