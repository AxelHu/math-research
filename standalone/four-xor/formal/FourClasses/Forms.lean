module

public import FourClasses.Basic

@[expose] public section

/-! # Recovering the unique alternating quadruple from cancellation -/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G]
variable {D : Diagonal G} {A : Pairing G} {B : Fin 4 → Pairing G}

theorem alternating_skew (ha : ∀ x, A x x = 0) (x y : G) : A x y = -A y x := by
  have h := ha (x+y)
  rw [map_add A, AddMonoidHom.add_apply, map_add, map_add, ha, ha, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem Admissible.balanced (ha : Admissible D A) : Balanced D A := by
  intro x y
  exact (alternating_skew (A := A.comp D.M.toAddMonoidHom) ha.2 x y).trans
    (alternating_skew ha.1 x (D.M y)).symm

theorem Admissible.sub {A' : Pairing G} (ha : Admissible D A) (hb : Admissible D A') :
    Admissible D (A-A') := by
  constructor
  · intro x
    simp [ha.1, hb.1]
  · intro x
    simp [ha.2, hb.2]

theorem Polarizes.first (hb : Polarizes D A B) (x y : G) : alt (B 0) x y = A x y :=
  hb 0 x y

theorem Polarizes.second (hb : Polarizes D A B) (x y : G) :
    alt (B 1) x y = A (D.M x) y := hb 1 x y

theorem Polarizes.admissible (hb : Polarizes D A B) : Admissible D A := by
  constructor
  · intro x
    rw [← hb.first]
    exact sub_self _
  · intro x
    rw [← hb.second]
    exact sub_self _

theorem Polarizes.compatible (hb : Polarizes D A B) : (D.table B).Compatible :=
  D.compatible (J := A) (K := A.comp D.M.toAddMonoidHom) (fun _ _ => rfl) hb.admissible.balanced hb

theorem recovered (hc : (D.table B).Compatible) : Polarizes D (skewPart (B 0)) B := by
  have hcross (x y : G) : alt (B 1) x y = alt (B 0) x (D.M y) := by
    have h := hc (R x) (S D y)
    change alt (B 0) x (-D.M y) + alt (B 1) x y =
      alt (B 2) (D.u (R x)) (D.u (S D y)) +
      alt (B 3) (D.v (R x)) (D.v (S D y)) at h
    simp only [uS, vR, ← skewPart_apply, map_neg, map_zero, AddMonoidHom.zero_apply,
      zero_add, neg_add_eq_zero] at h
    exact h.symm
  have hl (x y : G) : alt (B 1) x y = alt (B 0) (D.M x) y := by
    have h := hcross y x
    unfold alt at h ⊢
    rw [← neg_sub, h, neg_sub]
  intro i x y
  fin_cases i
  · rfl
  · exact hl x y
  · have h := hc (R x) (R y)
    change alt (B 0) x y + alt (B 1) x y =
      alt (B 2) (D.u (R x)) (D.u (R y)) +
      alt (B 3) (D.v (R x)) (D.v (R y)) at h
    rw [uR, uR, vR, vR, show alt (B 3) 0 0 = 0 from sub_self _, add_zero, hl] at h
    exact h.symm
  · have h := hc (S D x) (S D y)
    change alt (B 0) (-D.M x) (-D.M y) + alt (B 1) x y =
      alt (B 2) (D.u (S D x)) (D.u (S D y)) +
      alt (B 3) (D.v (S D x)) (D.v (S D y)) at h
    rw [uS, uS, vS, vS, show alt (B 2) 0 0 = 0 from sub_self _, zero_add, hl,
      ← skewPart_apply, map_neg (skewPart (B 0)), AddMonoidHom.neg_apply, map_neg, neg_neg] at h
    exact h.symm

theorem compatible_iff (D : Diagonal G) (B : Fin 4 → Pairing G) :
    (D.table B).Compatible ↔ ∃ A, Admissible D A ∧ Polarizes D A B :=
  ⟨fun hc => ⟨_, (recovered hc).admissible, recovered hc⟩, fun ⟨_,_,hb⟩ => hb.compatible⟩

theorem forms_value (ha : Admissible D A) (i : Fin 4) (x y : G) :
    D.forms A (A.comp D.M.toAddMonoidHom) i x y =
      A (![x,D.M x,D.U x,D.M (D.U x)] i) y := by
  fin_cases i
  · rfl
  · rfl
  · change A x y + A (D.M x) y = A (D.U x) y
    rw [D.hU, map_add, AddMonoidHom.add_apply]
  · change A (D.M x) (D.M y) + A (D.M x) y = A (D.M (D.U x)) y
    rw [D.hU, map_add, map_add, AddMonoidHom.add_apply, ha.balanced (D.M x), add_comm]

theorem Kernel.admissible (h : Kernel D A) : Admissible D A := by
  obtain ⟨P,hp,hd⟩ := h
  exact ⟨fun x => by rw [← hp]; exact sub_self _, fun x => by rw [← hp, alt, hd, sub_self]⟩

theorem Admissible.two (h : Admissible D A) : Kernel D (A+A) := by
  refine ⟨A,fun x y => ?_, h.balanced⟩
  rw [alt, AddMonoidHom.add_apply, AddMonoidHom.add_apply, sub_eq_add_neg,
    ← alternating_skew h.1]

end FourClasses
end
