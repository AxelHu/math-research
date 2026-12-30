module

public import FourClasses.Local

@[expose] public section

/-! # Exact kernel of the assignment to local phase classes -/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G]
variable {D : Diagonal G} {A P Q : Pairing G} {B : Fin 4 → Pairing G}
variable {q : G × G → Angle}

def cross (D : Diagonal G) (P Q : Pairing G) : Pairing G :=
  Q - (P.flip.comp D.M.toAddMonoidHom).flip

theorem cross_apply (D : Diagonal G) (P Q : Pairing G) (x y : G) :
    cross D P Q x y = Q x y - P x (D.M y) := rfl

theorem total_cross (D : Diagonal G) (B : Fin 4 → Pairing G) (x y : G) :
    (D.table B).total (R x) (S D y) = cross D (B 0) (B 1) x y := by
  rw [Table.total_four, cross_apply]
  change B 0 x (-D.M y) + B 1 x y - B 2 (D.u (R x)) (D.u (S D y)) -
    B 3 (D.v (R x)) (D.v (S D y)) = _
  rw [uS, vR, map_zero, map_zero, AddMonoidHom.zero_apply, map_neg]
  abel

theorem cross_local {f : Fin 4 → G → Angle}
    (he : ∀ x, q x = f 0 x.1 + f 1 x.2 + f 2 (D.u x) + f 3 (D.v x))
    (x y : G) : cob q (R x) (S D y) = cob (f 0) x (-D.M y) + cob (f 1) x y := by
  simp only [cob, he, map_add, uR, vR, uS, vS, map_zero,
    Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add]
  change f 0 x + f 1 x + f 2 x + f 3 0 + (f 0 (-D.M y) + f 1 y + f 2 0 + f 3 y)
    - (f 0 (x + -D.M y) + f 1 (x+y) + f 2 x + f 3 y) -
    (f 0 0 + f 1 0 + f 2 0 + f 3 0) = _
  abel

theorem polar_remove (P S : Pairing G) (hs : ∀ x y, S x y = S y x) (x y : G) :
    alt (P-S) x y = alt P x y := by
  simp only [alt, AddMonoidHom.sub_apply, hs x y]
  abel

theorem cross_zero_balanced (hp : ∀ x y, alt P x y = A x y)
    (hq : ∀ x y, alt Q x y = A (D.M x) y)
    (h : ∀ x y, cross D P Q x y = 0) : Balanced D P := by
  have hz (x y) : Q x y = P x (D.M y) := sub_eq_zero.mp (h x y)
  intro x y
  have he := hq x y
  rw [← hp, alt, alt, hz, hz] at he
  exact (sub_left_inj.mp he).symm

theorem kernel_of_local [Finite G] (hb : Polarizes D A B)
    (hq : Refines (D.table B).total q) (hl : Local D q) : Kernel D A := by
  obtain ⟨f,hf⟩ := hl
  let L (i : Fin 4) := polar (f i) (local_third hq hf i)
  have symm (i x y) : L i x y = L i y x := cob_comm (f i) x y
  have hp (x y) : alt (B 0-L 0) x y = A x y :=
    (polar_remove _ _ (symm 0) x y).trans (hb.first x y)
  have hk (x y) : alt (B 1-L 1) x y = A (D.M x) y :=
    (polar_remove _ _ (symm 1) x y).trans (hb.second x y)
  refine ⟨_,hp,cross_zero_balanced hp hk (fun x y => ?_)⟩
  have he := cob_refines hq (R x) (S D y)
  rw [cross_local hf, total_cross, cross_apply] at he
  change L 0 x (-D.M y) + L 1 x y = _ at he
  rw [map_neg] at he
  simp only [cross_apply, AddMonoidHom.sub_apply]
  apply Eq.trans _ (sub_eq_zero.mpr he.symm)
  abel

theorem symmetric_diff {P Q : Pairing G}
    (h : ∀ x y, alt P x y = alt Q x y) (x y : G) :
    (P-Q : Pairing G) x y = (P-Q : Pairing G) y x := by
  simp only [AddMonoidHom.sub_apply]
  rw [← sub_eq_zero]
  apply Eq.trans _ (sub_eq_zero.mpr (h x y))
  unfold alt
  abel

theorem local_of_kernel (hb : Polarizes D A B)
    (hq : Refines (D.table B).total q) (hk : Kernel D A) : Local D q := by
  obtain ⟨P,hp,hd⟩ := hk
  let Q : Pairing G := (P.flip.comp D.M.toAddMonoidHom).flip
  have eq (x y) : Q x y = P x (D.M y) := rfl
  have hk' (x y) : alt Q x y = A (D.M x) y := by
    rw [← hp, alt, alt, eq, eq, hd]
  obtain ⟨f,hf⟩ := exists_refinement (B 0 - P)
    (symmetric_diff fun x y => (hb.first x y).trans (hp x y).symm)
  obtain ⟨g,hg⟩ := exists_refinement (B 1 - Q)
    (symmetric_diff fun x y => (hb.second x y).trans (hk' x y).symm)
  let t (x : G × G) := q x - f x.1 - g x.2
  have ht (x y : G) : t (R x + S D y) = t (R x) + t (S D y) := by
    have hw := hq (R x) (S D y)
    rw [total_cross, cross_apply] at hw
    have h₁ := hf x (-D.M y)
    have h₂ := hg x y
    simp only [AddMonoidHom.sub_apply, map_neg, eq] at h₁ h₂
    change q (R x + S D y) - f (x + -D.M y) - g (x+y) =
      q (R x) - f x - g x + (q (S D y) - f (-D.M y) - g y)
    rw [eq_sub_of_add_eq hw.symm, eq_sub_of_add_eq h₁.symm, eq_sub_of_add_eq h₂.symm]
    abel
  refine ⟨![f,g,fun u => t (R u), fun v => t (S D v)],fun x => ?_⟩
  change q x = f x.1 + g x.2 + t (R (D.u x)) + t (S D (D.v x))
  rw [add_assoc, ← ht, decompose]
  unfold t
  abel

theorem kernel_iff [Finite G] (hb : Polarizes D A B)
    (hq : Refines (D.table B).total q) : Local D q ↔ Kernel D A :=
  ⟨kernel_of_local hb hq,local_of_kernel hb hq⟩

end FourClasses
end
