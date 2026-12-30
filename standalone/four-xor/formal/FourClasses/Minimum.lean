module

public import FourClasses.Forward

@[expose] public section

/-!
# The two rank parameters and the exact minimum of the mixed image order

All minima take values in the natural numbers and record image orders:
rho is 2 to the power ρ, least is 2 to the power r_*.
-/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {A A' P Q : Pairing G}

def defect (D : Diagonal G) (P : Pairing G) : Pairing G :=
  P.comp D.M.toAddMonoidHom - (P.flip.comp D.M.toAddMonoidHom).flip

theorem defect_apply (D : Diagonal G) (P : Pairing G) (x y : G) :
    defect D P x y = P (D.M x) y - P x (D.M y) := rfl

theorem defect_zero : defect D P = 0 ↔ Balanced D P := by
  constructor
  · intro h x y
    exact sub_eq_zero.mp (DFunLike.congr_fun (DFunLike.congr_fun h x) y)
  · intro h
    exact AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => sub_eq_zero.mpr (h x y)

theorem defect_alternating (ha : Admissible D A) (hp : ∀ x y, alt P x y = A x y)
    (x : G) : defect D P x x = 0 := (hp (D.M x) x).trans (ha.2 x)

theorem cross_alt_iff (hp : ∀ x y, alt P x y = A x y) :
    (∀ x y, alt (cross D P Q) x y = defect D P x y) ↔
      ∀ x y, alt Q x y = A (D.M x) y := by
  have he (x y) : alt (cross D P Q) x y - defect D P x y =
      alt Q x y - A (D.M x) y := by
    rw [← hp, defect_apply, alt, cross_apply, cross_apply, alt, alt]
    abel
  constructor
  · intro h x y
    rw [← sub_eq_zero, ← he, h, sub_self]
  · intro h x y
    rw [← sub_eq_zero, he, h, sub_self]

theorem Kernel.zero (D : Diagonal G) : Kernel D 0 :=
  ⟨0,fun x y => by simp [alt],fun x y => by simp⟩

theorem Kernel.sub (ha : Kernel D A) (hb : Kernel D A') : Kernel D (A - A') := by
  obtain ⟨P,hp,he⟩ := ha
  obtain ⟨Q,hq,hf⟩ := hb
  refine ⟨P-Q, fun x y => ?_, fun x y => ?_⟩
  · simp only [AddMonoidHom.sub_apply, ← hp, ← hq, alt]
    abel
  · simp only [AddMonoidHom.sub_apply, he x y, hf x y]

theorem Kernel.reverse (ha : Kernel D (A - A')) : Kernel D (A' - A) := by
  simpa using (Kernel.zero D).sub ha

def rho (D : Diagonal G) (A : Pairing G) : ℕ :=
  sInf {m | ∃ P : Pairing G, (∀ x y, alt P x y = A x y) ∧ size (defect D P) = m}

def least (D : Diagonal G) (A : Pairing G) : ℕ :=
  sInf {m | ∃ B : Pairing G, Kernel D (A - B) ∧ size B = m}

theorem least_le (h : Kernel D (A - A')) : least D A ≤ size A' :=
  Nat.sInf_le (s := {m | ∃ B : Pairing G, Kernel D (A - B) ∧ size B = m}) ⟨A',h,rfl⟩

theorem least_spec (D : Diagonal G) (A : Pairing G) :
    ∃ B : Pairing G, Kernel D (A - B) ∧ size B = least D A := by
  apply Nat.sInf_mem (s := {m | ∃ B : Pairing G, Kernel D (A - B) ∧ size B = m})
  exact ⟨size A,A,by rw [sub_self]; exact Kernel.zero _,rfl⟩

theorem least_le_of_kernel (h : Kernel D (A - A')) : least D A ≤ least D A' := by
  obtain ⟨B,hb,he⟩ := least_spec D A'
  rw [← he]
  apply least_le
  simpa using h.sub hb.reverse

theorem least_congr (h : Kernel D (A - A')) : least D A = least D A' :=
  le_antisymm (least_le_of_kernel h) (least_le_of_kernel h.reverse)

theorem rho_le (D : Diagonal G) (hp : ∀ x y, alt P x y = A x y) :
    rho D A ≤ size (defect D P) :=
  Nat.sInf_le (s := {m | ∃ P : Pairing G, (∀ x y, alt P x y = A x y) ∧
    size (defect D P) = m}) ⟨P,hp,rfl⟩

variable [Finite G]

theorem rho_spec (ha : Admissible D A) :
    ∃ P : Pairing G, (∀ x y, alt P x y = A x y) ∧ size (defect D P) = rho D A := by
  obtain ⟨P,hp,_⟩ := half_polarization ha.1
  apply Nat.sInf_mem (s := {m | ∃ P : Pairing G, (∀ x y, alt P x y = A x y) ∧
    size (defect D P) = m})
  exact ⟨_,P,hp,rfl⟩

theorem rho_pos (ha : Admissible D A) : 0 < rho D A := by
  obtain ⟨P,_,he⟩ := rho_spec ha
  rw [← he]
  exact size_pos _

theorem rho_one_iff (ha : Admissible D A) : rho D A = 1 ↔ Kernel D A := by
  constructor
  · intro h
    obtain ⟨P,hp,he⟩ := rho_spec ha
    exact ⟨P,hp,defect_zero.mp ((size_eq_one_iff _).mp (he.trans h))⟩
  · rintro ⟨P,hp,hb⟩
    have hu := rho_le D hp
    rw [(size_eq_one_iff _).mpr (defect_zero.mpr hb)] at hu
    exact le_antisymm hu (rho_pos ha)

theorem rho_le_of_kernel (ha : Admissible D A) (h : Kernel D (A - A')) :
    rho D A' ≤ rho D A := by
  obtain ⟨P,hp,he⟩ := rho_spec ha
  obtain ⟨Q,hq,hb⟩ := h
  have hp' (x y) : alt (P-Q) x y = A' x y := by
    have k := hq x y
    simp only [AddMonoidHom.sub_apply, ← hp, alt] at k ⊢
    rw [← sub_eq_zero]
    apply Eq.trans _ (sub_eq_zero.mpr k.symm)
    abel
  have hf : defect D (P-Q) = defect D P := by
    ext x y
    simp only [defect_apply, AddMonoidHom.sub_apply, hb x y]
    abel
  simpa only [hf, he] using rho_le D hp'

theorem rho_congr (ha : Admissible D A) (h : Kernel D (A - A')) :
    rho D A = rho D A' := by
  have ha' : Admissible D A' := by simpa using ha.sub h.admissible
  exact le_antisymm (rho_le_of_kernel ha' h.reverse) (rho_le_of_kernel ha h)

theorem size_defect_le (D : Diagonal G) (P : Pairing G) :
    size (defect D P) ≤ size P ^ 2 := by
  have hu (B : Pairing G) : size (B.comp D.M.toAddMonoidHom) ≤ size B :=
    size_le D.M (fun _ _ h => h)
  unfold defect
  refine (size_sub_le _ _).trans ?_
  rw [size_flip, sq]
  exact Nat.mul_le_mul (hu _) ((hu _).trans_eq (size_flip P))

theorem rho_le_least (ha : Admissible D A) : rho D A ≤ least D A := by
  obtain ⟨B,hb,he⟩ := least_spec D A
  have h : Admissible D B := by simpa using ha.sub hb.admissible
  obtain ⟨P,hp,hc⟩ := half_polarization h.1
  rw [rho_congr ha hb, ← he, ← hc]
  exact (rho_le D hp).trans (size_defect_le D P)

theorem rho_cross_le (hp : ∀ x y, alt P x y = A x y)
    (hq : ∀ x y, alt Q x y = A (D.M x) y) :
    rho D A ≤ size (cross D P Q) ^ 2 :=
  (rho_le D hp).trans (size_alt_le ((cross_alt_iff hp).mpr hq))

theorem best_second (ha : Admissible D A) (hp : ∀ x y, alt P x y = A x y) :
    ∃ Q : Pairing G, (∀ x y, alt Q x y = A (D.M x) y) ∧
      size (cross D P Q) ^ 2 = size (defect D P) := by
  obtain ⟨F,hf,hc⟩ := half_polarization (defect_alternating ha hp)
  let Q : Pairing G := F + (P.flip.comp D.M.toAddMonoidHom).flip
  have he : cross D P Q = F := add_sub_cancel_right _ _
  refine ⟨Q,(cross_alt_iff hp).mp ?_,by rwa [he]⟩
  rwa [he]

theorem rho_cross_spec (ha : Admissible D A) :
    ∃ P Q : Pairing G, (∀ x y, alt P x y = A x y) ∧
      (∀ x y, alt Q x y = A (D.M x) y) ∧ size (cross D P Q) ^ 2 = rho D A := by
  obtain ⟨P,hp,he⟩ := rho_spec ha
  obtain ⟨Q,hq,hf⟩ := best_second ha hp
  exact ⟨P,Q,hp,hq,hf.trans he⟩

theorem Represents.change {s : G × G → Angle} (hs : Represents D A s) (h : Kernel D (A - A')) :
    Represents D A' s := by
  have ha' : Admissible D A' := by simpa using hs.admissible.sub h.admissible
  obtain ⟨t,ht,_⟩ := ha'.sign
  simpa using ht.local_add ((hs.equivalent_iff ht).mpr h)

omit [Finite G] in
theorem Represents.optimal [Fintype G] {s : G × G → Angle} (hs : Represents D A s)
    (hz : ∀ x, s x + s x = 0) :
    PerfectFor (Bool × Fin (least D A).sqrt) D.questions (fun x => cis (s x)) := by
  obtain ⟨B,hb,he⟩ := least_spec D A
  rw [← he]
  exact (hs.change hb).perfect hz

end FourClasses
end
