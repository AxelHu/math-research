module

public import PhaseRigidity.Support

@[expose] public section

/-!
# Monomial certificates between different supports

Global rescaling is harmless if there is a participant to carry the
constant phase. The condition below is used on the doubled alphabet.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor
open scoped ComplexConjugate

variable {K D X Y : Type*} [Fintype K]

structure Bijection (R : K → X → D) (S : K → Y → D) (f : X → ℂ) (g : Y → ℂ) where
  perm : X ≃ Y
  localPerm : K → D ≃ D
  phase : K → D → ℂ
  norm : ∀ j a, ‖phase j a‖ = 1
  read : ∀ j x, S j (perm x) = localPerm j (R j x)
  weight : ∀ x, f x * ∏ j, phase j (R j x) = g (perm x)

variable {R : K → X → D} {S : K → Y → D} {f : X → ℂ} {g : Y → ℂ} {c : ℂ}

def Bijection.restrict (m : Bijection R S f g) (a : X ≃ Y) (b : K → D ≃ D)
    (h : ∀ j x, S j (a x) = b j (R j x)) : Monomial R f (fun x => g (a x)) where
  perm := m.perm.trans a.symm
  localPerm j := (m.localPerm j).trans (b j).symm
  phase := m.phase
  norm := m.norm
  read j x := by
    apply (b j).injective
    simp [← h,m.read]
  weight x := by simp [m.weight]

def Bijection.extend (a : X ≃ Y) (b : K → D ≃ D)
    (h : ∀ j x, S j (a x) = b j (R j x)) (m : Monomial R f (fun x => g (a x))) :
    Bijection R S f g where
  perm := m.perm.trans a
  localPerm j := (m.localPerm j).trans (b j)
  phase := m.phase
  norm := m.norm
  read j x := by simp [h,m.read]
  weight := m.weight

variable [Fintype X] [Fintype Y] [Fintype D]

theorem Bijection.transfer (m : Bijection R S f g) : Transfer R S f g 1 := by
  classical
  refine ⟨monomial m.localPerm m.phase,unitary_monomial _ _ m.norm,fun z => ?_⟩
  rw [one_mul]
  unfold expand
  refine Fintype.sum_equiv m.perm _ _ fun x => ?_
  rw [← m.weight]
  simp only [monomial,identity,m.read,Finset.prod_ite_zero,Finset.prod_const_one,mul_ite,
    mul_one,mul_zero]

variable [Nonempty K] [Nonempty X] [Nonempty Y]

theorem Transfer.bijection (h : Transfer (repeatRead R) (repeatRead S) f g c) (hc : c ≠ 0)
    (hr : Function.Injective (word R)) (hs : Function.Injective (word S))
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ y, ‖g y‖ = 1) :
    Nonempty (Bijection (repeatRead R) (repeatRead S) f g) := by
  classical
  have hnorm := h.norm_eq_one hc hr hs hf hg
  have hcard := le_antisymm (h.card_le hr hs hf hg hnorm)
    ((h.symm hc).card_le hs hr hg hf (by simp [hnorm]))
  obtain ⟨U,hu,h⟩ := h
  choose e he using fun j : K => support_permutation hu (j,true)
  let out (x : X) (j : K) := e j (R j x)
  have hn (x : X) : half R U true x (out x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => he j (R j x)
  have hsupp (x : X) := support_saturation hr hs hf hg hnorm hu h (hn x)
  choose σ hσ using fun x => (hsupp x).2
  have hinj : Function.Injective σ := by
    intro x y hxy
    have hout : out x = out y := by rw [hσ,hxy,← hσ]
    exact hr (funext fun j => (e j).injective (congrFun hout j))
  let s := Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hinj,hcard⟩)
  obtain ⟨k⟩ := ‹Nonempty K›
  let a (j : K) (t : D) := U (j,true) (e j t) t / conj (U (j,false) (e j t) t)
  let w (j : K × Bool) (t : D) :=
    if j.2 then unitPart (a j.1 t) else if j.1 = k then c⁻¹ else 1
  refine ⟨s,fun j => e j.1,w,?_,fun j x => congrFun (hσ x).symm j.1,?_⟩
  · rintro ⟨j,_|_⟩ t
    · by_cases he : j = k <;> simp [w,he,hnorm]
    simp [w,norm_unitPart]
  intro x
  have hx := dual_tight hr hs hf hg hnorm hu h x (out x)
  have ht : target S g (out x) = g (s x) := by rw [hσ,target_on S g hs]; rfl
  rw [ht] at hx
  have hprod : c⁻¹ * f x * ∏ j, unitPart (a j (R j x)) = g (s x) := by
    apply unitPart_product _ (by simp [hnorm,hf]) (hg (s x))
    simp only [a,Finset.prod_div_distrib,← map_prod]
    change c⁻¹ * f x * (half R U true x (out x) / conj (half R U false x (out x))) = _
    rw [← mul_div_assoc,div_eq_iff ((map_ne_zero (starRingEnd ℂ)).mpr (hsupp x).1)]
    exact hx
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,repeatRead,w,ite_true,
    Bool.false_eq_true,ite_false,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ k),← hprod]
  ring

end PhaseRigidity
