module
public import CommutingLifts.CumulantsDifference

/-!
# Contraction of the Möbius-weighted sums without any division
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

open Polynomial Stock Alternant Finset
attribute [local instance] ChainWeight.partType
variable {l : ℕ}

namespace Plan

variable (P : g.Plan s n) {t m : ℕ} {Z : g.Plan t m}

theorem pullback_weight {q : Clr s → Clr t} (hs : Function.Surjective q) (η : Part t) :
    Series.mu (Setoid.comap q η) = Series.mu η := by
  let f : Quotient (Setoid.comap q η) → Quotient η := Quotient.map q (fun _ _ h => h)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
      exact fun he => Quotient.sound (show η (q x) (q y) from Quotient.exact he)
    · intro a
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨Quotient.mk _ x,rfl⟩
  simp only [Series.mu,Restrictions.blocks,Fintype.card_congr (Equiv.ofBijective f hf)]

theorem differences_weighted (h : P.Contracts Z) (u : V → Fin l) :
    difference (fun x => (P.atV x).weighted u) =
      (X-1)^n * (Z.atV (final m)).weighted u := by
  obtain ⟨q,hs,_,hc,hb,he,hmin⟩ := P.contract h
  let r := Function.surjInv hs
  have hr : Function.RightInverse r q := Function.rightInverse_surjInv hs
  unfold weighted
  rw [difference_sum,mul_sum]
  have hz (π : Part s) :
      difference (fun x => Series.mu π • (P.atV x).value π u) =
        if P.connected_blocks π then
          (X-1)^n * (Series.mu π • (P.atV (final n)).value π u) else 0 := by
    have hh := difference_map (Series.mu π • AddMonoidHom.id ℤ[X])
      (fun x => (P.atV x).value π u)
    rw [difference_value] at hh
    refine hh.trans ?_
    simp only [AddMonoidHom.smul_apply,AddMonoidHom.id_apply]
    split <;> simp only [mul_smul_comm,smul_zero]
  simp_rw [hz]
  rw [← sum_filter]
  symm
  refine sum_bij (fun η _ => Setoid.comap q η) ?_
    (fun _ _ _ _ e => Setoid.comap_injective q hs e) ?_ ?_
  · intro η _
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    exact (show η (q _) (q _) from by rw [show q _ = q _ from he i])
  · intro π hπ
    have h₁ (x) : π x (r (q x)) := hmin π (mem_filter.mp hπ).2 (hr _).symm
    refine ⟨Setoid.comap r π,mem_univ _,Setoid.ext fun a b => ?_⟩
    exact ⟨fun hab => π.trans (π.trans (h₁ a) hab) (π.symm (h₁ b)),
      fun hab => π.trans (π.trans (π.symm (h₁ a)) hab) (h₁ b)⟩
  · intro η _
    rw [pullback_weight hs]
    have ht : (Z.atV (final m)).total η u =
        (P.atV (final n)).total (Setoid.comap q η) u := by
      simp only [total,atV,hc,hb,Function.comp_apply]
      exact sum_congr rfl (fun _ _ => if_congr Iff.rfl rfl rfl)
    simp only [value,ht]

theorem differences_raw (h : P.Contracts Z) (l : ℕ) :
    difference (fun x => (P.atV x).rawLLT l) =
      MvPolynomial.C ((X-1)^n : ℤ[X]) * (Z.atV (final m)).rawLLT l := by
  let _ : DecidableEq V := Classical.typeDecidableEq V
  simp only [raw_eq,Alternant.enumerate]
  rw [difference_sum,mul_sum]
  refine sum_congr rfl ?_
  intro u _
  have hh := difference_map (MvPolynomial.monomial (expVec (freq u))).toAddMonoidHom
    (fun x => (P.atV x).weighted u)
  rw [P.differences_weighted h] at hh
  rw [MvPolynomial.C_mul_monomial]
  exact hh

end Plan
end Grid

end Cumulants

end
end CommutingLifts
