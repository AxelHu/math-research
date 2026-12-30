module
public import PriceParity.ProbeTransport

@[expose] public section

/-!
# Product rule for all constrained probe counts
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {q a b : Code K I}

def Probe.first (p : Probe L q (a.sum b)) : Probe L q a := by
  have ht := p.tr.comp (transfer_inl L a.phase b.phase).symm
  have hs := (p.tr.small_other p.small).comp (LinearMap.inl K _ _)
  exact ⟨_,_,ht.symm.small_other hs,ht⟩

def Probe.second (p : Probe L q (a.sum b)) : Probe L q b := by
  have ht := p.tr.comp (transfer_inr L a.phase b.phase).symm
  have hs := (p.tr.small_other p.small).comp (LinearMap.inr K _ _)
  exact ⟨_,_,ht.symm.small_other hs,ht⟩

def Probe.join (p : Probe L q a) (r : Probe L q b) : Probe L q (a.sum b) := by
  refine ⟨p.into.prod r.into,p.back.coprod r.back,small_sum p.small r.small,?_⟩
  constructor
  intro W _ _ x y
  have he : post (p.back.coprod r.back) y = post p.back (fst y) + post r.back (snd y) := rfl
  erw [he,(r.tr.small_other r.small).act (snd y) |>.right]
  change polar (together a.phase b.phase) _ _ = _
  erw [polar_together]
  exact congrArg₂ (·+·) (p.tr.act x (fst y)) (r.tr.act x (snd y))

def probePair (L : J → I → K) (q a b : Code K I) :
    Probe L q (a.sum b) ≃ Probe L q a × Probe L q b where
  toFun p := (p.first,p.second)
  invFun u := u.1.join u.2
  left_inv p := by
    refine Probe.ext rfl ?_
    apply LinearMap.ext
    intro x
    change p.back ((x : a.space × b.space).1,0) + p.back (0,(x : a.space × b.space).2) = p.back x
    erw [← map_add]
    apply congrArg
    exact Prod.ext (add_zero _) (zero_add _)
  right_inv u := by
    apply Prod.ext
    · refine Probe.ext rfl ?_
      apply LinearMap.ext
      intro x
      change u.1.back x + u.2.back 0 = u.1.back x
      rw [map_zero,add_zero]
    refine Probe.ext rfl ?_
    apply LinearMap.ext
    intro y
    change u.1.back 0 + u.2.back y = u.2.back y
    rw [map_zero,zero_add]

lemma Probe.split (p : Probe L q (a.sum b)) (d : Defect q) :
    p.has d ↔ p.first.has d ∧ p.second.has d := by
  cases d with
  | inl v => exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩
  | inr U =>
    refine ⟨fun h => ⟨fun x => h (x,0),fun y => h (0,y)⟩,?_⟩
    rintro ⟨h,k⟩ ⟨x,y⟩
    have hh : p.back (x,0) + p.back (0,y) ∈ U.val := U.val.add_mem (h x) (k y)
    erw [← map_add,show ((x,0) : (a.sum b).space) + (0,y) = (x,y) from
      Prod.ext (add_zero _) (zero_add _)] at hh
    exact hh

theorem probes_mul (L : J → I → K) (q a b : Code K I) (s : Set (Defect q)) :
    probes L q (a.sum b) s = probes L q a s * probes L q b s := by
  unfold probes
  rw [← Nat.card_prod]
  apply Nat.card_congr
  apply Equiv.trans _ Equiv.subtypeProdEquivProd
  refine Equiv.subtypeEquiv (probePair L q a b) (fun p => ?_)
  simp only [Probe.split,forall_and]
  exact Iff.rfl


end
end PhasePrices.Parity
