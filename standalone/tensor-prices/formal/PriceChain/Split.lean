module
public import PriceChain.Phase

@[expose] public section

/-!
# Indecomposability

The proposed factors can be arbitrary functions. Their mixed tests
vanish, forcing the pencil to split. A nonzero final moment then
requires the entire dimension in one of the two summands.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {A : Series K E} {P : End K E} {n : ℕ}

def productPhase (f : Quadruple X → UnitAddCircle) (g : Quadruple Y → UnitAddCircle)
    (w : Quadruple (X × Y)) : UnitAddCircle :=
  f (fun i => (w i).1) + g (fun i => (w i).2)

lemma product_cross (f : Quadruple X → UnitAddCircle)
    (g : Quadruple Y → UnitAddCircle) (x : X) (y : Y) (j : Bool) :
    rectangle (productPhase f g) (leftSlot (x,0)) (rightSlot j (0,y)) 0 = 0 := by
  have h (v w : Quadruple (X × Y)) (hv : ∀ i, (v i).2 = 0) (hw : ∀ i, (w i).1 = 0) :
      rectangle (productPhase f g) v w 0 = 0 := by
    simp only [rectangle,add_zero,productPhase,Pi.add_apply,Prod.fst_add,Prod.snd_add,hv,hw,
      Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,zero_add]
    abel
  apply h
  · intro i; fin_cases i <;> simp [leftSlot]
  intro i; cases j <;> fin_cases i <;> simp [rightSlot]

lemma split_congruent {e : (X × Y) ≃ₗ[K] E} {B : Form K E}
    (hs : B.IsSymm) (hz : ∀ x y, B (e (x,0)) (e (0,y)) = 0) :
    ∃ (C : Form K X) (G : Form K Y), ∀ u v, B (e u) (e v) = block C G u v := by
  let a := e.toLinearMap.comp (LinearMap.inl K X Y)
  let b := e.toLinearMap.comp (LinearMap.inr K X Y)
  refine ⟨B.comp a a,B.comp b b,fun u v => ?_⟩
  have he (s : X × Y) : e s = e (s.1,0) + e (0,s.2) := by
    rw [← map_add]
    simp
  rw [he u,he v,map_add B,LinearMap.add_apply,map_add,map_add,
    hz,hs.eq (e (0,u.2)) (e (v.1,0)),hz,add_zero,zero_add]
  rfl

variable (p : ℕ) [Fact p.Prime] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    {ξ : K} {f : Quadruple X → UnitAddCircle} {g : Quadruple Y → UnitAddCircle}

lemma split_pencil (r : Regular A P n)
    (h : PhaseMatch ξ (productPhase f g) (chainPhase p A)) :
    ∃ (C D : Form K X) (G H : Form K Y),
      Congruent (block C G) (block D H) (A 0) (A 1) := by
  obtain ⟨e,he⟩ := h.rectangle p
  have hz (j : Bool) (x : X) (y : Y) : A (if j then 1 else 0) (e (x,0)) (e (0,y)) = 0 := by
    apply separate p
    intro a
    have hb := he (a • (x,0)) (0,y) j
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,
      show a • (x,(0 : Y)) = (a • x,0) from Prod.ext rfl (smul_zero a),
      product_cross] at hb
    rw [mul_zero,map_zero]
    exact ZMod.toAddCircle_injective p (hb.trans (map_zero _).symm)
  obtain ⟨C,G,hc⟩ := split_congruent (e := e) (r.symm_at 0) (hz false)
  obtain ⟨D,H,hd⟩ := split_congruent (e := e) (r.symm_at 1) (hz true)
  exact ⟨C,D,G,H,e,hc,hd⟩

variable [FiniteDimensional K X] [FiniteDimensional K Y]

theorem indecomposable (r : Regular A P n) (hd : finrank K E = n)
    (hl : A (n-1) ≠ 0) (h : PhaseMatch ξ (productPhase f g) (chainPhase p A)) :
    finrank K X = 0 ∨ finrank K Y = 0 := by
  obtain ⟨C,D,G,H,he⟩ := split_pencil p r h
  have hd' := he.choose.finrank_eq
  rw [finrank_prod,hd] at hd'
  have hm := r.recover.trans ((he.extract n).symm.trans (extract_join ..))
  by_cases hc : moments C D n (n-1) = 0
  · have hg : moments G H n (n-1) ≠ 0 := by
      intro hz
      apply hl
      obtain ⟨e,he'⟩ := hm
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      rw [← he',join,block_apply,hc,hz]
      simp
    have hh := (traceRecord G H n).nonzero hg (moments_stop G H n).choose_spec
    omega
  have hh := (traceRecord C D n).nonzero hc (moments_stop C D n).choose_spec
  omega

omit [Fact p.Prime] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] in
lemma last_nonzero {B : Series K (Vec K n)}
    (r : Regular B (shift K n) n) (hn : 0 < n) : B (n-1) ≠ 0 := by
  let i : Fin n := ⟨n-1,by omega⟩
  let u : Vec K n := Pi.single i 1
  intro hz
  have hu : (shift K n ^ (n-1)) u = 0 := by
    apply r.sep
    intro y
    rw [r.trajectory,hz]
    rfl
  have hb := (base_regular K n).trajectory u u (n-1)
  rw [hu,map_zero,LinearMap.zero_apply,show u = Pi.single i 1 from rfl,
    base_entry,ite_eq_left (by unfold i; dsimp; omega),one_mul] at hb
  exact zero_ne_one hb

theorem chain_indecomposable {B : Series K (Vec K n)}
    (r : Regular B (shift K n) n) (hn : 0 < n)
    (h : PhaseMatch ξ (productPhase f g) (chainPhase p B)) :
    finrank K X = 0 ∨ finrank K Y = 0 :=
  indecomposable p r ((finrank_pi K).trans (Fintype.card_fin n)) (last_nonzero r hn) h

end
end PhasePrices.Chain
