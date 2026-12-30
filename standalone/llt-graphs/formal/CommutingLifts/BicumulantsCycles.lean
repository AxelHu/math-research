module
public import CommutingLifts.BicumulantsDilate

/-!
# Cyclic packets constructed directly from divisibility of fiber sizes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Restrictions
namespace Cycles
variable {C K : Type*} [Fintype C] [Field K]

theorem rotate {d : ℕ} {ζ : K} (hz : IsPrimitiveRoot ζ d) (i : Fin d) :
    ζ ^ (finRotate d i).val = ζ * ζ ^ i.val := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    rw [finRotate_apply,Fin.val_add_one]
    split
    · rename_i h
      rw [pow_zero,h,Fin.val_last,← pow_succ',hz.pow_eq_one]
    · rw [pow_succ']

theorem one_fiber {d : ℕ} (hd : 0 < d) (h : d ∣ Fintype.card C) (ζ : K)
    (hz : IsPrimitiveRoot ζ d) :
    ∃ u : C → K, ∃ σ : Perm C, (∀ i, u i ≠ 0) ∧ (∀ i, u (σ i) = ζ * u i) := by
  obtain ⟨k,hk⟩ := h
  let e : C ≃ Fin d × Fin k := Fintype.equivOfCardEq (by simp [hk])
  let τ := Equiv.prodCongr (finRotate d) (Equiv.refl (Fin k))
  refine ⟨fun i => ζ ^ (e i).1.val,(e.trans τ).trans e.symm,fun _ =>
    pow_ne_zero _ (hz.ne_zero hd.ne'),fun i => ?_⟩
  simp only [Equiv.trans_apply,e.apply_symm_apply]
  exact rotate hz (e i).1

omit [Fintype C] in
theorem fibers {G : Type*} (key : C → G) (z : G → K)
    (h : ∀ g, ∃ u : {i // key i = g} → K, ∃ σ : Perm {i // key i = g},
      (∀ i, u i ≠ 0) ∧ (∀ i, u (σ i) = z g * u i)) :
    ∃ u : C → K, ∃ σ : Perm C,
      (∀ i, u i ≠ 0) ∧ (∀ i, key (σ i) = key i) ∧ ∀ i, u (σ i) = z (key i) * u i := by
  choose f τ hn hr using h
  let e := Equiv.sigmaFiberEquiv key
  let g (i : Σ a, {i // key i = a}) := f i.1 i.2
  let π := Perm.sigmaCongrRight τ
  refine ⟨g ∘ e.symm, (e.symm.trans π).trans e,fun _ => hn _ _,?_,?_⟩
  · intro i
    change key (e (π (e.symm i))) = key i
    exact (τ (key i) ⟨i,rfl⟩).property
  · intro i
    simp only [Function.comp_apply,Equiv.trans_apply,e.symm_apply_apply]
    exact hr (key i) ⟨i,rfl⟩

variable {s : ℕ} (A : Scale s) (c : C → Clr s) (ht : C → ℕ)

def admissible : Prop :=
  ∀ i : Fin s, ∀ l : ℕ, A.order i ∣ #{j | c j = some i ∧ ht j = l}

def root (ζ : Fin s → K) : Clr s → K
  | none => 1
  | some i => ζ i

theorem rotations (h : admissible A c ht) (ζ : Fin s → K)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (A.order i)) :
    ∃ u : C → K, ∃ σ : Perm C, (∀ i, u i ≠ 0) ∧
      (∀ i, (c (σ i),ht (σ i)) = (c i,ht i)) ∧
      ∀ i, u (σ i) = root ζ (c i) * u i := by
  apply fibers (fun i => (c i,ht i)) (fun g => root ζ g.1)
  rintro ⟨_|k,l⟩
  · exact ⟨fun _ => 1,Equiv.refl _,fun _ => one_ne_zero,fun _ => (one_mul _).symm⟩
  · apply one_fiber (A.pos k) _ _ (hz k)
    rw [Fintype.card_subtype]
    convert h k l using 1
    congr 1

theorem individual (h : admissible A c ht) (ζ : Fin s → K)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (A.order i)) :
    ∃ u : C → K, (∀ i, u i ≠ 0) ∧ ∀ k, ∃ π : Perm C, (∀ i, c (π i) = c i) ∧
      (∀ i, ht (π i) = ht i) ∧
        ∀ i, u (π i) = root (Scale.pulse k (ζ k)) (c i) * u i := by
  obtain ⟨u,σ,hu,hc,hr⟩ := rotations A c ht h ζ hz
  refine ⟨u,hu,fun k => ?_⟩
  let f (i) := if c i = some k then σ i else i
  have hkeep (i) : (c (f i),ht (f i)) = (c i,ht i) := by
    unfold f
    split
    · exact hc i
    · rfl
  have hi : Function.Injective f := by
    intro i j he
    have he' : c i = c j := by
      rw [← show c (f i) = c i from congrArg Prod.fst (hkeep i),
        ← show c (f j) = c j from congrArg Prod.fst (hkeep j),he]
    unfold f at he
    rw [he'] at he
    split at he
    · exact σ.injective he
    · exact he
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),
    fun i => congrArg Prod.fst (hkeep i),fun i => congrArg Prod.snd (hkeep i),fun i => ?_⟩
  change u (f i) = _
  unfold f
  split
  · rename_i he
    rw [hr,he]
    simp [root,Scale.pulse]
  · rename_i hn
    cases he : c i with
    | none => simp [root]
    | some j =>
      have hj : j ≠ k := fun e => hn (e ▸ he)
      simp [root,Scale.pulse,hj]

end Cycles

end Bicumulants

end
end CommutingLifts
