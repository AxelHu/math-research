module

public import PriceWeyr.Binary

/-!
# Pinning rows by genuine permutations

An idempotent row map describes a partition by choosing one representative
per class. A single permutation realizes all of its equality constraints
for every alphabet, by cycling independently on each fiber.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

universe u

private theorem cycle (H : Type*) [Finite H] :
    ∃ σ : Equiv.Perm H, ∀ (Z : Type u) (g : H → Z), (∀ i, g (σ i) = g i) →
      ∀ x y, g x = g y := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin H
  cases n with
  | zero => exact ⟨Equiv.refl H, fun _ _ _ x => Fin.elim0 (e x)⟩
  | succ n =>
    let σ := (e.trans (finRotate (n+1))).trans e.symm
    refine ⟨σ, ?_⟩
    intro Z g h x y
    have hc (i : Fin (n+1)) : g (e.symm i) = g (e.symm 0) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have he : j.castSucc + 1 = j.succ := by
          apply Fin.ext
          rw [Fin.val_add_one, ite_eq_right j.castSucc_ne_last]
          rfl
        have hs := h (e.symm j.castSucc)
        simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, finRotate_apply, he] at hs
        exact hs.trans ih
    simpa only [Equiv.symm_apply_apply] using (hc (e x)).trans (hc (e y)).symm

theorem pin {H : Type*} [Finite H] (f : H → H) (hf : ∀ i, f (f i) = f i) :
    ∃ σ : Equiv.Perm H, ∀ (Z : Type u) (g : H → Z),
      (∀ i, g (σ i) = g i) ↔ (∀ i, g (f i) = g i) := by
  classical
  choose perm hp using fun i => cycle.{u} {a // f a = i}
  let σ := Equiv.ofFiberEquiv (f := f) (g := f) perm
  refine ⟨σ, ?_⟩
  intro Z g
  constructor
  · intro hg i
    have hs (x : {a // f a = f i}) : g (perm (f i) x).val = g x.val := by
      obtain ⟨x,hx⟩ := x
      dsimp only
      have he : ∀ k (h : f x = k), g (perm k ⟨x,h⟩).val = g x := by
        rintro _ rfl
        exact hg x
      exact he _ hx
    exact hp (f i) Z (fun a => g a.val) hs ⟨f i,hf i⟩ ⟨i,rfl⟩
  · intro hg i
    rw [← hg (σ i), show f (σ i) = f i from Equiv.ofFiberEquiv_map perm i, hg i]

end PhasePrices.Weyr.Probe
