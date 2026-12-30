module

public import OrderedFaces.Distance

@[expose] public section

/-!
# Extending a correction by one coordinate

The image of a relation module at the new coordinate is an ideal
of the integers. A generator need not have coefficient one. We
solve one circle root equation and do not change earlier entries.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X : Type}

def onSet (M : Submodule ℤ (X → ℤ)) (A : Finset X) : Submodule ℤ (X → ℤ) where
  carrier := {z | z ∈ M ∧ ∀ x, x ∉ A → z x = 0}
  zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun {_ _} hu hv => ⟨M.add_mem hu.1 hv.1, fun x hx => by
    simp only [Pi.add_apply, hu.2 x hx, hv.2 x hx, add_zero]⟩
  smul_mem' := fun a {_} hu => ⟨M.smul_mem a hu.1, fun x hx => by
    simp only [Pi.smul_apply, hu.2 x hx, smul_zero]⟩

theorem inside {M : Submodule ℤ (X → ℤ)} {A : Finset X} {z : X → ℤ}
    (h : z ∈ onSet M A) {x : X} (hx : z x ≠ 0) : x ∈ A := by
  by_contra hn
  exact hx (h.2 x hn)

def Pivot (S : Submodule ℤ (X → ℤ)) (x : X) (g : X → ℤ) : Prop :=
  g ∈ S ∧ ∀ z ∈ S, ∃ k : ℤ, z x = k * g x

theorem pivot (S : Submodule ℤ (X → ℤ)) (x : X) : ∃ g, Pivot S x g := by
  let π : (X → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj x
  let I := S.map π
  obtain ⟨g, hg, he⟩ := Submodule.IsPrincipal.generator_mem I
  refine ⟨g, hg, ?_⟩
  intro z hz
  have h : π z ∈ I := ⟨z, hz, rfl⟩
  obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp h
  rw [← he] at hk
  exact ⟨k, hk⟩

variable [Fintype X] [DecidableEq X]
  {M : Submodule ℤ (X → ℤ)} {A : Finset X}
  {x : X} {t u : X → UnitAddCircle}

def Matches (M : Submodule ℤ (X → ℤ)) (A : Finset X)
    (t u : X → UnitAddCircle) : Prop :=
  (∀ z ∈ onSet M A, eval u z = eval t z) ∧ (∀ y, y ∉ A → u y = 0)

omit [Fintype X] in
theorem erase_mem {z : X → ℤ} (h : z ∈ onSet M A) (hx : z x = 0) :
    z ∈ onSet M (A.erase x) := by
  refine ⟨h.1, fun y hy => ?_⟩
  by_cases he : y = x
  · rwa [he]
  exact h.2 y (fun hm => hy (Finset.mem_erase.mpr ⟨he, hm⟩))

theorem eval_update (z : X → ℤ) (e : UnitAddCircle) (hu : u x = 0) :
    eval (Function.update u x e) z = eval u z + z x • e := by
  have h (y : X) : z y • Function.update u x e y =
      z y • u y + if y = x then z x • e else 0 := by
    by_cases he : y = x
    · simp [he, hu]
    simp [he]
  simp only [eval_apply, h, Finset.sum_add_distrib]
  simp

theorem extend_one (hx : x ∈ A) {g : X → ℤ} (hg : Pivot (onSet M A) x g)
    (hu : Matches M (A.erase x) t u) :
    ∃ e : UnitAddCircle, Matches M A t (Function.update u x e) ∧
      delta e ≤ delta (eval t g) + delta (eval u g) := by
  have h₀ := hu.2 x (Finset.notMem_erase _ _)
  obtain ⟨e, he, hd⟩ : ∃ e : UnitAddCircle,
      g x • e = eval t g - eval u g ∧ delta e ≤ delta (eval t g - eval u g) := by
    by_cases ha : g x = 0
    · have h := hu.1 g (erase_mem hg.1 ha)
      exact ⟨0, by rw [h, sub_self, smul_zero], by simp [h]⟩
    exact root (g x) ha _
  refine ⟨e, ⟨?_, ?_⟩, hd.trans (delta_sub _ _)⟩
  · intro z hz
    obtain ⟨k, hk⟩ := hg.2 z hz
    have hm : z - k • g ∈ onSet M A :=
      (onSet M A).sub_mem hz ((onSet M A).smul_mem k hg.1)
    have h := hu.1 _ (erase_mem hm (x := x) (by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, sub_self]))
    rw [map_sub, map_sub, map_zsmul, map_zsmul] at h
    rw [eval_update z e h₀, hk, mul_smul, he, smul_sub]
    rw [sub_eq_sub_iff_add_eq_add] at h
    rw [← add_sub_assoc, h, add_sub_cancel_right]
  intro y hy
  have hn : y ≠ x := fun h => hy (h.symm ▸ hx)
  rw [Function.update_of_ne hn]
  exact hu.2 y (fun h => hy (Finset.mem_of_mem_erase h))

end OrderedPhases.Power.Faces
