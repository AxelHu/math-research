import PrimeObstruction.SymUniform

/-!
# Simultaneous deletion

Retaining the marked letter gives equality under every merger.
Deleting the two merged letters therefore gives compatible data,
which can be extended by successive single-letter corrections.
-/

noncomputable section
namespace PrimeObstruction.Symmetric

open Sum Equiv

variable {X Y : Type*} [DecidableEq Y]

def delete (y : Y) : FreeGroup Y →* FreeGroup Y :=
  FreeGroup.lift (fun z => if z = y then 1 else FreeGroup.of z)

@[simp] lemma delete_of (y z : Y) :
    delete y (FreeGroup.of z) = if z = y then 1 else FreeGroup.of z :=
  FreeGroup.lift_apply_of

lemma delete_comm (y z : Y) (w : FreeGroup Y) : delete y (delete z w) = delete z (delete y w) := by
  suffices he : (delete y).comp (delete z) = (delete z).comp (delete y) from DFunLike.congr_fun he w
  apply FreeGroup.ext_hom
  intro a
  simp only [MonoidHom.comp_apply, delete_of, apply_ite (delete _), map_one]
  split_ifs <;> rfl

@[simp] lemma delete_twice (y : Y) (w : FreeGroup Y) : delete y (delete y w) = delete y w := by
  suffices he : (delete y).comp (delete y) = delete y from DFunLike.congr_fun he w
  apply FreeGroup.ext_hom
  intro a
  by_cases hy : a = y <;> simp [hy]

lemma delete_merge (y z : Y) (w : FreeGroup Y) :
    delete y (delete z (FreeGroup.map (fun a => if a = z then y else a) w)) =
      delete y (delete z w) := by
  let f := (delete y).comp (delete z)
  suffices he : f.comp (FreeGroup.map (fun a => if a = z then y else a)) = f from
    DFunLike.congr_fun he w
  apply FreeGroup.ext_hom
  intro a
  by_cases hz : a = z
  · by_cases he : y = z <;> simp [f, hz, he]
  simp [f, hz]

lemma glue (f : Y → FreeGroup Y)
    (h : ∀ y z, delete y (delete z (f y)) = delete y (delete z (f z)))
    (s : Finset Y) : ∃ v, ∀ y ∈ s, delete y v = delete y (f y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert y s _ ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v * delete y (v⁻¹ * f y), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [map_mul, delete_twice, map_mul, map_inv, mul_inv_cancel_left]
    rw [map_mul, delete_comm z y, map_mul, map_inv, hv z hz, map_mul, map_inv, h y z,
      inv_mul_cancel, mul_one]

variable {b : X} {w : FreeGroup (X ⊕ Y)}

lemma Uniform.double (h : Uniform b w) (σ τ : X ≃ Y) :
    delete (σ b) (delete (τ b) (FreeGroup.map (player σ) w)) =
      delete (σ b) (delete (τ b) (FreeGroup.map (player τ) w)) := by
  let β (a : Y) := if a = τ b then σ b else a
  have he := h σ τ β (by simp [β])
  rw [← FreeGroup.map.comp, ← FreeGroup.map.comp] at he
  rw [← delete_merge (σ b) (τ b) (FreeGroup.map (player σ) w),
    ← delete_merge (σ b) (τ b) (FreeGroup.map (player τ) w), he]

lemma Uniform.extend [Fintype Y] (e : X ≃ Y) (h : Uniform b w) :
    ∃ v, ∀ σ : X ≃ Y, delete (σ b) (FreeGroup.map (player σ) w) = delete (σ b) v := by
  let a (y : Y) := e.trans (swap (e b) y)
  have ha (y : Y) : a y b = y := by simp [a]
  let f (y : Y) := FreeGroup.map (player (a y)) w
  have hf (y z : Y) : delete y (delete z (f y)) = delete y (delete z (f z)) := by
    simpa only [f, ha] using h.double (a y) (a z)
  obtain ⟨v, hv⟩ := glue f hf Finset.univ
  refine ⟨v, fun σ => ?_⟩
  have he : FreeGroup.map (player σ) w = f (σ b) :=
    h σ (a (σ b)) id (ha _).symm
  rw [he, hv _ (Finset.mem_univ _)]

def Based (b : X) (v : FreeGroup (X ⊕ Y)) : Prop :=
  ∀ σ : X ≃ Y, delete (σ b) (FreeGroup.map (player σ) v) = 1

theorem based_word [Fintype X] [Fintype Y] [DecidableEq X] (e : X ≃ Y) (b : X) :
    ∃ v : FreeGroup (X ⊕ Y), Weight b v ∧ Based b v := by
  obtain ⟨w, hw, h⟩ := uniform_word e b
  obtain ⟨v, hv⟩ := h.extend e
  refine ⟨w * (FreeGroup.map inr v)⁻¹, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hw
    exact ⟨n, fun x hx => by rw [map_mul, map_inv, count_right, inv_one, mul_one, hn x hx]⟩
  intro σ
  have he : player σ ∘ inr = id := rfl
  rw [map_mul, map_inv, FreeGroup.map.comp, he, map_mul, map_inv, hv]
  simp

end PrimeObstruction.Symmetric
