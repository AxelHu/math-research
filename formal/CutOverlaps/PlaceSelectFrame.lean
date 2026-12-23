import CutOverlaps.PlaceSelectBasic

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

abbrev Form := Mat →ₗ[ℂ] ℂ

/-- A finite frame meets every simultaneous requirement that
four linear forms be nonzero. It survives any fixed invertible
multiplication on the two sides. -/
def Frame (D : Finset Mat) : Prop :=
  ∀ f : Fin 4 → Form, (∀ i, f i ≠ 0) → ∃ X ∈ D, ∀ i, f i X ≠ 0

variable {D E : Finset Mat} {L R : Mat}

def sandwich (L R : Mat) : Mat →ₗ[ℂ] Mat where
  toFun M := L * M * R
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' z M := by simp

theorem sandwich_ne (l : L.det ≠ 0) (r : R.det ≠ 0) {f : Form}
    (h : f ≠ 0) : f.comp (sandwich L R) ≠ 0 := by
  intro eq
  apply h
  ext M
  have e := LinearMap.congr_fun eq (L⁻¹ * M * R⁻¹)
  simpa only [LinearMap.comp_apply, sandwich, LinearMap.coe_mk, AddHom.coe_mk,
    mul_assoc, coadj_assoc l, adj r, mul_one, LinearMap.zero_apply] using e

theorem Frame.moved (h : Frame D) (l : L.det ≠ 0) (r : R.det ≠ 0)
    (mem : ∀ X ∈ D, L * X * R ∈ E) : Frame E := by
  intro f hf
  obtain ⟨X,hx,e⟩ := h (fun i => (f i).comp (sandwich L R))
    (fun i => sandwich_ne l r (hf i))
  exact ⟨_,mem X hx,e⟩

theorem Frame.mono (h : Frame D) (g : D ⊆ E) : Frame E := by
  intro f hf
  obtain ⟨X,hx,e⟩ := h f hf
  exact ⟨X,g hx,e⟩

theorem Frame.span (h : Frame D) : Submodule.span ℂ (↑D : Set Mat) = ⊤ := by
  by_contra ne
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
  obtain ⟨M,hm,e⟩ := h (fun _ => f) (fun _ => hf)
  exact e 0 (hk (Submodule.subset_span hm))

def entry (i j : Fin 2) : Form where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_ne (i j : Fin 2) : entry i j ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h (single i j 1)
  simp [entry] at e

theorem Frame.full (h : Frame D) (l : L.det ≠ 0) (r : R.det ≠ 0) :
    ∃ X ∈ D, ∀ i j, (L * X * R) i j ≠ 0 := by
  let e := Fintype.equivOfCardEq (α := Fin 4) (β := Fin 2 × Fin 2) (by decide)
  obtain ⟨X,hx,g⟩ := h (fun k => (entry (e k).1 (e k).2).comp (sandwich L R))
    (fun _ => sandwich_ne l r (entry_ne _ _))
  refine ⟨X,hx,fun i j => ?_⟩
  obtain ⟨k,hk⟩ := e.surjective (i,j)
  have ok := g k
  rw [hk] at ok
  exact ok

end CutOverlaps.PlaceSelect
