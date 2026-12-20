import RealMultipliers.Relative

/-! Transfer the uniform estimates to a bounded holomorphic coordinate. -/
noncomputable section
open Filter Set Topology Function Metric

namespace RealMultipliers

variable {Ω U : Set ℂ} {h k : ℂ → ℂ} {ι : Type*} {φ : ι → ℂ → ℂ}

def conjugate (h k : ℂ → ℂ) (φ : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  fun i => h ∘ φ i ∘ k

namespace Chart
variable (C : Chart Ω U h k)
include C

theorem preserves_family (F : Family Ω φ) (hb : Bornology.IsBounded U) :
    Family U (conjugate h k φ) := by
  have he : h '' Ω = U :=
    Subset.antisymm C.forward.image_subset (fun _ hy => ⟨_, C.backward hy, C.right hy⟩)
  have hc : IsConnected U := he ▸ F.domain.conn.image _ C.hol.continuousOn
  refine ⟨⟨C.target, hc, hb⟩, fun i => ?_, ?_⟩
  · have A := F.letter i
    refine ⟨C.forward.comp (A.maps.comp C.backward),
      C.left.injOn.comp (A.inj.comp C.right.injOn C.backward) (A.maps.comp C.backward),
      C.hol.comp (A.hol.comp C.inv C.backward) (A.maps.comp C.backward), ?_⟩
    have hK := (A.compact F.domain).image_of_continuousOn
      (C.hol.continuousOn.mono A.inner)
    have hsub : conjugate h k φ i '' U ⊆ h '' closure (φ i '' Ω) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨φ i (k z), subset_closure (mem_image_of_mem _ (C.backward hz)), rfl⟩
    exact (closure_minimal hsub hK.isClosed).trans
      ((image_mono A.inner).trans C.forward.image_subset)
  · intro z hz
    obtain ⟨i, hi⟩ := F.moves _ (C.backward hz)
    refine ⟨i, fun heq => hi ?_⟩
    exact C.left.injOn ((F.letter i).maps (C.backward hz)) (C.backward hz)
      (heq.trans (C.right hz).symm)

theorem conjugate_product (F : Family Ω φ) (w : List ι) {z : ℂ} (hz : z ∈ Ω) :
    word (conjugate h k φ) w (h z) = h (word φ w z) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [word, comp_apply, ih, conjugate, comp_apply, comp_apply, C.left (F.maps w hz)]
    rfl

theorem conjugate_deriv (F : Family Ω φ) (w : List ι) {z : ℂ} (hz : z ∈ Ω) :
    deriv (word (conjugate h k φ) w) (h z) * deriv h z =
      deriv h (word φ w z) * deriv (word φ w) z :=
  C.transport_deriv (F.hol w) (F.maps w) (fun _ hx => C.conjugate_product F w hx) hz

theorem multiplier_eq (F : Family Ω φ) (w : List ι) {z : ℂ}
    (hz : z ∈ Ω) (he : word φ w z = z) :
    deriv (word (conjugate h k φ) w) (h z) = deriv (word φ w) z := by
  have hd := C.conjugate_deriv F w hz
  rw [he, mul_comm (deriv h z)] at hd
  exact mul_right_cancel₀ (C.nonzero hz) hd

theorem inverse_comparison {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ U) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ x ∈ K, ∀ y, dist y x ≤ δ →
      ‖deriv k y / deriv k x - 1‖ ≤ M * dist y x := by
  have hb : ∀ J ⊆ U, IsCompact J → ∃ M : ℝ, 0 < M ∧
      ∀ _i : Unit, ∀ z ∈ J, ‖preSchwarzian k z‖ ≤ M := by
    intro J hs hc
    have hcont : ContinuousOn (preSchwarzian k) J :=
      (C.inv.deriv.deriv.continuousOn.mono hs).div (C.inv.deriv.continuousOn.mono hs)
        fun _ hz => C.flip.nonzero (hs hz)
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hcont
    exact ⟨|B|+1, by positivity, fun _ x hx =>
      (hB x hx).trans ((le_abs_self _).trans (lt_add_one _).le)⟩
  obtain ⟨δ, M, hd, hM, he⟩ := relative_on_compact (g := fun _ : Unit => k) C.target
    (fun _ => C.inv) (fun _ _ hz => C.flip.nonzero hz) hb hK hsub
  exact ⟨δ, M, hd, hM, he ()⟩

end Chart
end RealMultipliers
