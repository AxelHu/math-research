import ProductFibres.FrameLaw

/-! Compact norm-bounded portions of the frame group, and their
actions on compact families of linear observations. -/
noncomputable section
namespace ProductFibres.Blocks
open Metric Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def bounded (G : Set (Frame E)) (L : ℝ) : Set (Frame E) :=
  {g | ‖g.val‖ ≤ L ∧ ‖(g⁻¹).val‖ ≤ L} ∩ closure G

theorem compact_bounded [FiniteDimensional ℝ E] (G : Set (Frame E)) (L : ℝ) :
    IsCompact (bounded G L) := by
  apply IsCompact.inter_right _ isClosed_closure
  have hc := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((isCompact_closedBall (0 : E →L[ℝ] E) L).prod
      (isCompact_closedBall (0 : (E →L[ℝ] E)ᵐᵒᵖ) L))
  simpa [Set.preimage,Set.prod,Units.embedProduct_apply,Metric.mem_closedBall,
    dist_zero_right] using hc

/-- All the observed frames at once, so the one-scale deletion rate
can be chosen before the scale, stopped label, and projection. -/
def observations (S : Set (E →L[ℝ] Y)) (C : Set (Frame E)) : Set (E →L[ℝ] Y) :=
  (fun z : (E →L[ℝ] Y) × Frame E => z.1.comp z.2.val) '' (S ×ˢ C)

theorem compact_observations {S : Set (E →L[ℝ] Y)} (hs : IsCompact S)
    {C : Set (Frame E)} (hc : IsCompact C) : IsCompact (observations S C) :=
  (hs.prod hc).image (continuous_fst.clm_comp (Units.continuous_val.comp continuous_snd))

theorem norm_bound {S : Set (E →L[ℝ] Y)} (hs : IsCompact S) :
    ∃ L : ℝ, 0 < L ∧ ∀ T ∈ S, ‖T‖ ≤ L := by
  obtain ⟨l,hl⟩ := hs.isBounded.exists_norm_le
  exact ⟨max 1 l,lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun T hT => (hl T hT).trans (le_max_right ..)⟩

theorem diameter {K : Set E} {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (T : E →L[ℝ] Y) (ht : ‖T‖ ≤ B)
    (C : Frame E) (hc : ‖C.val‖ ≤ L) (b : E) {t : ℝ} (hw : 0 < t) :
    ∀ x ∈ K, ∀ y ∈ K, dist (T (b + t • C.val x)) (T (b + t • C.val y)) ≤
      B*L*D*t := by
  intro x hx y hy
  rw [dist_eq_norm,← map_sub,add_sub_add_left_eq_sub,← smul_sub,← map_sub]
  calc
    _ ≤ B * ‖t • C.val (x-y)‖ := T.le_of_opNorm_le ht _
    _ = B * (t * ‖C.val (x-y)‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    _ ≤ B * (t * (L*D)) := by
      gcongr
      exact (C.val.le_of_opNorm_le hc _).trans
        (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hD x hx y hy) hL)
    _ = _ := by ring

end ProductFibres.Blocks
