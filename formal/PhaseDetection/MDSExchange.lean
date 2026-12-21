import PhaseDetection.MDSAnchor
import PhaseDetection.MDSDetection

/-!
# A fixed family of at most (d-1)^2 three-row tests

Both the anchor and the reference partition can be prescribed before
the form is known. Every single exchange compares two frames. Its
polar difference is a mixed entry of the centered bilinear form.
-/

namespace PhaseDetection.MDS.Frame

open Glue Refinement Finset
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype J]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J}

/-- The exchanged pair differs from the original pair along precisely
two prescribed coordinate axes, and both differences are nonzero. -/
theorem exchange_exists (P : Frame L d j) (h : Full L d)
    {i k : J} (hi : i ∈ P.U) (hn : k ≠ j) (hk : k ∉ P.U) :
    ∃ R : Frame L d j, P.Exchange R ∧
      Axis L (insert j P.U) i (R.a - P.a) ∧ L i (R.a - P.a) ≠ 0 ∧
      Axis L P.Uᶜ k (R.b - P.b) ∧ L k (R.b - P.b) ≠ 0 := by
  have hki : k ≠ i := fun e => hk (e ▸ hi)
  have hc : (insert k (P.U.erase i)).card + 1 = d := by
    rw [card_insert_of_notMem (by simp [hk]), card_erase_add_one hi, P.size]
  obtain ⟨R, hr⟩ := h.frame hc (j := j) (by simp [Ne.symm hn, P.miss])
  have hi' : i ∉ R.U := by simp [hr, Ne.symm hki]
  have hk' : k ∈ R.U := by simp [hr]
  refine ⟨R, ⟨i, hi, k, hn, hk, hr⟩, ?_, ?_, ?_, ?_⟩
  · intro l hl hne
    rw [map_sub, sub_eq_zero]
    rcases mem_insert.mp hl with rfl | hl
    · rw [P.ua, R.ua]
    · have hmem : l ∈ R.U := by rw [hr]; exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hl⟩)
      rw [R.za l hmem, P.za l hl]
  · rw [map_sub, P.za _ hi, sub_zero]
    exact R.ne_a h hi'
  · intro l hl hne
    rw [map_sub, sub_eq_zero]
    by_cases he : l = j
    · rw [he, P.ub, R.ub]
    · have hl' : l ∉ P.U := mem_compl.mp hl
      have hmiss : l ∉ R.U := by simp [hr, hne, hl']
      rw [P.zb l he hl', R.zb l he hmiss]
  · rw [map_sub, P.zb k hn hk, sub_zero]
    exact R.ne_b h hk'

/-- Once both central axes are killed, every remaining entry is measured
by the corresponding exchange. -/
theorem centered_zero (P : Frame L d j) (h : Full L d) (B : V →ₗ[F] V →ₗ[F] F)
    (left : ∀ x, B x P.b = 0) (right : ∀ y, B P.a y = 0)
    (step : ∀ R : Frame L d j, P.Exchange R → B R.a R.b = 0)
    (x y : V) : B x y = 0 := by
  apply h.linear_zero _ P.size_left (B.flip y) _ x
  intro i hi u hu
  rcases mem_insert.mp hi with hij | hi
  · subst i
    obtain ⟨s, rfl⟩ := h.on_axis P.size_left (mem_insert_self _ _) P.axis_a
      (by rw [P.ua]; exact one_ne_zero) hu
    change B (s • P.a) y = 0
    rw [map_smul B, LinearMap.smul_apply, right, smul_zero]
  apply h.linear_zero _ (P.size_right h) (B u) _ y
  intro k hk v hv
  by_cases he : k = j
  · subst k
    obtain ⟨t, rfl⟩ := h.on_axis (P.size_right h) hk P.axis_b
      (by rw [P.ub]; exact one_ne_zero) hv
    rw [map_smul, left, smul_zero]
  obtain ⟨R, hn, ha, na, hb, nb⟩ := P.exchange_exists h hi he (mem_compl.mp hk)
  obtain ⟨s, rfl⟩ := h.on_axis P.size_left (mem_insert_of_mem hi) ha na hu
  obtain ⟨t, rfl⟩ := h.on_axis (P.size_right h) hk hb nb hv
  have zero : B (R.a - P.a) (R.b - P.b) = 0 := by
    rw [map_sub, left, map_sub B, LinearMap.sub_apply, step R hn, right, sub_zero, sub_zero]
  rw [map_smul, map_smul B, LinearMap.smul_apply, zero, smul_zero, smul_zero]

/-- The fixed star of exchanges already suffices to recover locality. -/
theorem squareSpace_of_exchanges (P : Frame L d j) (h : Full L d) (hF : ringChar F ≠ 2)
    (Q : QuadraticForm F V)
    (same : ∀ R : Frame L d j, P.Exchange R → P.delta R Q = 0) :
    Q ∈ squareSpace L := by
  obtain ⟨c, ha, hb⟩ := P.centered h Q.polarBilin
  have eq (x y : V) : Q.polarBilin x y = columnForm L c x y := by
    apply sub_eq_zero.mp
    apply P.centered_zero h (Q.polarBilin - columnForm L c) _ _ _ x y
    · exact fun v => sub_eq_zero.mpr (ha v)
    · exact fun v => sub_eq_zero.mpr (hb v)
    · intro R hr
      change Q.polarBilin R.a R.b - columnForm L c R.a R.b = 0
      have e := sub_eq_zero.mp (same R hr)
      rw [← e, ha, R.columnForm_eq, P.columnForm_eq, sub_self]
  apply h.squareSpace_of_constant hF Q
  intro k R T
  rw [eq, eq, R.columnForm_eq, T.columnForm_eq]

/-- A three-row detector with a prescribed anchor and reference frame. -/
theorem separating_exchange (P : Frame L d j) (h : Full L d) (hF : ringChar F ≠ 2)
    {Q : QuadraticForm F V} (hq : Q ∉ squareSpace L) :
    ∃ R : Frame L d j, P.Exchange R ∧ P.delta R Q ≠ 0 := by
  by_contra! hn
  exact hq (P.squareSpace_of_exchanges h hF Q hn)

/-- A frame is uniquely determined by its set of zero readouts. -/
theorem ext_of_U (P R : Frame L d j) (h : Full L d) (he : P.U = R.U) : P = R := by
  have ha := P.line_a h R.a (by rw [he]; exact R.za)
  have hb := P.line_b h R.b (by rw [he]; exact R.zb)
  rw [R.ua, one_smul] at ha
  rw [R.ub, one_smul] at hb
  cases P
  cases R
  simp_all only

end PhaseDetection.MDS.Frame
