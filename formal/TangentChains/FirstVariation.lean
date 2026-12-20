import TangentChains.LiftExample

/-! An algebraic first variation. The varying defect may be
negative at the far end of the segment. -/

noncomputable section
namespace TangentChains.Marked

open Filter Topology

variable {n : ℕ} {k : Fin n} {p : Space n} {b : Rows n} {F : Space n →ₗ[ℝ] ℝ}

theorem first_variation {A d L u v : ℝ} (hd : 0 < d) (he : A + d * L = 0)
    (h : ∀ t : ℝ, 0 < t → t < 1 → 0 < d + t*u → 0 ≤ A + (d+t*u)*(L+t*v)) :
    A*u ≤ d^2*v := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim (a b : ℝ) : Tendsto (fun t : ℝ => a+t*b) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (ht.mul_const b)
  have hu : 0 ≤ d*v + u*L := by
    apply ge_of_tendsto (hlim (d*v+u*L) (u*v))
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one),
      (hlim d u).eventually (lt_mem_nhds hd)] with t h0 h1 h2
    change 0 < t at h0
    apply nonneg_of_mul_nonneg_right _ h0
    linarith only [h t h0 h1 h2,he]
  linarith only [mul_nonneg hd.le hu,congrArg (fun x => x * u) he]

def Supports (k : Fin n) (p : Space n) (F : Space n →ₗ[ℝ] ℝ) : Prop :=
  (∀ q ∈ lifted k, 0 ≤ F q) ∧ F p = 0

theorem Fits.defect_pos (h : Fits p b) (hs : 0 < p.2.1) : 0 < defect b := by
  refine lt_of_le_of_ne h.2.2.1 fun he => ?_
  have hh := h.2.2.2.1
  rw [← he,mul_zero] at hh
  exact hs.not_ge hh

theorem Fits.eval (hp : Fits p b) (F : Space n →ₗ[ℝ] ℝ) :
    F p = p.1 * F (axis n) + p.2.1 * F (0,1,position b) := by
  have he : p = p.1 • axis n + p.2.1 • ((0,1,position b) : Space n) := by
    apply Prod.ext
    · simp [axis]
    apply Prod.ext
    · simp [axis]
    simpa [axis] using hp.2.2.2.2
  conv_lhs => rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem Supports.positive (h : Supports k p F) (hb : b ∈ rows k) (hd : 0 < defect b) :
    0 ≤ F (axis n) + defect b * F (0,1,position b) := by
  let q : Space n := (1,defect b,defect b • position b)
  have hq : Fits q b := ⟨zero_le_one,hd.le,hd.le,(one_mul _).symm.le,rfl⟩
  have hu := h.1 q ⟨b,hb,hq⟩
  rw [hq.eval] at hu
  simpa [q] using hu

theorem Supports.contact_eq (h : Supports k p F) (hb : b ∈ rows k)
    (hp : Fits p b) (hs : 0 < p.2.1) :
    F (axis n) + defect b * F (0,1,position b) = 0 := by
  have hd := hp.defect_pos hs
  have hx := h.2
  rw [hp.eval] at hx
  refine le_antisymm ?_ (h.positive hb hd)
  apply le_of_mul_le_mul_left _ hs
  have ha : 0 ≤ F (axis n) := h.1 _ (axis_mem k zero_le_one)
  linarith only [mul_le_mul_of_nonneg_right hp.2.2.2.1 ha,
    congrArg (fun a => a * defect b) hx]

theorem Supports.variation (h : Supports k p F) (hb : b ∈ rows k)
    (hp : Fits p b) (hs : 0 < p.2.1) {w : Rows n} (hw : w ∈ rows k) :
    F (axis n) * (defect w - defect b) ≤
      (defect b)^2 * F (transverse n (position w - position b)) := by
  refine first_variation (hp.defect_pos hs) (h.contact_eq hb hp hs) ?_
  intro t ht ht' hd
  have he : 1 - t + t = 1 := sub_add_cancel _ _
  have hm := rows_convex k hb hw (sub_nonneg.mpr ht'.le) ht.le he
  have h1 : defect ((1-t) • b + t • w) = defect b + t * (defect w - defect b) := by
    rw [defect_mix he]
    ring
  have h2 : ((0,1,position ((1-t) • b + t • w)) : Space n) =
      (0,1,position b) + t • transverse n (position w - position b) := by
    rw [position_mix he]
    simp [transverse,sub_smul,smul_sub]
    abel
  have hh := h.positive hm (h1.symm ▸ hd)
  rwa [h1,h2,map_add,map_smul,smul_eq_mul] at hh

end TangentChains.Marked
