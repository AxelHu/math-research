import TangentChains.SectionCone
import TangentChains.ActiveForms

/-! Forms vanishing on the parameter ray descend to the
complementary section. Nonnegativity extends to the missing direction. -/

noncomputable section
namespace TangentChains.Marked

open Filter Topology

variable {n : ℕ} {k : Fin n} {h : Space n →ₗ[ℝ] ℝ} {p : Space n}

def sectionForm (h : Space n →ₗ[ℝ] ℝ) : Section n →ₗ[ℝ] ℝ :=
  h.comp (LinearMap.inr ℝ ℝ (Section n))

theorem section_eval (hz : h (axis n) = 0) (p : Space n) :
    sectionForm h p.2 = h p := by
  have he : p = p.1 • axis n + ((0,p.2) : Space n) := by
    apply Prod.ext
    · simp [axis]
    change (p.2 = p.1 • (0 : Section n) + p.2)
    rw [smul_zero,zero_add]
  conv_rhs => rw [he,map_add,map_smul,hz,smul_zero,zero_add]
  rfl

theorem cone_projects (hp : p ∈ lifted k) : p.2 ∈ unmarked n := by
  obtain ⟨b,hb,_,hs,_,_,hy⟩ := hp
  exact ⟨hs,_,position_mem hb,hy⟩

theorem nonnegative_real (hh : h ∈ DualPos (lifted k)) (he : h (axis n) = 0)
    {y : Vec n} (hy : y ∈ body n) (hne : y ≠ mark) :
    0 ≤ sectionForm h (1,y) := by
  obtain ⟨a,_,ha⟩ := normal_lift k hy hne
  exact (section_eval he (a,1,y)).symm ▸ hh _ ha

theorem mark_limit (k : Fin n) {f : Vec n → ℝ} (hf : Continuous f)
    (h : ∀ y ∈ body n, y ≠ mark → 0 ≤ f y) : 0 ≤ f mark := by
  let y := fun t : ℝ => (1-t) • (mark : Vec n) + t • (center : Vec n)
  have hc : Continuous y :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have he : y 0 = mark := by simp [y]
  have hl : Tendsto (fun t => f (y t)) (𝓝[>] 0) (𝓝 (f mark)) := by
    simpa only [Function.comp_def,he] using
      ((hf.comp hc).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto hl ?_
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨b,hb,hb'⟩ := position_surj k (center_good k).1
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with t h0 h1
  change 0 < t at h0
  change t < 1 at h1
  have ha : 1-t+t = 1 := sub_add_cancel _ _
  have hm := position_mem (rows_convex k (marked_rows k) hb (sub_nonneg.mpr h1.le) h0.le ha)
  rw [position_mix ha,position_marked,hb'] at hm
  refine h _ hm ?_
  intro hbad
  have hh := congrFun hbad (⟨0,Nat.zero_lt_of_lt k.isLt⟩ : Fin n)
  simp [y,mark,center,orientation] at hh
  exact h0.ne' hh

theorem section_positive (hh : h ∈ DualPos (lifted k)) (he : h (axis n) = 0) :
    sectionForm h ∈ DualPos (unmarked n) := by
  rintro p ⟨hs,y,hy,heq⟩
  have hu : 0 ≤ sectionForm h (1,y) := by
    by_cases hne : y = mark
    · rw [hne]
      exact mark_limit k (f := fun z => sectionForm h (1,z))
        ((sectionForm h).continuous_of_finiteDimensional.comp (continuous_const.prodMk continuous_id))
        (fun _ => nonnegative_real hh he)
    exact nonnegative_real hh he hy hne
  have hq : p = p.1 • ((1,y) : Section n) := by
    simpa using congrArg (fun z => (p.1,z)) heq
  rw [hq,map_smul,smul_eq_mul]
  exact mul_nonneg hs hu

end TangentChains.Marked
