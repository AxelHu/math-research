import TwoLines.Coding

/-!
# Existence and uniqueness of the compact attractor

Closing the coded half-open interval commutes with taking the finite
union of the first-level images. Arbitrarily long common prefixes
approximate every point by points from any forward-invariant subset.
-/

namespace TwoLines

noncomputable section

open Set

def attractor (N : ℕ) [NeZero N] := closure (code N '' Ico (0 : ℝ) 1)

variable (N : ℕ) [NeZero N]

theorem code_mem_attractor {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    code N x ∈ attractor N :=
  subset_closure (mem_image_of_mem _ hx)

theorem attractor_nonempty : (attractor N).Nonempty :=
  ⟨code N 0, code_mem_attractor N ⟨le_rfl, zero_lt_one⟩⟩

theorem attractor_subset : attractor N ⊆ box := by
  refine closure_minimal ?_ isClosed_box
  rintro _ ⟨x, _, rfl⟩
  exact code_mem N x

theorem attractor_compact : IsCompact (attractor N) :=
  isCompact_box.of_isClosed_subset isClosed_closure (attractor_subset N)

theorem attractor_invEq : invEq N (attractor N) := by
  let S := code N '' Ico (0 : ℝ) 1
  have hs : S = ⋃ i : Letter N, f i '' S := code_invEq N
  have hc (i : Letter N) : closure (f i '' S) = f i '' closure S := by
    have hh : IsCompact (f i '' closure S) := (attractor_compact N).image_of_continuousOn
      ((f_lipschitzOnWith i).continuousOn.mono (attractor_subset N))
    refine Set.Subset.antisymm (closure_minimal (image_mono subset_closure) hh.isClosed) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_image (f_hasDerivAt i (attractor_subset N hx)).continuousAt hx
  calc
    closure S = closure (⋃ i : Letter N, f i '' S) := congrArg closure hs
    _ = ⋃ i : Letter N, closure (f i '' S) := closure_iUnion_of_finite _
    _ = ⋃ i : Letter N, f i '' closure S := by simp only [hc]

theorem attractor_subset_U : attractor N ⊆ U := by
  intro z hz
  obtain ⟨i, w, hw, rfl⟩ := (attractor_invEq N).preimage hz
  exact f_mem_U i (attractor_subset N hw)

variable {N} {K L : Set ℂ}

theorem invEq.approx (hi : invEq N K) (hK : K ⊆ box) (hL : L ⊆ box)
    (hne : L.Nonempty) (hl : ∀ i : Letter N, Set.MapsTo (f i) L L)
    (n : ℕ) {z : ℂ} (hz : z ∈ K) : ∃ y ∈ L, dist z y ≤ (1/20)^n * 4 := by
  induction n generalizing z with
  | zero =>
    obtain ⟨y, hy⟩ := hne
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm, pow_zero, one_mul]
    apply (norm_sub_le _ _).trans
    linarith [Complex.norm_le_abs_re_add_abs_im z, Complex.norm_le_abs_re_add_abs_im y,
      (hK hz).1, (hK hz).2, (hL hy).1, (hL hy).2]
  | succ n ih =>
    obtain ⟨i, w, hw, rfl⟩ := hi.preimage hz
    obtain ⟨y, hy, hd⟩ := ih hw
    refine ⟨f i y, hl i hy, ?_⟩
    rw [dist_eq_norm, pow_succ', mul_assoc]
    rw [dist_eq_norm] at hd
    exact (f_contract i (hK hw) (hL hy)).trans (mul_le_mul_of_nonneg_left hd (by norm_num))

theorem invEq.minimal (hi : invEq N K) (hK : K ⊆ box) (hL : L ⊆ box)
    (hne : L.Nonempty) (hl : ∀ i : Letter N, Set.MapsTo (f i) L L)
    (hc : IsClosed L) : K ⊆ L := by
  intro z hz
  apply hc.closure_eq.subset
  refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hδ (by norm_num : (0 : ℝ) < 4)) (by norm_num : (1 : ℝ)/20 < 1)
  obtain ⟨y, hy, hd⟩ := hi.approx hK hL hne hl n hz
  exact ⟨y, hy, hd.trans_lt ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hn)⟩

theorem eq_attractor (hi : invEq N K) (hK : K ⊆ box) (hne : K.Nonempty)
    (hc : IsCompact K) : K = attractor N := by
  exact Set.Subset.antisymm
    (hi.minimal hK (attractor_subset N) (attractor_nonempty N)
      (attractor_invEq N).mapsTo (attractor_compact N).isClosed)
    ((attractor_invEq N).minimal (attractor_subset N) hK hne hi.mapsTo hc.isClosed)

end
end TwoLines
