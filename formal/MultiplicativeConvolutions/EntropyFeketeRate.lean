import Mathlib.Analysis.Subadditive

/-! Fekete's rate bound with the fixed entropy boundary-loss correction.
A finite block exceeding a proposed rate exists strictly below the
limit; no exact superadditivity of the uncorrected entropy is assumed. -/
noncomputable section
namespace MultiplicativeConvolutions.EntropyFeketeRate

open Filter Set Topology

theorem corrected_entropy_rate (g : ℕ→ℝ) (C U : ℝ)
    (hs : ∀ m n,g m+g n-C≤g (m+n))
    (hb : ∀ n,g n≤U*n+C) :
    ∃ D : ℝ, Tendsto (fun n : ℕ=>g n/(n:ℝ)) atTop (𝓝 D) ∧
      (∀ n : ℕ,0<n→(g n-C)/(n:ℝ)≤D) ∧
      ∀ u : ℝ,u<D→∃ n : ℕ,0<n ∧ u<(g n-C)/(n:ℝ) := by
  let u (n : ℕ) := C-g n
  have hu : Subadditive u := by
    intro m n
    dsimp [u]
    linarith [hs m n]
  have hbdd : BddBelow (range fun n : ℕ=>u n/(n:ℝ)) := by
    refine ⟨min 0 (-U),?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n=0
    · subst n
      simp
    · exact (min_le_right _ _).trans ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
        (by dsimp [u]; linarith [hb n]))
  let D : ℝ := -hu.lim
  have hf : Tendsto (fun n : ℕ=>u n/(n:ℝ)) atTop (𝓝 hu.lim) := hu.tendsto_lim hbdd
  have hC : Tendsto (fun n : ℕ=>C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨D,?_,?_,?_⟩
  · have h := hC.sub hf
    convert h using 1
    · funext n
      dsimp [u]
      ring
    · simp [D]
  · intro n hn
    have ht := hu.lim_le_div hbdd hn.ne'
    have hEq : u n/(n:ℝ)=-((g n-C)/(n:ℝ)) := by dsimp [u]; ring
    rw [hEq] at ht
    simpa only [neg_neg] using neg_le_neg ht
  · intro z hz
    have hlt : hu.lim < -z := by
      change z < -hu.lim at hz
      linarith
    rw [Subadditive.lim] at hlt
    obtain ⟨w,hw,hwlt⟩ := exists_lt_of_csInf_lt (by simp) hlt
    rcases (mem_image _ _ _).mp hw with ⟨n,hn,rfl⟩
    refine ⟨n,zero_lt_one.trans_le hn,?_⟩
    have hEq : u n/(n:ℝ)=-((g n-C)/(n:ℝ)) := by dsimp [u]; ring
    rw [hEq] at hwlt
    linarith

end MultiplicativeConvolutions.EntropyFeketeRate
