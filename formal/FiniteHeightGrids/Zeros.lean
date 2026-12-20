import FiniteHeightGrids.Columns

/-!
A maximizing assignment cannot choose a zero contribution in a
nonempty row. Increasing all zero entries of one column by the same
small level therefore leaves the optimum unchanged.
-/

noncomputable section
namespace FiniteHeightGrids
open Filter Topology

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
variable {a : R → I → ℝ} {μ : R → ℝ} {h : R → I → ℝ} {A : I → Finset ℝ}
variable {q C : ℝ} {w x y : I → ℝ}

omit [DecidableEq I] in
theorem moment_increase (hq : 0 < q) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hle : ∀ i, x i ≤ y i) (hlt : ∃ i, x i < y i) :
    moment q w x < moment q w y := by
  obtain ⟨i,hi⟩ := hlt
  exact Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx j) (hle j) hq.le) (hw j).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hx i) hi hq) (hw i)⟩

theorem winner_positive (hq : 1 < q) (ha : ∀ r i, 0 ≤ a r i)
    (hl : ∀ r, ∃ i, 0 < a r i) (hc : bounded q C a)
    {s : R → I} (he : expense q (assign a s) = C) (r : R) :
    0 < a r (s r) := by
  classical
  by_contra! hn
  have hz := le_antisymm hn (ha r (s r))
  obtain ⟨j,hj⟩ := hl r
  let t : R → I := fun _ => j
  have h₀ (i : I) : take a s r i = 0 := by
    by_cases hi : s r = i
    · subst i
      simp [take,hz]
    · simp [take,hi]
  have hd (i : I) : assign a (switch r s t) i - assign a s i = take a t r i := by
    rw [switch_vector,h₀,sub_zero]
  have hle (i : I) : assign a s i ≤ assign a (switch r s t) i := by
    apply sub_nonneg.mp
    rw [hd]
    unfold take
    split
    · exact ha _ _
    · exact le_rfl
  have hlt : assign a s j < assign a (switch r s t) j := by
    apply sub_pos.mp
    simpa [hd,take,t] using hj
  have hu := moment_increase (zero_lt_one.trans hq) (fun _ : I => zero_lt_one)
    (assign_nonneg ha s) hle ⟨j,hlt⟩
  exact (not_lt_of_ge ((hc _).trans he.ge)) hu

def fill (h : R → I → ℝ) (j : I) (t : ℝ) (r : R) (i : I) :=
  if i = j ∧ h r i = 0 then t else h r i

omit [Fintype R] [Fintype I] in
theorem fill_zero (h : R → I → ℝ) (j : I) : fill h j 0 = h := by
  ext r i
  unfold fill
  split
  · exact (by rename_i h; exact h.2.symm)
  · rfl

omit [Fintype I] in
theorem fill_constant (μ : R → ℝ) (h : R → I → ℝ) (j : I) (t : ℝ) {s : R → I}
    (hs : ∀ r, 0 < effective μ h r (s r)) :
    assign (effective μ (fill h j t)) s = assign (effective μ h) s := by
  ext i
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases he : s r = i
  · subst i
    have hn : h r (s r) ≠ 0 := by
      intro hz
      have h' := hs r
      simp [effective,hz] at h'
    simp [take,effective,fill,hn]
  · simp [take,he]

theorem fill_continuous (hq : 1 < q) (μ : R → ℝ) (h : R → I → ℝ) (j : I) (s : R → I) :
    Continuous (fun t => expense q (assign (effective μ (fill h j t)) s)) := by
  unfold expense moment
  refine continuous_finset_sum _ fun i _ => continuous_const.mul
    (Continuous.rpow_const ?_ (fun _ => Or.inr (zero_lt_one.trans hq).le))
  unfold assign
  refine continuous_finset_sum _ fun r _ => ?_
  simp only [take,effective,fill]
  split
  · split <;> fun_prop
  · exact continuous_const

theorem fill_cost (hq : 1 < q) (ha : Valid μ h A) (j : I) :
    ∀ᶠ t in 𝓝 (0:ℝ), sameCost q (effective μ h) (effective μ (fill h j t)) := by
  classical
  letI : Nonempty I := ⟨j⟩
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun s : R → I => expense q (assign (effective μ h) s)) Finset.univ_nonempty
  let C := expense q (assign (effective μ h) s)
  have hc : bounded q C (effective μ h) := fun u => hs u (Finset.mem_univ u)
  have hf {u : R → I} (he : expense q (assign (effective μ h) u) = C) (t : ℝ) :=
    fill_constant μ h j t (winner_positive hq ha.eff ha.eff_live hc he)
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), bounded q C (effective μ (fill h j t)) := by
    unfold bounded
    rw [Filter.eventually_all]
    intro u
    rcases (hc u).eq_or_lt with he|hl
    · exact Filter.Eventually.of_forall fun t => by rw [hf he]; exact hc _
    · have hz : expense q (assign (effective μ (fill h j 0)) u) < C := by
        rw [fill_zero]
        exact hl
      exact ((fill_continuous hq μ h j u).continuousAt.eventually (gt_mem_nhds hz)).mono
        fun _ h => le_of_lt h
  filter_upwards [hu] with t ht
  intro B
  constructor
  · exact fun hh u => (ht u).trans (hh s)
  · intro hh u
    have hv := hh s
    rw [hf (u := s) rfl] at hv
    exact (hc u).trans hv

end FiniteHeightGrids
