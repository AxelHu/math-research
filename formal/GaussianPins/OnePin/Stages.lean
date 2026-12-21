import GaussianPins.OnePin.Path

/-! Each replacement has the same similarity dimension and retains
Fourier singularity on the original set of recurrent directions. -/
noncomputable section
namespace OnePin.Family
open GaussianPins GaussianPins.Thin ExactPins MeasureTheory Measure Set
open scoped NNReal ENNReal

variable (f : Family)

instance : NeZero f.p.size := ⟨(zero_lt_one.trans f.p.size_two).ne'⟩

lemma factors (j k : ℕ) : (f.sys j).digitMoment ((f.sys j).b⁻¹^k)≠0 := by
  apply symbol_nonzero
  cases k with
  | zero =>
    have h (i : Fin f.p.size) := wave_lattice (f.lattice_digit j i)
    change (∑ i, wave ((f.p.b⁻¹^0)*f.atDigit j i).re)≠0
    simpa [h] using (show (f.p.size:ℂ)≠0 by exact_mod_cast NeZero.ne f.p.size)
  | succ k =>
    change (∑ i, wave (f.p.b⁻¹^(k+1)*f.atDigit j i).re)≠0
    refine majority _ f.p.many (fun i => wave_norm _) fun i => ?_
    have hi : ¬((Fin.natAdd f.L i).val<f.L ∧ (Fin.natAdd f.L i).val<j) := by
      rw [Fin.val_natAdd]
      omega
    apply center_half (f.p.large.trans_eq f.p.base.symm)
    refine (f.center_norm hi).trans ?_
    rw [f.p.base]
    linarith [show 0≤(f.p.m:ℝ) by positivity]

theorem singular (j : ℕ) {v : Circle} (hv : v∈common) :
    (f.sys j).natural.map (project v) ⟂ₘ volume :=
  (f.sys j).singular_of_moment f.p.lat (f.lattice_digit j)
    ((f.sys j).moment_of_factors (f.factors j)) (mem_iInter.mp hv f.p)

theorem regular {s : ℝ≥0} (hs : 0<s) (he : f.p.N^(s:ℝ)=f.p.size) (j : ℕ) :
    Regular f.p.N⁻¹ (f.sys 0).unit⁻¹ s (f.atDigit j) (f.sys j).attractor (f.sys j).natural :=
  (f.sys j).regular hs he (f.spaced j) f.p.size_two

lemma first_bad : ¬FullLength (f.sys 0).attractor := by
  obtain ⟨v,hv⟩ := common_residual.2.nonempty
  exact fun h => (h.positive v).ne' (f.first_null hv)

lemma first_empty : ¬FullInterval (f.sys 0).attractor := by
  obtain ⟨v,hv⟩ := common_residual.2.nonempty
  exact fun h => (positive_interval (h.has v)).ne' (f.first_null hv)

lemma final_good : FullInterval (f.sys f.L).attractor := by
  have hm : 0<(f.p.m:ℝ) := by exact_mod_cast (show 0<f.p.m by have := f.p.m_two; omega)
  refine ⟨denom*(f.p.m:ℝ),mul_pos denom_pos hm,fun v => ?_⟩
  obtain ⟨c,hc⟩ := (f.sys f.L).intervals f.final_net v
  exact ⟨_,_,le_of_eq (by ring),hc⟩

lemma final_length : FullLength (f.sys f.L).attractor := by
  rcases length_dichotomy (f.sys f.L) ((f.sys f.L).rotation_dense f.p.rot) with h | h
  · obtain ⟨v,hv⟩ := h.2.nonempty
    exact False.elim ((positive_interval (f.final_good.has v)).ne' hv)
  exact h

end OnePin.Family
