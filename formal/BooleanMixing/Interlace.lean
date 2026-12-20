import BooleanMixing.Signs

/-! Interlacing of a countable system of poles and the simple zeros of
the corresponding Stieltjes transform in the squared frequency variable. -/

noncomputable section
namespace BooleanMixing.Spectrum

open Set Filter

variable (S : Spectrum)

theorem root (n : ℕ) : ∃! x : ℝ, x ∈ S.gap n ∧ S.series x = 0 := by
  obtain ⟨m, hm⟩ := exists_between (S.ordered (Nat.lt_succ_self n))
  have hg : m ∈ S.gap n := hm
  obtain ⟨x, hx, hxm, hneg⟩ := S.negative_witness hg
  obtain ⟨y, hmy, hy, hpos⟩ := S.positive_witness hg
  have hi : Icc x y ⊆ S.gap n :=
    fun _ h => ⟨hx.trans_le h.1, h.2.trans_lt hy⟩
  have hzero : (0 : ℝ) ∈ Icc (S.series x) (S.series y) := ⟨hneg.le, hpos.le⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (hxm.trans hmy).le
    ((S.gap_continuous n).mono hi) hzero
  refine ⟨u, ⟨hi hu, he⟩, ?_⟩
  intro v hv
  exact (S.increasing n).injOn hv.1 (hi hu) (hv.2.trans he.symm)

theorem gap_of_zero {x : ℝ} (hp : ∀ i, S.pole i ≠ x) (hz : S.series x = 0) :
    ∃ n, x ∈ S.gap n := by
  classical
  have h : ∃ j, x < S.pole j := (S.unbounded.eventually (eventually_gt_atTop x)).exists
  have hmin := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hmin
    exact ((S.below hmin).ne hz.symm).elim
  | succ n =>
    rw [he] at hmin
    have hle : S.pole n ≤ x := not_lt.mp (Nat.find_min h (m := n) (by omega))
    exact ⟨n, lt_of_le_of_ne hle (hp n), hmin⟩

/-- In each gap the unique zero is simple even as a complex zero. -/
theorem interlace (n : ℕ) :
    ∃! x : ℝ, x ∈ S.gap n ∧ S.complexSeries x = 0 ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt S.complexSeries (d : ℂ) (x : ℂ) := by
  obtain ⟨x, ⟨hx, he⟩, huniq⟩ := S.root n
  refine ⟨x, ⟨hx, ?_, S.gap_deriv hx⟩, ?_⟩
  · rw [S.real_axis, he, Complex.ofReal_zero]
  · intro y hy
    exact huniq y ⟨hy.1, by simpa only [S.real_axis, Complex.ofReal_eq_zero] using hy.2.1⟩

/-- Away from the poles these are all the zeros in the complex plane. -/
theorem all_zeros {w : ℂ} (hp : ∀ i, (S.pole i : ℂ) ≠ w)
    (hz : S.complexSeries w = 0) :
    ∃ n, w = (w.re : ℂ) ∧ w.re ∈ S.gap n ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt S.complexSeries (d : ℂ) w := by
  have hw : w = (w.re : ℂ) := by
    exact Complex.ext rfl (S.only_real hz)
  have ha (i : ℕ) : S.pole i ≠ w.re := by
    intro e
    apply hp i
    rw [e]
    exact hw.symm
  have he : S.series w.re = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [← S.real_axis, ← hw]
    exact hz
  obtain ⟨n, hn⟩ := S.gap_of_zero ha he
  refine ⟨n, hw, hn, ?_⟩
  exact hw.symm ▸ S.gap_deriv hn

end BooleanMixing.Spectrum
