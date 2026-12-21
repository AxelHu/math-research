import CircleLists.Integral.Screens

/-! The continuous version of the spectral list estimate, with multiplicities. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : I → X → ℂ} {g : I → Y → ℂ} {P : I → X × Y → ℂ} {m : I → ℕ}

variable [Fintype I] {V : X × Y → ℂ} {p : X × Y → ℕ → ℝ}
  {r s : I → ℝ} {b n : ℕ} {u : ℝ}

theorem colour_excess
    (hb : 0 < b) (hc : ∀ i, m i < b^n) (hr : ∀ i, UnitCell (m i) (r i))
    (hcol : ∀ i j k, k < n → tagAt m b k i % 3 = tagAt m b k j % 3)
    (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hP' : ∀ i, Measurable (P i)) (hP : ∀ i z, ‖P i z‖ = 1)
    (he : ∀ i j, m i = m j → P i = P j)
    (hV' : Measurable V) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n) (hp : ∀ k ≤ n, Measurable (fun z => p z k))
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ u)
    (ht : GapTests μ ν P p r m b n u)
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hh : ∀ i, energy μ (f i) ≤ 1) (hg' : ∀ i, energy ν (g i) ≤ 1)
    (ho : Orthogonal μ m f)
    (h : ∀ i, s i ≤ ∫ z, (test P f g i z * V z).re ∂μ.prod ν) :
    ∑ i, (s i ^ 2 - 4 * u) ≤ 4 := by
  have htest : ∑ i, s i ^ 2 ≤ 4 * (1 + u * (Fintype.card I : ℝ)) := by
    refine spectral_excess hm hn hP' hP he hV' hV (screen_mask m b hcut hp)
      ?_ ?_ ?_ hs hu ?_ hf hg hh hg' ho h
    · exact fun z hz => treeGram_all _ _ n (hcut.full z hz)
    · intro z i j hij
      rw [screens, treeGram_entry _ _ (Nat.zero_le n) i j, hcut.start]
      exact fun k _ => by simp [tagAt, hij]
    · exact fun z => treeGram_nonneg _ _ _ (hcut.terminal z) (hcut.nested z)
    · exact fun i j hij => one_pair hb hc hr ht i j hij (hcol i j)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith only [htest]

/-- No threshold is needed. The full sum of the square excesses is
bounded uniformly in the size of the frequency list. -/
theorem list_excess
    (hb : 0 < b) (hc : ∀ i, m i < b^n) (hr : ∀ i, UnitCell (m i) (r i))
    (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hP' : ∀ i, Measurable (P i)) (hP : ∀ i z, ‖P i z‖ = 1)
    (he : ∀ i j, m i = m j → P i = P j)
    (hV' : Measurable V) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n) (hp : ∀ k ≤ n, Measurable (fun z => p z k))
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ u)
    (ht : GapTests μ ν P p r m b n u)
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hh : ∀ i, energy μ (f i) ≤ 1) (hg' : ∀ i, energy ν (g i) ≤ 1)
    (ho : Orthogonal μ m f)
    (h : ∀ i, s i ≤ ∫ z, (test P f g i z * V z).re ∂μ.prod ν) :
    ∑ i, (s i ^ 2 - 4 * u) ≤ (3 : ℝ)^n * 4 := by
  let D := Fin n → Fin 3
  let colour : I → D := fun i k => ⟨tagAt m b k.val i % 3, Nat.mod_lt _ (by norm_num)⟩
  have hD : (Fintype.card D : ℝ) = (3 : ℝ)^n := by simp [D]
  rw [← hD, ← Fintype.sum_fiberwise colour (fun i => s i ^ 2 - 4 * u)]
  have htD : (Fintype.card D : ℝ) * 4 = ∑ _ : D, (4 : ℝ) := by simp
  rw [htD]
  refine sum_le_sum fun d _ => ?_
  let J := {i // colour i = d}
  let e : J → I := Subtype.val
  have he' : Function.Injective e := Subtype.val_injective
  have hl : GapTests μ ν (P ∘ e) p (r ∘ e) (m ∘ e) b n u :=
    fun i j => ht (e i) (e j)
  refine colour_excess (f := f ∘ e) (g := g ∘ e) (s := s ∘ e) hb (fun i => hc (e i))
    (fun i => hr (e i)) ?_ hm hn (fun i => hP' (e i)) (fun i => hP (e i))
    (fun i j => he (e i) (e j)) hV' hV hcut hp (fun i => hs (e i)) hu hl
    (fun i => hf (e i)) (fun i => hg (e i)) (fun i => hh (e i)) (fun i => hg' (e i))
    (fun i j hij hne => ho (e i) (e j) hij (he'.ne hne)) (fun i => h (e i))
  intro i j k hk
  have hc' : colour i.val = colour j.val := i.property.trans j.property.symm
  exact congrArg (fun r : D => (r ⟨k,hk⟩).val) hc'

theorem spectral_list
    (hb : 0 < b) (hc : ∀ i, m i < b^n) (hr : ∀ i, UnitCell (m i) (r i))
    (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hP' : ∀ i, Measurable (P i)) (hP : ∀ i z, ‖P i z‖ = 1)
    (he : ∀ i j, m i = m j → P i = P j)
    (hV' : Measurable V) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n) (hp : ∀ k ≤ n, Measurable (fun z => p z k))
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ u) (ha : ∀ i, 8 * u ≤ s i ^ 2)
    (ht : GapTests μ ν P p r m b n u)
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hh : ∀ i, energy μ (f i) ≤ 1) (hg' : ∀ i, energy ν (g i) ≤ 1)
    (ho : Orthogonal μ m f)
    (h : ∀ i, s i ≤ ∫ z, (test P f g i z * V z).re ∂μ.prod ν) :
    ∑ i, s i ^ 2 ≤ (3 : ℝ)^n * 8 := by
  have hl := list_excess hb hc hr hm hn hP' hP he hV' hV hcut hp hs hu ht hf hg hh hg' ho h
  have hi : ∑ i, s i ^ 2 ≤ 2 * ∑ i, (s i ^ 2 - 4 * u) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by linarith only [ha i]
  linarith only [hl, hi]

end CircleLists.Integral
