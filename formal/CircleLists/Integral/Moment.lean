import CircleLists.Integral.Windows

/-! Packing windows by a local moment. The selected point need not
be typical for the moment measure, and the measurable majorant may
be evaluated on an arbitrary radial measure. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

open scoped ENNReal Function

variable {J : Type*} [Fintype J]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {P : ℝ → X × Y → ℂ} {V : X × Y → ℂ} {p : X × Y → ℕ → ℝ}
  {Ω : Measure ℝ} {E : J → Set ℝ} {F I : ℝ → ℝ} {b n : ℕ} {u a W θ : ℝ}

/-- The eighth moment controls the square sum at cost θ⁻⁶ on each
interval. The other θ⁻² counts occupied intervals by the separated
list inequality. The right side is written without division. -/
theorem moment_windows
    (hb : 0 < b)
    (hE : ∀ j, MeasurableSet (E j))
    (hne : ∀ j, (E j).Nonempty) (hW : 0 ≤ W)
    (hF : ∀ j, IntegrableOn F (E j) Ω)
    (hc : ∀ j t, t ∈ E j → 0 ≤ t + a ∧ t + a < (b : ℝ)^n)
    (hs : ∀ i j, i ≠ j → ∀ s ∈ E i, ∀ t ∈ E j, 1 ≤ |s - t|)
    (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hP' : ∀ t, Measurable (P t)) (hP : ∀ t z, ‖P t z‖ = 1)
    (hV' : Measurable V) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n) (hp : ∀ k ≤ n, Measurable (fun z => p z k))
    (hu : 0 ≤ u)
    (ht : ∀ i j, i ≠ j → ∀ s ∈ E i, ∀ t ∈ E j, ∀ k < n,
      (b : ℝ)^k ≤ |s - t| → |s - t| ≤ (b : ℝ)^(k+1) →
      LineBound μ ν (fun z => (p z (k+1) : ℂ) * (P s z * conj (P t z))) u)
    (hI : ∀ j, IntegrableOn I (E j) Ω)
    (hlocal : ∀ j, (∫ t in E j, I t ∂Ω) ≤ W)
    (htrace : ∀ j t, t ∈ E j → θ ^ 6 * F t ≤ I t)
    (hdata : ∀ j t, t ∈ E j → ∃ D : Witnesses μ ν (P t) V u, 0 < F t → θ ^ 2 ≤ D.mass) :
    θ ^ 8 * (∫ t in ⋃ j, E j, F t ∂Ω) ≤ W * ((3 : ℝ)^n * 8) := by
  classical
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    have h := hs i j hij t hi t hj
    norm_num at h
  have hpick (j : J) : ∃ r ∈ E j, (0 < ∫ t in E j, F t ∂Ω) → 0 < F r := by
    by_cases hj : 0 < ∫ t in E j, F t ∂Ω
    · by_contra! h
      exact hj.not_ge (setIntegral_nonpos (hE j) (fun t ht => (h t ht).2))
    · obtain ⟨r, hr⟩ := hne j
      exact ⟨r, hr, fun h => (hj h).elim⟩
  choose r hr hr' using hpick
  choose D hD using (fun j => hdata j (r j) (hr j))
  let m (j : J) := ⌊r j + a⌋₊
  let x (j : J) := r j + a
  have hcell (j : J) : UnitCell (m j) (x j) :=
    ⟨Nat.floor_le (hc j _ (hr j)).1, Nat.lt_floor_add_one _⟩
  have hcap (j : J) : m j < b^n := by
    have h := (hcell j).1.trans_lt (hc j _ (hr j)).2
    exact_mod_cast h
  have he (i j : J) : x i - x j = r i - r j := by simp [x]
  have hinj := cell_injective hcell (fun i j hij => by
    rw [he]
    exact hs i j hij _ (hr i) _ (hr j))
  have htest : GapTests μ ν (P ∘ r) p x m b n u := by
    intro i j hij k hk
    rw [he]
    exact ht i j (ne_of_apply_ne m hij) _ (hr i) _ (hr j) k hk
  have hlist := mass_list hb hcap hcell hinj hm hn (fun j => hP' (r j))
    (fun j => hP (r j)) hV' hV hcut hp hu htest D
  rw [integral_iUnion_fintype hE hdis hF]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlist hW)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : 0 < ∫ t in E j, F t ∂Ω
  · have hmom : θ ^ 6 * (∫ t in E j, F t ∂Ω) ≤ W := by
      rw [← integral_const_mul]
      exact (setIntegral_mono_on ((hF j).const_mul _) (hI j) (hE j) (htrace j)).trans (hlocal j)
    rw [show θ ^ 8 = θ ^ 6 * θ ^ 2 by ring, mul_right_comm]
    exact mul_le_mul hmom (hD j (hr' j hj)) (sq_nonneg _) hW
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hj))
      (mul_nonneg hW (D j).mass_nonneg)

end CircleLists.Integral
