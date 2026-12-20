import PriorityChains

/-! Independent statement checks. The recursive bound and the sharpness
obstruction are formulated on the original measure model. -/

open PriorityChains ThreeIndicators.Priority MeasureTheory Finset

#print contribution
#print step
#print bound
#print gap
#print exactTree
#print prescribed
#print squareSum
#print chain
#print paths
#print triangular

#check split_contribution
#check mass_split
#check charges.after
#check charges.of_after
#check exact_iff
#check chain_product
#check increment_long
#check kernel_long
#check baseline

noncomputable section
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {T : ι → Set Ω} {h w : ι → ℝ}

def assigned (μ : Measure Ω) (h : ι → ℝ) (T : ι → Set Ω) : Set ℝ :=
  {v | ∃ E : ι → Set Ω, (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ T i) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧ v = ∑ i, h i*(μ.real (E i))^2}

omit [DecidableEq ι] [IsFiniteMeasure μ] in
theorem unroll_costs : costs μ 2 h T = assigned μ h T := by
  ext v
  norm_num [costs,assigned,spend,Real.rpow_two]

example (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i) (hT : ∀ i, MeasurableSet (T i))
    (hd : 0 < sSup (assigned μ h T)) :
    (∫ ω, Real.sqrt (∑ i, (T i).indicator (fun _ => h i) ω) ∂μ)^2 / sSup (assigned μ h T) ≤
      bound h w (Fintype.card ι) univ (fun x => 1/Real.sqrt x) := by
  rw [← unroll_costs] at hd ⊢
  exact measurable_bound hh hw hT hd

example [Nonempty ι] (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i)
    (hT : ∀ i, MeasurableSet (T i)) (hd : 0 < sSup (assigned μ h T)) :
    (numeratorRoot μ T h)^2 / sSup (assigned μ h T) =
      bound h w (Fintype.card ι) univ kernel ↔
      ∃ s d, s ≠ 0 ∧ exactTree μ T h w (Fintype.card ι) univ kernel s d := by
  rw [← unroll_costs] at hd ⊢
  exact ratio_eq_iff hh hw hT hd

example [Nonempty ι] (hT : ∀ i, MeasurableSet (T i))
    (hd : 0 < sSup (assigned μ (fun _ => 1) T)) :
    (numeratorRoot μ T (fun _ => 1))^2 / sSup (assigned μ (fun _ => 1) T) =
      squareSum (Fintype.card ι) kernel 1 ↔
      ∃ s ≠ 0, prescribed μ T (Fintype.card ι) univ kernel s := by
  rw [← unroll_costs] at hd ⊢
  exact uniform_iff hT hd

example {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hT : ∀ i, MeasurableSet (T i))
    (hd : 0 < sSup (assigned μ (fun i => (z i)^4) T)) :
    (numeratorRoot μ T (fun i => (z i)^4))^2 / sSup (assigned μ (fun i => (z i)^4) T) ≤
      paths z (Fintype.card ι) univ [] := by
  rw [← unroll_costs] at hd ⊢
  exact path_bound hz hT hd

example {n : ℕ} (hn : 0 < n) {c G : ℝ}
    (h : ∀ z : Fin (n+1) → ℝ, (∀ i, 0 < z i) → Antitone z →
      ∀ μ : Measure (Fin (n+1)), IsProbabilityMeasure μ →
      ∀ T : Fin (n+1) → Set (Fin (n+1)), (∀ i, MeasurableSet (T i)) →
      0 < sSup (assigned μ (fun i => (z i)^4) T) →
      (numeratorRoot μ T (fun i => (z i)^4))^2 / sSup (assigned μ (fun i => (z i)^4) T) +
        c*∑ i : Fin n, (1-z i.succ/z i.castSucc)^2 / (1+z i.succ/z i.castSucc) ≤ G) :
    c ≤ (G-((n:ℝ)+1))/n := by
  apply triangular_sharp hn
  intro z hz ha ν hp U hu hd
  rw [unroll_costs] at hd ⊢
  exact h z hz ha ν hp U hu hd
