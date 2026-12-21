import CircleLists.Integral.Moment

/-! From the retained singular pairs themselves to the integrated bound. -/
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

def Witnesses.eighth {R : X × Y → ℂ} (D : Witnesses μ ν R V u) :=
  ∑ i, D.s i ^ 8

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem Witnesses.fee {R : X × Y → ℂ} (D : Witnesses μ ν R V u)
    (h : ∀ i, θ ^ 2 ≤ D.s i ^ 2) :
    θ ^ 6 * D.mass ≤ D.eighth ∧ (0 < D.mass → θ ^ 2 ≤ D.mass) := by
  constructor
  · unfold Witnesses.mass Witnesses.eighth
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hc := pow_le_pow_left₀ (sq_nonneg θ) (h i) 3
    calc
      _ = (θ ^ 2) ^ 3 * D.s i ^ 2 := by ring
      _ ≤ (D.s i ^ 2) ^ 3 * D.s i ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = D.s i ^ 8 := by ring
  · intro hp
    have hn : Nonempty (Fin D.count) := by
      by_contra! he
      simp [Witnesses.mass] at hp
    obtain ⟨i⟩ := hn
    exact (h i).trans (single_le_sum (f := fun j => D.s j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i))

/-- Neither the choice of singular pairs nor their cardinality has any
measurability hypothesis. Only the scalar data F and I are integrated. -/
theorem eighth_windows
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
    (hret : ∀ j t, t ∈ E j → ∃ D : Witnesses μ ν (P t) V u,
      F t ≤ D.mass ∧ D.eighth ≤ I t ∧ ∀ i, θ ^ 2 ≤ D.s i ^ 2) :
    θ ^ 8 * (∫ t in ⋃ j, E j, F t ∂Ω) ≤ W * ((3 : ℝ)^n * 8) := by
  refine moment_windows hb hE hne hW hF hc hs hm hn hP' hP hV' hV hcut hp hu ht hI hlocal ?_ ?_
  · intro j t ht
    obtain ⟨D, h1, h2, h3⟩ := hret j t ht
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ ^ 6)).trans
      ((D.fee h3).1.trans h2)
  · intro j t ht
    obtain ⟨D, h1, _, h3⟩ := hret j t ht
    exact ⟨D, fun h => (D.fee h3).2 (h.trans_le h1)⟩

end CircleLists.Integral
