import CircleLists.Integral.Bands

/-! Total squared singular mass for an arbitrary finite family of separated frequencies. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A pointwise finite family can be selected independently at each
frequency. No regularity of the choice with respect to frequency is used. -/
structure Witnesses (μ : Measure X) (ν : Measure Y) (P V : X × Y → ℂ) (u : ℝ) where
  count : ℕ
  s : Fin count → ℝ
  f : Fin count → X → ℂ
  g : Fin count → Y → ℂ
  positive : ∀ i, 0 ≤ s i
  threshold : ∀ i, 8 * u ≤ s i ^ 2
  sq_f : ∀ i, Square μ (f i)
  sq_g : ∀ i, Square ν (g i)
  unit_f : ∀ i, energy μ (f i) ≤ 1
  unit_g : ∀ i, energy ν (g i) ≤ 1
  orthogonal : ∀ i j, i ≠ j → (∫ x, f i x * conj (f j x) ∂μ) = 0
  pairing : ∀ i, s i ≤ ∫ z, (P z * f i z.1 * g i z.2 * V z).re ∂μ.prod ν

variable {μ : Measure X} {ν : Measure Y} {V : X × Y → ℂ} {u : ℝ}

def Witnesses.mass {P : X × Y → ℂ} (W : Witnesses μ ν P V u) :=
  ∑ i, W.s i ^ 2

theorem Witnesses.mass_nonneg {P : X × Y → ℂ} (W : Witnesses μ ν P V u) :
    0 ≤ W.mass := sum_nonneg fun _ _ => sq_nonneg _

variable {J : Type*} {P : J → X × Y → ℂ} {m : J → ℕ}

theorem witnesses_orthogonal (hinj : Function.Injective m)
    (W : ∀ j, Witnesses μ ν (P j) V u) :
    Orthogonal μ (fun i : Σ j, Fin (W j).count => m i.1)
      (fun i => (W i.1).f i.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ hab hij
  have e : a = b := hinj hab
  subst b
  exact (W a).orthogonal i j fun e' => hij (e' ▸ rfl)

variable [Fintype J] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {p : X × Y → ℕ → ℝ} {r : J → ℝ} {b n : ℕ}

theorem mass_list
    (hb : 0 < b) (hc : ∀ j, m j < b^n) (hr : ∀ j, UnitCell (m j) (r j))
    (hinj : Function.Injective m) (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hP' : ∀ j, Measurable (P j)) (hP : ∀ j z, ‖P j z‖ = 1)
    (hV' : Measurable V) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n) (hp : ∀ k ≤ n, Measurable (fun z => p z k))
    (hu : 0 ≤ u) (ht : GapTests μ ν P p r m b n u)
    (W : ∀ j, Witnesses μ ν (P j) V u) :
    ∑ j, (W j).mass ≤ (3 : ℝ)^n * 8 := by
  let I := Σ j, Fin (W j).count
  let e : I → J := Sigma.fst
  have he (i j : I) (h : m (e i) = m (e j)) : P (e i) = P (e j) :=
    congrArg P (hinj h)
  have ht' : GapTests μ ν (P ∘ e) p (r ∘ e) (m ∘ e) b n u :=
    fun i j => ht (e i) (e j)
  have h := spectral_list (s := fun i : I => (W i.1).s i.2)
    (f := fun i : I => (W i.1).f i.2) (g := fun i : I => (W i.1).g i.2)
    hb (fun i => hc (e i)) (fun i => hr (e i)) hm hn
    (fun i => hP' (e i)) (fun i => hP (e i)) he hV' hV hcut hp
    (fun i => (W i.1).positive i.2) hu (fun i => (W i.1).threshold i.2) ht'
    (fun i => (W i.1).sq_f i.2) (fun i => (W i.1).sq_g i.2)
    (fun i => (W i.1).unit_f i.2) (fun i => (W i.1).unit_g i.2)
    (witnesses_orthogonal hinj W) (fun i : I => (W i.1).pairing i.2)
  rw [Fintype.sum_sigma] at h
  exact h

end CircleLists.Integral
