import CutOverlaps.FrameInvoice

/-! Linear accounting with a conditional reference law. Only the three
bounded predictions of the single-copy proof will use this estimate. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Ledger

variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P Q : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T : ℕ)

def total (g : ℕ → F → ℝ) := ∑ t ∈ range T, ∫ x, g t x ∂P

theorem add (g h : ℕ → F → ℝ) :
    total P T (fun t x => g t x + h t x) = total P T g + total P T h := by
  simp only [total,integral_add Integrable.of_finite Integrable.of_finite,sum_add_distrib]

theorem sub (g h : ℕ → F → ℝ) :
    total P T (fun t x => g t x - h t x) = total P T g - total P T h := by
  simp only [total,integral_sub Integrable.of_finite Integrable.of_finite,sum_sub_distrib]

omit [MeasurableSingletonClass F] [Fintype F] [IsProbabilityMeasure P] in
theorem scale (r : ℝ) (g : ℕ → F → ℝ) :
    total P T (fun t x => r*g t x) = r*total P T g := by
  simp only [total,integral_const_mul,mul_sum]

omit [MeasurableSingletonClass F] [Fintype F] in
theorem fixed (r : ℝ) :
    total P T (fun _ _ => r) = T*r := by
  simp [total]

theorem monotone {g h : ℕ → F → ℝ} (bound : ∀ t < T, ∀ x, g t x ≤ h t x) :
    total P T g ≤ total P T h :=
  sum_le_sum fun t ht => integral_mono Integrable.of_finite Integrable.of_finite
    (bound t (mem_range.mp ht))

theorem bound {g : ℕ → F → ℝ} {r : ℝ} (h : ∀ t < T, ∀ x, g t x ≤ r) :
    total P T g ≤ T*r :=
  (monotone P T (h := fun _ _ => r) h).trans_eq (fixed P T r)

def avg (C : Cells F) (f : F → ℝ) (x : F) := (Kernel.sample Q (C.atPoint x)).mean f

def mix (D : ℕ → Cells F) (g : ℕ → F → ℝ) (t : ℕ) := avg Q (D t) (g t)

theorem stable {C : Cells F} {x y : F} (h : y ∈ C.atPoint x) (f : F → ℝ) :
    avg Q C f y = avg Q C f x := by rw [avg,avg,C.stable h]

theorem avg_cost (C : Cells F) (f : F → ℝ) :
    (∫ x, avg Q C f x ∂Q) = ∫ x, f x ∂Q := Kernel.expectation C Q f

theorem sample_eq (C : Cells F) (f : F → ℝ) (x : F) :
    avg Q C f x = ∫ i, f ((Kernel.sample Q (C.atPoint x)).value i)
      ∂(Kernel.sample Q (C.atPoint x)).mass := by
  rw [Law.integrate]
  rfl

theorem avg_add (C : Cells F) (x : F) (f g : F → ℝ) :
    avg Q C (fun y => f y + g y) x = avg Q C f x + avg Q C g x := by
  simp only [sample_eq,integral_add Integrable.of_finite Integrable.of_finite]

theorem avg_scale (C : Cells F) (x : F) (r : ℝ) (f : F → ℝ) :
    avg Q C (fun y => r*f y) x = r*avg Q C f x := by
  simp only [sample_eq,integral_const_mul]

theorem avg_fixed (C : Cells F) (x : F) (r : ℝ) :
    avg Q C (fun _ => r) x = r := by
  rw [sample_eq,integral_const,probReal_univ,one_smul]

theorem avg_mono {C : Cells F} {x : F} (live : 0 < Q.real (C.atPoint x))
    {f g : F → ℝ} (h : ∀ y ∈ C.atPoint x, f y ≤ g y) :
    avg Q C f x ≤ avg Q C g x := by
  rw [sample_eq,sample_eq]
  exact integral_mono Integrable.of_finite Integrable.of_finite
    (fun i => h _ (Kernel.supported Q _ live i))

theorem avg_equal {C : Cells F} {x : F} (live : 0 < Q.real (C.atPoint x))
    {f g : F → ℝ} (h : ∀ y ∈ C.atPoint x, f y = g y) :
    avg Q C f x = avg Q C g x :=
  le_antisymm (avg_mono Q live fun y hy => (h y hy).le)
    (avg_mono Q live fun y hy => (h y hy).ge)

theorem tower {C B : Cells F} (h : B.refines C) {x : F}
    (live : 0 < Q.real (C.atPoint x)) (f : F → ℝ) :
    avg Q C (avg Q B f) x = avg Q C f x := by
  rw [avg,avg,Kernel.mean Q _ live,Kernel.mean Q _ live]
  have u : MeasurableSet[Kernel.space B] (C.atPoint x) := by
    intro y z hz
    have e : C.atPoint z = C.atPoint y := C.stable (h y hz)
    constructor
    · intro hy
      rw [←C.stable hy,←e]
      exact C.mem z
    intro hxy
    rw [←C.stable hxy,e]
    exact C.mem y
  apply congrArg (· / Q.real (C.atPoint x))
  refine (setIntegral_congr_ae (C.meas _) ?_).trans (setIntegral_condExp
    (Kernel.sub B) Integrable.of_finite u)
  filter_upwards [Kernel.conditional B Q f] with y hy _
  exact hy

end CutOverlaps.Dictionary.Ledger
