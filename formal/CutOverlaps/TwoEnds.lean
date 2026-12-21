import CutOverlaps.Comparison

/-! Simultaneous truncation at both ends. We use the actual density
of each experiment with respect to the stationary law. The two
exceptional events work pointwise, for arbitrary index sets. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  {p : Process A} {ν : ι → Measure (Future A)} [∀ j, IsProbabilityMeasure (ν j)]

def conditionalTail (p : Process A) (ν : Measure (Future A)) (D : ℝ)
    {b : ℕ} (w : Word A b) : ℝ :=
  let Q := experiment p b ν
  Q.real (high p.law Q D ∩ wordEvent w) / Q.real (wordEvent w)

def discarded (p : Process A) (ν : Measure (Future A)) (D ε : ℝ) (b : ℕ) :=
  {w : Word A b | ε < conditionalTail p ν D w}

structure Ends (p : Process A) (ν : ι → Measure (Future A)) (ε η : ℝ) where
  D : ℝ
  large : 1 < D
  minus : Set (Path A)
  plus : Set (Path A)
  mminus : MeasurableSet minus
  mplus : MeasurableSet plus
  left : ∀ x y : Path A, (∀ j, 0 ≤ j → x j = y j) → (x ∈ minus ↔ y ∈ minus)
  right : ∀ x y : Path A, (∀ j, j < 0 → x j = y j) → (x ∈ plus ↔ y ∈ plus)
  small_minus : p.law.real minus ≤ η
  small_plus : p.law.real plus ≤ η
  ac : ∀ b j, experiment p b (ν j) ≪ p.law
  cover : ∀ b j, block 0 b ⁻¹' discarded p (ν j) D ε b ⊆
    minus ∪ (shift (b : ℤ) ⁻¹' plus)

variable [Countable A]

omit [MeasurableSingletonClass A] [Countable A] [∀ j, IsProbabilityMeasure (ν j)] in
theorem Ends.good {ε η : ℝ} (e : Ends p ν ε η) (j : ι) {b : ℕ} (w : Word A b)
    (h : w ∉ discarded p (ν j) e.D ε b) : conditionalTail p (ν j) e.D w ≤ ε :=
  le_of_not_gt h

omit [Countable A] in
theorem ratio_bound (hν : FamilyAC (base p) ν) {ε D L M : ℝ}
    (hε : 0 < ε) (hD : 0 < D) (hL : 0 < L) (hM : 0 < M)
    (bound : ∀ j E, MeasurableSet E → (ν j).real E ≤ D * (base p).real E + ε/4)
    (j : ι) {b : ℕ} {w : Word A b} {x : Path A} (hx : x ∈ wordEvent w)
    (gL : shift b x ∉ endSet p (rightReading A) L (ε/(8*D)))
    (gM : x ∉ endSet p (leftReading A) M (ε/(8*D*L))) :
    conditionalTail p (ν j) (2*D*L*M) w ≤ ε := by
  let Q := experiment p b (ν j)
  let E := high p.law Q (2*D*L*M) ∩ wordEvent w
  have hE : MeasurableSet E := (high_measurable _ _ _).inter (word_measurable w)
  have low : 2*D*L*M * p.law.real E ≤ Q.real E := high_lower
    (experiment_ac p b _ (hν.ac j)) (by positivity) hE inter_subset_left
  have up := both_domination p hD.le (by positivity : 0 ≤ ε/4) (bound j) hx
    hL.le hM.le (by positivity : 0 ≤ ε/(8*D)) gL gM hE inter_subset_right
  have cancel : D * L * (ε/(8*D*L)) + D * (ε/(8*D)) + ε/4 = ε/2 := by
    field_simp
    ring
  rw [cancel] at up
  change Q.real E / Q.real (wordEvent w) ≤ ε
  rw [show Q.real (wordEvent w) = p.law.real (wordEvent w) from experiment_mass _ _ _ _]
  by_cases hz : p.law.real (wordEvent w) = 0
  · rw [hz,div_zero]
    exact hε.le
  apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr
  change Q.real E ≤ _ at up
  linarith only [up,low]

theorem two_ends (hν : FamilyAC (base p) ν) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    Nonempty (Ends p ν ε η) := by
  obtain ⟨D,hD,bound⟩ := hν.bound (show 0 < ε/4 by positivity)
  have d := zero_lt_one.trans_le hD
  obtain ⟨L,hL,sL⟩ := choose_end p (rightReading A)
    (show 0 < ε/(8*D) by positivity) hη
  have l := zero_lt_one.trans_le hL
  obtain ⟨M,hM,sM⟩ := choose_end p (leftReading A)
    (show 0 < ε/(8*D*L) by positivity) hη
  have m := zero_lt_one.trans_le hM
  have big : 1 < 2*D*L*M := by
    calc
      _ < (2:ℝ)*1*1*1 := by norm_num
      _ ≤ _ := by gcongr
  refine ⟨⟨2*D*L*M,big,endSet p (leftReading A) M (ε/(8*D*L)),
    endSet p (rightReading A) L (ε/(8*D)),end_measurable _ _ _ _,end_measurable _ _ _ _,
    fun _ _ => left_only _ _ _,fun _ _ => right_only _ _ _,sM.le,sL.le,
    fun b j => experiment_ac p b _ (hν.ac j),?_⟩⟩
  intro b j x hx
  by_contra hn
  exact (not_lt_of_ge (ratio_bound hν hε d l m bound j (w := block 0 b x)
    (x := x) rfl (fun h => hn (Or.inr h)) (fun h => hn (Or.inl h)))) hx

end CutOverlaps
