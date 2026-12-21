import CutOverlaps.HausdorffRate

/-! Two-sided comparisons for every future event and every finite
backward history. One exceptional set of endpoints handles every
history length. No word or future event enters this set. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Continuations
open Grid

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Process A) {θ δ : ℝ}

def row (b : ℕ) (x : Path A) :=
  {y | (rightReading A).read b y = (rightReading A).read b x}

theorem row_measurable (b : ℕ) (x : Path A) : MeasurableSet (row b x) :=
  (rightReading A).measurable _ _

theorem row_earlier (b : ℕ) (x : Path A) : earlier (row b x) := by
  intro y z eq
  have e : (rightReading A).read b y = (rightReading A).read b z :=
    funext fun i => eq ((0:ℤ)+i.val + -(b:ℤ)) (by omega)
  simp only [row,mem_setOf_eq,e]

theorem independent (b : ℕ) (x : Path A) {V : Set (Path A)}
    (late : later 0 V) (mV : MeasurableSet V) :
    (joint p.law 0).real (row b x ∩ V) = p.law.real (row b x) * p.law.real V := by
  have e : splice (A := A) 0 ⁻¹' (row b x ∩ V) = row b x ×ˢ V := by
    rw [preimage_inter,(row_earlier b x).in_left,late.in_right]
    ext z
    simp
  rw [joint,measureReal_def,Measure.map_apply (measurable_splice _)
    ((row_measurable b x).inter mV),e]
  exact measureReal_prod_prod _ _

def Comparison (L H θ : ℝ) (x : Path A) : Prop :=
  ∀ b : ℕ, ∀ V : Set (Path A), later 0 V → MeasurableSet V →
    p.law.real (row b x) * p.law.real V ≤
      L * p.law.real (row b x ∩ V) + θ * p.law.real (row b x) ∧
    p.law.real (row b x ∩ V) ≤
      H * (p.law.real (row b x) * p.law.real V) + θ * p.law.real (row b x)

variable [Countable A]

theorem cut_tail {P Q : Measure (Path A)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (ac : Q ≪ P) (pos : 0 < θ) (small : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ E : Set (Path A), MeasurableSet E ∧ p.law.real E < δ ∧
      ∀ x ∉ E, ∀ b : ℕ, ∀ V : Set (Path A), MeasurableSet V →
        Q.real (row b x ∩ V) ≤ D * P.real (row b x ∩ V) + θ * p.law.real (row b x) := by
  obtain ⟨D,hD,h⟩ := choose_high ac (mul_pos pos small)
  let r := rightReading A
  let S := high P Q D
  let E := r.exceptional p.law Q S θ
  refine ⟨D,hD,E,r.exceptional_measurable _ _ _ _,?_,?_⟩
  · exact (mul_lt_mul_iff_right₀ pos).mp ((r.weak p.law Q S θ
      (high_measurable _ _ _) pos.le).trans_lt h)
  intro x hE b V mV
  have tail : Q.real (S ∩ row b x) ≤ θ * p.law.real (row b x) := by
    exact le_of_not_gt (fun hit => hE ⟨b,hit⟩)
  exact (localized ac (zero_le_one.trans hD) ((row_measurable b x).inter mV)
    (show row b x ∩ V ⊆ row b x from inter_subset_left)).trans (add_le_add le_rfl tail)

theorem endpoints (pos : 0 < θ) (small : 0 < δ) :
    ∃ L H : ℝ, 1 ≤ L ∧ 1 ≤ H ∧
      ∃ E : Set (Path A), MeasurableSet E ∧ p.law.real E < δ ∧
        ∀ x ∉ E, Comparison p L H θ x := by
  obtain ⟨L,hL,E,mE,smallE,forward⟩ := cut_tail p p.cut pos (half_pos small)
  obtain ⟨H,hH,F,mF,smallF,reverse⟩ := cut_tail p p.reverse_cut pos (half_pos small)
  refine ⟨L,H,hL,hH,E ∪ F,mE.union mF,(measureReal_union_le _ _).trans_lt ?_,?_⟩
  · linarith only [smallE,smallF]
  intro x hx b V late mV
  rw [←independent p b x late mV]
  exact ⟨forward x (fun h => hx (Or.inl h)) b V mV,reverse x (fun h => hx (Or.inr h)) b V mV⟩

end CutOverlaps.Continuations
