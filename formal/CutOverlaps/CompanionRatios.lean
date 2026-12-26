import CutOverlaps.CompanionLengths
import CutOverlaps.CompanionStationarity

/-! The cubic renewal process. A marker is the right symbol of the two-letter alphabet. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Cubic

scoped instance discrete : MeasurableSingletonClass (Unit ⊕ Unit) :=
  ⟨fun _ => measurableSet_sum_iff.mpr
    ⟨(Set.to_countable _).measurableSet,(Set.to_countable _).measurableSet⟩⟩

def model : Model Unit Unit where
  w := w
  m := m
  weight := w_pos
  positive := m_pos
  one := total
  size := size
  label := fun _ => 1
  full := fun _ => one_ne_zero
  total := by simp

abbrev letters (n : ℕ) : List Unit := List.replicate n ()

theorem complete (a : List Unit) : a = letters a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.length_cons,letters,List.replicate_succ]
    exact congrArg (List.cons x) ih

def lengths : ℕ ≃ List Unit where
  toFun := letters
  invFun := List.length
  left_inv _ := List.length_replicate
  right_inv a := (complete a).symm

theorem letters_eq (a : List Unit) (n : ℕ) : a = letters n ↔ a.length = n := by
  constructor
  · intro e
    rw [e,List.length_replicate]
  intro e
  exact e ▸ complete a

theorem positions (i : List Unit × List Unit) (z : Pair Unit Unit)
    (a : starts z.1) (b : starts z.2) (u v : ℕ) :
    atCut i z ∈ gap u v ↔ i = (letters u,letters v) := by
  rw [gap_cut i z a b,Prod.ext_iff,letters_eq,letters_eq]

theorem weight (a b : List Unit) : model.part (a ++ b) =
    ENNReal.ofReal (p (a.length+b.length) / m) := by
  change ENNReal.ofReal (1/m) * ENNReal.ofReal (p (a ++ b).length) = _
  rw [← ENNReal.ofReal_mul (one_div_pos.mpr m_pos).le,List.length_append,one_div,
    div_eq_inv_mul]

theorem tail_mass (u : ℕ) :
    (∑' t, model.part (letters u ++ t)) = ENNReal.ofReal (tail u / m) := by
  rw [← lengths.tsum_eq (fun t => model.part (letters u ++ t))]
  have h := (tail_sum u).div_const m
  rw [←h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun i => (div_pos (p_pos (u+i)) m_pos).le) h.summable]
  exact tsum_congr fun i => by rw [weight]; simp [lengths,letters]
end Cubic
end CutOverlaps.Renewal
end

/-! Exact joint and independent laws of the distances from a stationary cut to its bounding renewal times. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Cubic

variable (W : Wall model)

theorem actual (u v : ℕ) : W.law.real (gap u v) = p (u+v) / m := by
  rw [Measure.real_def,W.inspect (gap_measurable u v) (letters u) (letters v)
    (fun i z a b => positions i z a b u v),weight]
  simp only [letters,List.length_replicate,ENNReal.toReal_ofReal (div_pos (p_pos _) m_pos).le]

theorem tail_mass_left (v : ℕ) :
    (∑' t, model.part (t ++ letters v)) = ENNReal.ofReal (tail v / m) := by
  rw [← tail_mass v]
  exact tsum_congr fun t => by rw [weight,weight,add_comm]

theorem independent (u v : ℕ) :
    (joint W.law 0).real (gap u v) = tail u * tail v / m^2 := by
  rw [Measure.real_def,W.separate (gap_measurable u v) (letters u) (letters v)
    (fun i z a b => positions i z a b u v),tail_mass,tail_mass_left,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos (tail_pos _) m_pos).le,
    ENNReal.toReal_ofReal (div_pos (tail_pos _) m_pos).le]
  ring

def ratio (u v : ℕ) := (joint W.law 0).real (gap u v) / W.law.real (gap u v)

theorem comparison_eq (u v : ℕ) :
    ratio W u v = tail u * tail v / (m * p (u+v)) := by
  rw [ratio,independent,actual]
  have pm := m_pos
  have pp := p_pos (u+v)
  field_simp
end Cubic
end CutOverlaps.Renewal
end

/-! Neither cut law is bounded by a constant multiple of the other, even on cylinders with two prescribed markers. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Cubic

variable (W : Wall model)

theorem diagonal_bound (n : ℕ) :
    C/(16*m)/((n:ℝ)+1) ≤ ratio W n (n+1) ∧
    ratio W n (n+1) ≤ (32*C/m)/((n:ℝ)+1) := by
  rw [comparison_eq,show n+(n+1) = 2*n+1 by omega]
  exact diagonal n

theorem boundary_bound (n : ℕ) :
    1/(2*m)*((n:ℝ)+1) ≤ ratio W 0 n ∧ ratio W 0 n ≤ (2/m)*((n:ℝ)+1) := by
  rw [comparison_eq,zero_add]
  exact boundary n

theorem cylinder_ratios (M : ℝ) (h : 0 < M) :
    ∃ n : ℕ, ∀ k ≥ n,
      M * (joint W.law 0).real (gap k (k+1)) < W.law.real (gap k (k+1)) ∧
      M * W.law.real (gap 0 k) < (joint W.law 0).real (gap 0 k) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (M*(32*C/m)) (M*(2*m)))
  refine ⟨n,?_⟩
  intro k hk
  have lo := lt_of_lt_of_le hn (Nat.cast_le.mpr hk)
  have positive (a b : ℕ) : 0 < W.law.real (gap a b) := by
    rw [actual]
    exact div_pos (p_pos _) m_pos
  have pm := m_pos
  constructor
  · have high : M * ratio W k (k+1) < 1 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (diagonal_bound W k).2 h.le)
      rw [← mul_div_assoc,div_lt_one (by positivity : 0 < (k:ℝ)+1)]
      exact (le_max_left _ _).trans_lt (lo.trans (lt_add_one _))
    rw [ratio,← mul_div_assoc,div_lt_one (positive _ _)] at high
    exact high
  rw [← lt_div_iff₀ (positive _ _)]
  apply lt_of_lt_of_le _ (boundary_bound W k).1
  rw [one_div,inv_mul_eq_div,lt_div_iff₀ (by positivity : 0 < 2*m)]
  exact (le_max_right _ _).trans_lt (lo.trans (lt_add_one _))

theorem renewal :
    ∃ P : Process (Unit ⊕ Unit), P.Positive ∧ P.law ≪ joint P.law 0 ∧
      (∀ a b, P.law.real (gap a b) = p (a+b) / m ∧
        (joint P.law 0).real (gap a b) = tail a * tail b / m^2) ∧
      ∀ M : ℝ, 0 < M → ∃ n : ℕ, ∀ k ≥ n,
        M * (joint P.law 0).real (gap k (k+1)) < P.law.real (gap k (k+1)) ∧
        M * P.law.real (gap 0 k) < (joint P.law 0).real (gap 0 k) := by
  obtain ⟨w⟩ := exists_wall model
  exact ⟨w.process,w.positive,w.reverse_cut,fun a b => ⟨actual w a b,independent w a b⟩,
    cylinder_ratios w⟩
end Cubic
end CutOverlaps.Renewal
end
