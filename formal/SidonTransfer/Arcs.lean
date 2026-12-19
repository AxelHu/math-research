import SidonTransfer.Weights
import SidonTransfer.AffineShell
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SidonTransfer.Affine

def coord (q : Circle) : ℝ := (AddCircle.equivIoc (1:ℝ) 0 q).1
def arc (a b : ℝ) := coord ⁻¹' Ioc a b
lemma coord_measurable : Measurable coord :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
lemma coord_rep (q : Circle) : ((coord q : ℝ) : Circle) = q :=
  (AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply q
lemma arc_measurable (a b : ℝ) : MeasurableSet (arc a b) := coord_measurable measurableSet_Ioc

lemma arc_measure {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    circle.real (arc a b) = b-a := by
  have hvol : (volume : Measure Circle) = circle := by
    simpa [circle] using (@AddCircle.volume_eq_smul_haarAddCircle (1:ℝ) _)
  rw [measureReal_def,←hvol, AddCircle.add_projection_respects_measure 1 0 (arc_measurable a b)]
  have eq : (QuotientAddGroup.mk ⁻¹' arc a b ∩ Ioc 0 (0+1:ℝ)) = Ioc a b := by
    ext x
    constructor
    · rintro ⟨hx,hm⟩
      change (AddCircle.equivIoc (1:ℝ) 0 (x:Circle)).1 ∈ Ioc a b at hx
      simpa [AddCircle.equivIoc_coe_eq hm] using hx
    · intro hx
      have hm : x ∈ Ioc 0 (0+1:ℝ) := ⟨lt_of_le_of_lt ha hx.1,by linarith [hx.2]⟩
      refine ⟨?_,hm⟩
      change (AddCircle.equivIoc (1:ℝ) 0 (x:Circle)).1 ∈ Ioc a b
      simpa [AddCircle.equivIoc_coe_eq hm] using hx
  rw [eq,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

def start (w : ℕ → ℝ) (j : ℕ) := 3*∑ i ∈ Finset.range j, w i
def stripe (w : ℕ → ℝ) (j : ℕ) := arc (start w j) (start w j+w j)

lemma start_succ (w : ℕ → ℝ) (i : ℕ) : start w (i+1) = start w i +3*w i := by
  simp [start,Finset.sum_range_succ,mul_add]
lemma start_mono {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) : Monotone (start w) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [start_succ]
  linarith [hw i]

/-- Place all arcs in the same quarter circle with the separating gaps of the
paper.  A prefix bound rather than an infinite-sum assumption suffices. -/
theorem stripe_data {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) (hm : Antitone w)
    (hs : ∀ j, ∑ i ∈ Finset.range j, w i ≤ 1/16) :
    (∀ j, MeasurableSet (stripe w j) ∧ circle.real (stripe w j) = w j) ∧
    (∀ j q, q ∈ stripe w j → 0 ≤ coord q ∧ coord q ≤ 1/4) ∧
    (∀ j p q, p ∈ stripe w j → q ∈ stripe w j → coord p-coord q ≤ w j) ∧
    ∀ i j k p q, p ∈ stripe w i → q ∈ stripe w j → i < j → j ≤ k →
      w k < coord q - coord p := by
  have lo (i : ℕ) : 0 ≤ start w i := by
    unfold start; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => (hw j).le))
  have hi (i : ℕ) : start w i + w i ≤ 1/4 := by
    have hp := hs (i+1)
    rw [Finset.sum_range_succ] at hp
    unfold start
    linarith [hw i]
  refine ⟨fun j => ⟨arc_measurable _ _,?_⟩,?_,?_,?_⟩
  · unfold stripe; rw [arc_measure (lo _) (by linarith [hw j]) (by linarith [hi j])]
    ring
  · intro j q h; exact ⟨(lo _).trans h.1.le,h.2.trans (hi _)⟩
  · intro j p q hp hq
    linarith [hp.2,hq.1]
  · intro i j k p q hp hq hij hjk
    have sep : start w (i+1) ≤ start w j := start_mono hw hij
    rw [start_succ] at sep
    have hk : w k ≤ w i := hm (hij.le.trans hjk)
    linarith [hp.2,hq.1,hw i]


/-- Paper-shaped shell sampling, with its actual normalised logarithmic
weights and polynomial size cutoff.  The common offset replaces the tent
bound without changing the deterministic alignment argument. -/
theorem weighted_shells (r : ℝ) (hr : 1 < r) (U : ℕ → Finset ℤ) :
    ∃ z : Torus, let w := SidonTransfer.Weights.w r
      ∀ᶠ (j : ℕ) in Filter.atTop, (j+1)^6 ≤ (U j).card →
        (U j).card * w j / 2 ≤ ((selected (U j) (stripe w j) z).card : ℝ) := by
  let w := SidonTransfer.Weights.w r
  obtain ⟨hw,hm,hs⟩ := SidonTransfer.Weights.normalized hr
  obtain ⟨data,_⟩ := stripe_data hw hm hs
  obtain ⟨z,hz⟩ := large_scales U (stripe w) (fun j => (data j).1)
  use z
  filter_upwards [hz,SidonTransfer.Weights.size_cutoff r] with j hj hb
  intro hcard
  have hcast : ((j:ℝ)+1)^6 ≤ (U j).card := by exact_mod_cast hcard
  have hbound : ((j:ℝ)+1)^2 ≤ (U j).card*w j :=
    hb.trans (mul_le_mul_of_nonneg_right hcast (hw j).le)
  have e : circle.real (stripe w j) = w j := (data j).2
  rw [e] at hj
  exact hj hbound

end SidonTransfer.Affine
