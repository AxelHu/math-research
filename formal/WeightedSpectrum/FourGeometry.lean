import WeightedSpectrum.FourGap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Analytic.Constructions

/-! Verification of the branch hypotheses on the original unit interval.
Both endpoints and the full binary subsystem are present. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset Letter

namespace System
variable (S : System)

theorem symbol_count : Fintype.card Symbol = 4 := by
  rw [Fintype.card_coe]
  decide

theorem no_fixed_point : ¬ ∃ x : ℝ, ∀ e ∈ alphabet, S.letter e x = x := by
  rintro ⟨x,h⟩
  have he := (h (bit 0) (mem_alphabet _)).trans (h (bit 1) (mem_alphabet _)).symm
  norm_num [letter] at he

theorem exact_overlap :
    ∃ u ∈ level 2, ∃ v ∈ level 2, u ≠ v ∧ S.output u = S.output v := by
  refine ⟨[high,low], by simp, [low,high], by simp, by decide, ?_⟩
  apply S.output_eq_iff.mpr
  intro x _
  have ha := S.a_pos
  have hb := S.b_pos
  simp only [act_cons, act_nil, letter]
  field_simp

theorem act_label (w : Word) :
    S.act w = fun x => (S.output w).2 + (S.output w).1 * x :=
  funext (S.act_affine w)

theorem act_derivative (w : Word) (x : ℝ) :
    HasDerivAt (S.act w) (S.output w).1 x := by
  rw [act_label]
  simpa only [mul_one] using
    (((hasDerivAt_id' x).const_mul (S.output w).1).const_add (S.output w).2)

theorem formula (e : Letter) :
    S.letter e = fun x => S.letter e 0 + S.factor e * x := by
  ext x
  cases e <;> simp only [letter, factor] <;> ring

theorem derivative (e : Letter) (x : ℝ) : HasDerivAt (S.letter e) (S.factor e) x := by
  rw [formula]
  simpa only [mul_one] using
    (((hasDerivAt_id' x).const_mul (S.factor e)).const_add (S.letter e 0))

theorem analytic (e : Letter) (x : ℝ) : AnalyticAt ℝ (S.letter e) x := by
  rw [formula]
  exact (analyticAt_const (v := S.letter e 0)).add
    ((analyticAt_const (v := S.factor e)).mul analyticAt_id)

theorem rational (e : Letter) :
    ∃ u v : ℚ, S.letter e = fun x : ℝ => (u : ℝ) + (v : ℝ) * x := by
  cases e with
  | high =>
    refine ⟨0,(S.a:ℚ)/S.b,?_⟩
    ext x
    push_cast
    simp only [letter]
    ring
  | low =>
    refine ⟨0,1/(S.a:ℚ),?_⟩
    ext x
    push_cast
    simp only [letter]
    ring
  | bit d =>
    refine ⟨(d.val:ℚ)/2,1/2,?_⟩
    ext x
    push_cast
    simp only [letter]
    ring

theorem two_branches_cover :
    S.letter (bit 0) '' Set.Icc (0:ℝ) 1 ∪ S.letter (bit 1) '' Set.Icc (0:ℝ) 1 =
      Set.Icc (0:ℝ) 1 := by
  ext x
  constructor
  · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) <;> exact S.letter_range _ hy
  · rintro ⟨hl,hr⟩
    rcases le_total x (1/2) with h|h
    · exact Or.inl ⟨2*x,⟨by linarith, by linarith⟩,by norm_num⟩
    · exact Or.inr ⟨2*x-1,⟨by linarith, by linarith⟩,by norm_num⟩

end System
namespace Example

theorem distinct {e f : Letter}
    (h : Set.EqOn (model.letter e) (model.letter f) (Set.Icc (0 : ℝ) 1)) : e = f := by
  have h₁ := h (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have he := mem_alphabet e
  have hf := mem_alphabet f
  simp only [alphabet, mem_insert, mem_singleton] at he hf
  rcases he with rfl|rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl|rfl <;>
    first | rfl | solve | norm_num [model,System.b] at h₁

theorem law_rational (e : Letter) : ∃ u : ℚ, law.prob e = (u : ℝ) := by
  cases e with
  | high =>
    refine ⟨1/2^109,?_⟩
    norm_num [law,prob,pH]
  | low =>
    refine ⟨1-1/2^109-(1-6/(m:ℚ))/4,?_⟩
    norm_num [law,prob,pL,pH,pM,m_val]
  | bit d =>
    refine ⟨(1-6/(m:ℚ))/8,?_⟩
    norm_num [law,prob,pM,m_val]

end Example
end WeightedSpectrum.Four
