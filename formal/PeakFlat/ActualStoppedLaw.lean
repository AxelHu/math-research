import PeakFlat.FirstStoppedMixture
import Mathlib.Tactic

/-! Unfold the real self-similar measure down to the first naturally
stopped prefix. The leaves carry actual affine pushforwards of the same
law, with no appeal to an assumed characteristic recurrence. -/
noncomputable section
namespace PeakFlat.ActualStoppedLaw
open MeasureTheory Measure Set Module Finset FirstStoppedMixture
open scoped ENNReal

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]

structure AffineState (V W : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] where
  linear : V→L[ℝ] W
  offset : W
  scale : ℝ

def eval (s : AffineState V W) (x : V) := s.linear x+s.offset

def next (s : AffineState V W) (L : V→L[ℝ] V) (w : V) (r : ℝ) : AffineState V W :=
  ⟨s.linear.comp L,s.linear w+s.offset,r*s.scale⟩

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] in
theorem eval_next (s : AffineState V W) (L : V→L[ℝ] V) (w : V) (r : ℝ) :
    eval (next s L w r)=(eval s) ∘ (fun x=>L x+w) := by
  funext x
  change s.linear (L x)+(s.linear w+s.offset)=s.linear (L x+w)+s.offset
  rw [map_add,add_assoc]

def branch {J : ℕ} (p : Fin J→ℝ≥0∞) (L : Fin J→V→L[ℝ] V) (w : Fin J→V)
    (r : Fin J→ℝ) (s : AffineState V W) : List (ℝ≥0∞×AffineState V W) :=
  List.ofFn (fun i=>(p i,next s (L i) (w i) (r i)))

theorem actual_first_stopped_mixture {J : ℕ}
    (ν : Measure V) (p : Fin J→ℝ≥0∞) (L : Fin J→V→L[ℝ] V) (w : Fin J→V)
    (r : Fin J→ℝ)
    (hν : ν=∑ i,p i • ν.map (fun x=>L i x+w i))
    (stop : AffineState V W→Bool) (s : AffineState V W) (N : ℕ) :
    ((stoppedLeaves stop (branch p L w r) N s).map (fun q=>q.1 • ν.map (eval q.2))).sum =
      ν.map (eval s) := by
  refine stoppedLeaves_sums_recursion stop (branch p L w r) (fun q=>ν.map (eval q)) ?_ N s
  intro q _
  have hEval : Measurable (eval q) := by unfold eval; fun_prop
  let M := Measure.mapₗ (eval q)
  have hMu := congrArg M hν
  have hN (i : Fin J) :
      M (ν.map (fun x=>L i x+w i))=ν.map (eval (next q (L i) (w i) (r i))) := by
    have hm : Measurable (fun x=>L i x+w i) := by fun_prop
    change (Measure.mapₗ (eval q)) (ν.map (fun x=>L i x+w i))=_
    rw [Measure.mapₗ_apply_of_measurable hEval,Measure.map_map hEval hm,eval_next]
  simp only [branch,List.map_ofFn,Function.comp_apply,List.sum_ofFn]
  calc
    _ = M ν := (Measure.mapₗ_apply_of_measurable hEval ν).symm
    _ = M (∑ i,p i • ν.map (fun x=>L i x+w i)) := hMu
    _ = _ := by simp only [_root_.map_sum,map_smul,hN]

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] in
theorem actual_stopped_scales {J : ℕ} (p : Fin J→ℝ≥0∞) (L : Fin J→V→L[ℝ] V) (w : Fin J→V)
    (r : Fin J→ℝ) {a β ρ : ℝ} (ha : 0<a) (hβ : 0≤β)
    (haR : ∀ i,a≤r i) (hRβ : ∀ i,r i≤β)
    (s : AffineState V W) (N : ℕ) (hρ : 0<ρ)
    (hLo : a*ρ≤s.scale) (hDepth : β^N*s.scale≤ρ) :
    ∀ q∈stoppedLeaves (fun u=>decide (u.scale≤ρ)) (branch p L w r) N s,
      a*ρ≤q.2.scale ∧ q.2.scale≤ρ := by
  -- Use the same transition proof as the real-weighted lemma; the
  -- contraction estimate is independent of the semiring of weights.
  classical
  induction N generalizing s with
  | zero =>
    intro q hq
    simp [stoppedLeaves] at hq
    subst q
    exact ⟨hLo,by simpa using hDepth⟩
  | succ N ih =>
    intro u hu
    by_cases hs : s.scale≤ρ
    · simp [stoppedLeaves,hs] at hu
      subst u
      exact ⟨hLo,hs⟩
    · simp only [stoppedLeaves,decide_eq_true_eq,hs,if_false,List.mem_flatMap,List.mem_map] at hu
      obtain ⟨q,hq,z,hz,rfl⟩ := hu
      obtain ⟨i,rfl⟩ : ∃ i : Fin J,(p i,next s (L i) (w i) (r i))=q :=
        List.mem_ofFn.mp hq
      have hs' : ρ<s.scale := lt_of_not_ge hs
      have hs0 := (hρ.trans hs').le
      have hLower : a*ρ≤(next s (L i) (w i) (r i)).scale :=
        (mul_le_mul_of_nonneg_left hs'.le ha.le).trans (mul_le_mul_of_nonneg_right (haR i) hs0)
      have hDepth' : β^N*(next s (L i) (w i) (r i)).scale≤ρ := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRβ i) hs0)
          (pow_nonneg hβ _)).trans ?_
        rwa [←mul_assoc,←pow_succ]
      exact ih _ hLower hDepth' z hz

#print axioms actual_first_stopped_mixture
#print axioms actual_stopped_scales
end PeakFlat.ActualStoppedLaw
