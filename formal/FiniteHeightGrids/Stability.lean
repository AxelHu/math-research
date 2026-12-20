import FiniteHeightGrids.Assignments

/-!
Cost stability for a simultaneous symmetric perturbation of every
entry of every row. No hypothesis about ties or uniqueness is needed.
-/

noncomputable section
namespace FiniteHeightGrids

open Filter Topology

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
variable {a : R → I → ℝ} {q C : ℝ}

def scale (t b : ℝ) (z : Bool) := (1+(if z then t else -t)*b)/2

def halves (a b : R → I → ℝ) (t : ℝ) (p : R × Bool) (i : I) :=
  scale t (b p.1 i) p.2 * a p.1 i

def halfChoice (s : R × Bool → I) (z : Bool) (r : R) := s (r,z)

theorem scale_sum (t b x : ℝ) :
    scale t b true * x + scale t b false * x = x := by
  simp only [scale,if_true,Bool.false_eq_true,if_false]
  ring

omit [Fintype I] [Fintype R] in
theorem take_half (a b : R → I → ℝ) (t : ℝ) (s : R × Bool → I)
    (r : R) (z : Bool) (i : I) :
    take (halves a b t) s (r,z) i = scale t (b r i) z * take a (halfChoice s z) r i := by
  simp only [take,halves,halfChoice]
  split <;> simp

omit [Fintype I] in
theorem halves_zero (a b : R → I → ℝ) (s : R × Bool → I) :
    assign (halves a b 0) s = average a (halfChoice s true) (halfChoice s false) := by
  ext i
  rw [assign,Fintype.sum_prod_type]
  simp only [average,mix,assign,Fintype.sum_bool,take_half,scale,neg_zero,ite_self,zero_mul,
    add_zero,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [mul_add]

omit [Fintype I] in
theorem halves_same (a b : R → I → ℝ) (s : R × Bool → I)
    (hh : ∀ r i, take a (halfChoice s true) r i = take a (halfChoice s false) r i)
    (t : ℝ) : assign (halves a b t) s = assign a (halfChoice s false) := by
  ext i
  rw [assign,Fintype.sum_prod_type,assign]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool,take_half,take_half,hh,scale_sum]

omit [Fintype I] in
theorem halves_embed (a b : R → I → ℝ) (s : R → I) (t : ℝ) :
    assign (halves a b t) (fun p => s p.1) = assign a s :=
  halves_same a b (fun p => s p.1) (fun _ _ => rfl) t

theorem halves_continuous (hq : 1 < q) (a b : R → I → ℝ) (s : R × Bool → I) :
    Continuous (fun t => expense q (assign (halves a b t) s)) := by
  unfold expense moment
  refine continuous_finset_sum _ fun i _ => continuous_const.mul
    (Continuous.rpow_const ?_ (fun _ => Or.inr (zero_lt_one.trans hq).le))
  unfold assign
  refine continuous_finset_sum _ fun p _ => ?_
  simp only [take,halves,scale]
  split
  · split <;> fun_prop
  · exact continuous_const

theorem cost_stable (hq : 1 < q) (ha : ∀ r i, 0 ≤ a r i)
    (hc : bounded q C a) (b : R → I → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), bounded q C (halves a b t) := by
  classical
  unfold bounded
  rw [Filter.eventually_all]
  intro s
  rcases (average_le hq ha hc (halfChoice s true) (halfChoice s false)).eq_or_lt with he|hl
  · have hh := contact_rows hq ha hc he
    exact Filter.Eventually.of_forall fun t => by rw [halves_same a b s hh t]; exact hc _
  · have hz : expense q (assign (halves a b 0) s) < C := by rw [halves_zero]; exact hl
    exact ((halves_continuous hq a b s).continuousAt.eventually (gt_mem_nhds hz)).mono
      fun _ h => le_of_lt h

end FiniteHeightGrids
