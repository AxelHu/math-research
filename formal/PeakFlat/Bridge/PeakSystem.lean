import PeakFlat.Renewal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Peak propagation for a finite similarity equation.
Only the upper Fourier tail and a single near-extremal value are used. -/

noncomputable section
namespace PeakBridge
open Filter Topology Finset

structure PeakSystem (I V : Type*) [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  F : V → ℂ
  p : I → ℝ
  L : I → V →L[ℝ] V
  c : I → V → ℂ
  r : I → ℝ
  a : ℝ
  β : ℝ
  θ : ℝ
  p_pos : ∀ i, 0 < p i
  mass : ∑ i, p i = 1
  a_pos : 0 < a
  β_lt : β < 1
  lower : ∀ i, a ≤ r i
  upper : ∀ i, r i ≤ β
  ratio : ∀ i x, ‖L i x‖ = r i * ‖x‖
  char_add : ∀ i x y, c i (x+y) = c i x*c i y
  char_unit : ∀ i x, ‖c i x‖ = 1
  bounded : ∀ x, ‖F x‖ ≤ 1
  normalized : F 0 = 1
  regular : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖F x-F y‖ ≤ M*‖x-y‖
  eqn : ∀ x, ∑ i, (p i:ℂ)*(c i x*F (L i x)) = F x
  θ_pos : 0 < θ
  tail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → ‖F x‖ ≤ θ+ε
  gap : ∃ q < 1, ∀ z, 1 ≤ ‖z‖ → ‖F z‖ ≤ q

namespace PeakSystem
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : PeakSystem I V)

include T in
theorem nonempty : Nonempty I := by
  by_contra h
  haveI : IsEmpty I := not_nonempty_iff.mp h
  have hh := T.mass
  simp at hh

theorem β_pos : 0 < T.β := by
  obtain ⟨i⟩ := T.nonempty
  exact T.a_pos.trans_le ((T.lower i).trans (T.upper i))

theorem lower_child (i : I) (x : V) : T.a*‖x‖ ≤ ‖T.L i x‖ := by
  rw [T.ratio]
  exact mul_le_mul_of_nonneg_right (T.lower i) (norm_nonneg _)

theorem upper_child (i : I) (x : V) : ‖T.L i x‖ ≤ T.β*‖x‖ := by
  rw [T.ratio]
  exact mul_le_mul_of_nonneg_right (T.upper i) (norm_nonneg _)

theorem one_child_bound {x : V} {δ : ℝ} (hδ : δ ≤ T.θ)
    (hx : T.θ-δ ≤ ‖T.F x‖) (h : ∀ i, ‖T.F (T.L i x)‖ ≤ T.θ+δ)
    (i : I) :
    T.p i * ‖T.c i x*T.F (T.L i x)-T.F x‖^2 ≤ 4*T.θ*δ := by
  have he := PeakFlat.variance T.p (fun j => T.c j x*T.F (T.L j x)) (T.F x) T.mass (T.eqn x)
  have hsum : (∑ j, T.p j * ‖T.c j x*T.F (T.L j x)‖^2) ≤ (T.θ+δ)^2 := by
    calc
      _ ≤ ∑ j, T.p j * (T.θ+δ)^2 := by
        refine sum_le_sum (fun j _ => ?_)
        rw [norm_mul,T.char_unit,one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h j) _) (T.p_pos j).le
      _ = _ := by rw [← sum_mul,T.mass,one_mul]
  have hl := pow_le_pow_left₀ (sub_nonneg.mpr hδ) hx 2
  have hfirst := single_le_sum
    (f:=fun j => T.p j * ‖T.c j x*T.F (T.L j x)-T.F x‖^2)
    (fun j _ => mul_nonneg (T.p_pos j).le (sq_nonneg _)) (mem_univ i)
  rw [he] at hfirst
  nlinarith only [hl,hfirst,hsum]

/-- Near a peak at high frequency every edge is aligned, uniformly over
the finite alphabet, and the next value is itself close to the peak. -/
theorem edge_control {ε : ℝ} (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ x, R ≤ ‖x‖ → T.θ-δ ≤ ‖T.F x‖ → ∀ i,
      ‖T.c i x*T.F (T.L i x)-T.F x‖ ≤ ε ∧ T.θ-ε ≤ ‖T.F (T.L i x)‖ := by
  classical
  haveI := T.nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ T.p univ_nonempty
  let δ := min (min T.θ (ε/2)) (T.p j*(ε/2)^2/(4*T.θ))
  have hθ := T.θ_pos
  have hp := T.p_pos j
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ T.θ := (min_le_left _ _).trans (min_le_left _ _)
  have hd' : δ ≤ ε/2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨R,hR⟩ := T.tail δ hδ
  refine ⟨R/T.a,δ,hδ,fun x hx hX i => ?_⟩
  have hs (k : I) : ‖T.F (T.L k x)‖ ≤ T.θ+δ :=
    hR _ (le_trans ((div_le_iff₀' T.a_pos).mp hx) (T.lower_child k x))
  have he : 4*T.θ*δ ≤ T.p i*(ε/2)^2 := by
    have hb : δ ≤ T.p j*(ε/2)^2/(4*T.θ) := min_le_right _ _
    exact ((le_div_iff₀' (by positivity)).mp hb).trans
      (mul_le_mul_of_nonneg_right (hj i (mem_univ _)) (sq_nonneg _))
  have hn := le_of_mul_le_mul_left ((T.one_child_bound hd hX hs i).trans he) (T.p_pos i)
  have hh := le_of_sq_le_sq hn (by positivity)
  have hu := norm_sub_norm_le (T.F x) (T.c i x*T.F (T.L i x))
  rw [norm_sub_rev,norm_mul,T.char_unit,one_mul] at hu
  exact ⟨hh.trans (by linarith),by linarith only [hh,hu,hX,hd']⟩

theorem subharmonic (x : V) : ‖T.F x‖ ≤ ∑ i, T.p i*‖T.F (T.L i x)‖ := by
  have h := norm_sum_le univ (fun i => (T.p i:ℂ)*(T.c i x*T.F (T.L i x)))
  rw [T.eqn] at h
  refine h.trans_eq (sum_congr rfl (fun i _ => ?_))
  rw [norm_mul,norm_mul,T.char_unit,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (T.p_pos i)]

end PeakSystem
end PeakBridge
