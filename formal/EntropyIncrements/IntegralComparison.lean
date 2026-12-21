import EntropyIncrements.ScaleTangent
import EntropyIncrements.PeakExit
import EntropyIncrements.Primitive

/-!
# The interval comparison and its strict form

Each side pays the endpoint value of the cost. A strict payment on
one side persists at all later times. The result is the same tangent
inequality as in the superlevel-set calculation.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace IntervalCost

variable {m n h b a : ℝ} {f g : ℝ → ℝ}
variable {P : Parameters h b} {U : Primitive f m} {V : Primitive g n}

theorem endpoint (P : Parameters h b) (U : Primitive f m) (V : Primitive g n) :
    Tendsto (fun t => Side.value P U.F V.F t P.D) atTop
      (𝓝 (n - P.k*m - cost h P.k P.D)) :=
  ((V.finish.comp (tendsto_atTop_add_const_right atTop P.D tendsto_id)).sub
    (U.finish.const_mul P.k)).sub_const _

theorem upper (S : Side P f g U.F V.F) (ha : f a = b) :
    V.F a - P.k*U.F a ≤ n - P.k*m - cost h P.k P.D := by
  apply ge_of_tendsto (endpoint P U V)
  filter_upwards [eventually_ge_atTop a] with t ht
  exact S.from_peak ha ht ⟨P.Dp.le,le_rfl⟩

theorem upper_strict (S : Side P f g U.F V.F) (ha : f a = b)
    (hr : ∀ t, a < t → f t < b) (df : Differentiable ℝ f) :
    V.F a - P.k*U.F a < n - P.k*m - cost h P.k P.D := by
  obtain ⟨t,ht,hf,hs⟩ := peak_exit df (ha.symm ▸ P.bp)
    (ha.symm ▸ P.bl) (fun s => (S.cap s).trans_eq ha.symm)
    (fun s hv => (hr s hv).trans_eq ha.symm)
  rw [ha] at hf
  obtain ⟨z,hz,hm⟩ := S.strict_carry ha ht hf (df t).hasDerivAt hs
  refine hz.trans_le (ge_of_tendsto (endpoint P U V) ?_)
  filter_upwards [eventually_ge_atTop t] with s hx
  exact hm s hx

theorem lower (S : Side P f g U.F V.F) (ha : f a = b) :
    cost h P.k P.D ≤ V.F a - P.k*U.F a := by
  have S' : Side P (fun t => f (-t)) (fun t => g (-t)) U.reflect.F V.reflect.F :=
    ⟨U.reflect.derivative,V.reflect.derivative,fun _ => S.nonneg _,fun _ => S.cap _,
      fun _ => S.unit _,S.covers.reflect⟩
  have hl := upper (U := U.reflect) (V := V.reflect) S' (a := -a) (by simpa only [neg_neg] using ha)
  simp only [Primitive.reflect,neg_neg] at hl
  linarith only [hl]

end IntervalCost

open IntervalCost

namespace Profile

variable {m h n : ℝ} (A : Profile m) {g : ℝ → ℝ}

theorem centered (V : Primitive g n) (hh : 0 < h) (hm : 0 < m)
    (hg : ∀ t, g t < 1) (hc : Covers h A.f g) :
    log (1+exp h*(exp m-1)) ≤ n ∧
      (Differentiable ℝ A.M → log (1+exp h*(exp m-1)) < n) := by
  obtain ⟨a,ha,hb,hr⟩ := A.last_peak hm
  obtain ⟨P⟩ := parameters hh ⟨ha,A.lt_one a⟩
  have S : Side P A.f g A.primitive.F V.F :=
    ⟨A.df,V.derivative,A.nonneg,hb,hg,hc⟩
  have hl := lower (U := A.primitive) (V := V) S (a := a) rfl
  have he := P.tangent hm.le
  constructor
  · have ht := upper (U := A.primitive) (V := V) S (a := a) rfl
    linarith only [ht,he,hl]
  intro hd
  have df : Differentiable ℝ A.f := (differentiable_const _).sub hd
  have ht := upper_strict (U := A.primitive) (V := V) S (a := a) rfl hr df
  linarith only [ht,he,hl]

theorem expanded (E : Envelope h A.f) (V : Primitive E.g n)
    (hh : 0 < h) (hm : 0 < m) :
    log (1+exp h*(exp m-1)) ≤ n ∧
      (Differentiable ℝ A.M → log (1+exp h*(exp m-1)) < n) := by
  have hc := E.center
  simp only [sub_eq_add_neg] at hc
  exact A.centered (V.shift (-(h/2))) hh hm (fun _ => (E.unit _).2) hc

end Profile
end EntropyIncrements
