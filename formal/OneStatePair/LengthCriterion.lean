import OneStatePair.MeanLength
import TernaryProjections.Isolation

/-! The two independent digits u, v act by x ↦ (u + 3v + x)/3.
The lag-one ternary projection gives the exact entropy of the
only positive endpoint row, including its boundary term. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample

open CutOverlaps.Dictionary.MetricCode.Orient (bill)
open CutOverlaps.Dictionary.MetricCode.Orient.Dyadic (Digit coin source)
open CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed

def law : Law Digit where
  μ := Line.independent coin
  erg := (Line.bernoulli coin).ergodic one_ne_zero
  ac := by rw [Line.independent_splice]

def input : SimInput Digit ℝ where
  b a := ((a 0).val + 3 * ((a 1).val : ℝ)) / 3
  U _ := LinearIsometryEquiv.refl ℝ ℝ
  r _ := 1/3
  pos _ := by norm_num
  small _ := by norm_num

abbrev system := input.system
abbrev base := system.bottom law

theorem factor_eq : factor law system = Real.log 2 / Real.log 3 := by
  have h : Trip.chi law system.ρ = Real.log 3 := by
    change (∫ _ : Path Digit, -Real.log (1/3) ∂law.μ) = _
    rw [integral_const,probReal_univ,one_smul,one_div,Real.log_inv,neg_neg]
  change Real.log 2 / Trip.chi law system.ρ = _
  rw [h]

theorem active : ∃ s, s ∈ law.active := by
  obtain ⟨x,hx⟩ := law.active_ae.exists
  exact ⟨law.state x,hx⟩

private theorem one_state {s : ℕ} (hs : s ∈ law.active) :
    ∀ᵐ x ∂law.μ, law.state x = s := by
  have e : joint law.μ 0 = law.μ := Line.independent_splice coin 0
  have h : ∀ᵐ x ∂joint law.μ 0, law.state x = law.right (future x) := e.symm ▸ law.agree
  have pairs : ∀ᵐ x ∂law.μ, ∀ᵐ y ∂law.μ, law.state x = law.right (future y) := by
    apply Measure.ae_ae_of_ae_prod (p := fun z => law.state z.1 = law.right (future z.2))
    filter_upwards [ae_of_ae_map (measurable_splice 0).aemeasurable h] with z hz
    have left : past (splice 0 z) = past z.1 := by
      funext i
      change splice 0 z (-(i:ℤ)-1) = z.1 (-(i:ℤ)-1)
      simp [splice, show -(i:ℤ)-1 < 0 by omega]
    have right : future (splice 0 z) = future z.2 := by
      funext i
      simp [future_at,splice]
    simpa only [Law.state,left,right] using hz
  obtain ⟨x,hx,good⟩ := law.witness hs pairs
  filter_upwards [good,law.agree] with y hy link
  exact link.trans (hy.symm.trans hx)

private theorem full {s : ℕ} (hs : s ∈ law.active) (m : ℕ) :
    edge law s s m =ᵐ[law.μ] (univ : Set (Path Digit)) := by
  filter_upwards [one_state hs,(law.moves m).quasiMeasurePreserving.ae (one_state hs)]
    with x hx hm
  exact propext (iff_true_intro ⟨hx,hm⟩)

theorem mass_eq {s : ℕ} (hs : s ∈ law.active) (m : ℕ) :
    Rows.mass law s s m = 1 := by
  rw [Rows.mass,measureReal_congr (full hs m),probReal_univ]

private theorem scale (m : ℕ) (x : Path Digit) (z : ℝ) :
    (3:ℝ)^m * points system.f (chunk m x) z = (Isolation.raw 1 3 m x : ℝ) + z := by
  induction m generalizing z with
  | zero =>
    simp only [Isolation.raw,encode,Nat.cast_zero,mul_zero,add_zero,
      Int.cast_zero,zero_add,pow_zero,one_mul]
    rfl
  | succ m ih =>
    rw [chunk_add,chunk_one,points,move_append]
    simp only [shift,zero_add]
    change (3:ℝ)^(m+1) * points system.f (chunk m x) (system.f (x m) z) = _
    rw [pow_succ',mul_assoc,ih]
    change 3 * ((Isolation.raw 1 3 m x : ℝ) +
      (((x m 0).val + 3 * ((x m 1).val : ℝ)) / 3 + 1/3 * z)) = _
    simp only [Isolation.raw,encode,col]
    push_cast
    ring

/-- On the full row the canonical word records precisely the integer readout.
For the forward implication, a single point of the terminal room suffices. -/
private theorem representative_iff {s : ℕ} (hs : s ∈ law.active) {m : ℕ} {x y : Path Digit}
    (hx : x ∈ edge law s s m) (hy : y ∈ edge law s s m) :
    (system.scheme base).representative m y = (system.scheme base).representative m x ↔
      Isolation.raw 1 3 m y = Isolation.raw 1 3 m x := by
  have ends : Scheme.ends law m y = Scheme.ends law m x :=
    Prod.ext (hy.1.trans hx.1.symm) (hy.2.trans hx.2.symm)
  rw [(system.scheme base).representative_eq m ends,hy.2,(system.scheme base).same_iff]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (law.room_carries system.measurable s).live hs
    have e : points system.f (chunk m y) z - points system.f (chunk m x) z = 0 := h z hz
    have eq := scale m y z
    rw [sub_eq_zero.mp e,scale] at eq
    exact_mod_cast (add_right_cancel eq).symm
  · intro eq z _
    change points system.f (chunk m y) z - points system.f (chunk m x) z = 0
    apply sub_eq_zero.mpr
    apply mul_left_cancel₀ (by positivity : (3:ℝ)^m ≠ 0)
    rw [scale,scale,eq]

theorem row_eq {s : ℕ} (hs : s ∈ law.active) {m : ℕ} (hm : 0 < m) :
    row (system.scheme base) s s m = (3/2:ℝ)*m + 1/2 := by
  have all := full hs m
  have inside : ∀ᵐ x ∂law.μ, x ∈ edge law s s m := by
    filter_upwards [all] with x hx
    exact (iff_of_eq hx).mpr (mem_univ x)
  rw [row,weighted,measureReal_congr all,probReal_univ,one_mul,ProbabilityTheory.cond,
    measure_congr all,Measure.restrict_congr_set all,Measure.restrict_univ,measure_univ,
    inv_one,one_smul]
  calc
    _ = Isolation.blockCost 1 3 m := by
      rw [← Isolation.exact_cost,bill,entropyOf,Cells.entropy,Measure.restrict_univ,Report.H]
      apply integral_congr_ae
      filter_upwards [inside] with x hx
      rw [Report.info,one_score]
      apply congrArg CutOverlaps.bits
      apply measureReal_congr
      filter_upwards [inside] with y hy
      apply propext
      exact (representative_iff hs hx hy).trans (Isolation.cells_integer 1 3 m x y).symm
    _ = _ := by
      have lag : Isolation.lag 0 1 = 1 := by decide
      simpa only [pow_zero,pow_one,lag,min_eq_right (show 1 ≤ m from hm),Nat.cast_one] using
        Isolation.powers_cost 0 1 m

end CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample
end

/-!
# Sharpness of the mean-length condition

One fixed, one-state system detects every failure of the condition.
The error at a positive length m is exactly half a bit per word before
the choice of rank and the division by letter mass.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

variable {I J : Type*} {l : Filter I} {s : ℕ}

namespace DelayExample
open CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open CutOverlaps.Dictionary.MetricCode.Orient.Dyadic (Digit)

theorem valid (hs : s ∈ law.active) {a : Sample J} (ok : Sample.Positive a) : a.Valid law s s :=
  ⟨ok.1,fun j hj w => ⟨ok.2 j hj w,by simp only [mass_eq hs,zero_lt_one]⟩⟩

theorem entropy (hs : s ∈ law.active) {m : ℕ} (hm : 0 < m) :
    read (system.scheme base) s s m = 3/2 + (1/2:ℝ)/m := by
  rw [Rows.read,row_eq hs hm,mass_eq hs,one_mul,add_div,
    mul_div_cancel_right₀ _ (by positivity : (m:ℝ) ≠ 0)]

theorem exact_rate (hs : s ∈ law.active) : (system.scheme base).rate = 3/2 := by
  haveI := often hs hs
  have small : Tendsto (fun m : ℕ => (1/2:ℝ)/m) (reachable law s s) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (large law s s))
  apply tendsto_nhds_unique (Rows.entropy (system.scheme base) hs hs)
  have lim := small.const_add (3/2:ℝ)
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [(large law s s).eventually (eventually_gt_atTop (0:ℕ))] with m hm
  exact (entropy hs hm).symm

theorem factor_exponent : factor law system = exponent⁻¹ := by
  rw [factor_eq,exponent,inv_div]

theorem unsaturated : (3/2:ℝ) / exponent < 1 := by
  rw [div_lt_iff₀ exponent_pos,one_mul]
  exact strict_bounds.1

theorem true_value (hs : s ∈ law.active) :
    system.relative base = (3/2:ℝ) / exponent := by
  have least : IsLeast (system.scores base s) (system.relative base) :=
    ((input.compatible law).relative base s hs).1
  rw [short_value hs (line_bound base s) least,exact_rate hs,factor_exponent,←div_eq_mul_inv,
    min_eq_right unsaturated.le]

theorem dimension : Ball.Hausdorff (system.measure law) ((3/2:ℝ) / exponent) := by
  obtain ⟨i,hi⟩ := active
  rw [← true_value hi]
  exact (input.compatible law).exact

theorem mixture (hs : s ∈ law.active) {a : Sample J} (ok : Sample.Positive a) :
    a.reading s s (system.scheme base) = 3/2 + a.density/2 := by
  have each (j : J) (hj : j ∈ a.indices) :
      a.weight j * a.size j * read (system.scheme base) s s (a.size j) =
        a.weight j * a.size j * (3/2) + a.weight j * (1/2) := by
    rcases (a.nonneg j hj).eq_or_lt with z|pos
    · simp only [← z,zero_mul,add_zero]
    have m := ok.2 j hj pos
    rw [entropy hs m,mul_add,mul_assoc (a.weight j) (a.size j : ℝ) ((1/2:ℝ)/a.size j),
      mul_div_cancel₀ _ (by positivity : (a.size j:ℝ) ≠ 0)]
  rw [Sample.reading,Sample.blend,Finset.sum_congr rfl each,Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul]
  change (a.total * (3/2) + a.words * (1/2)) / a.total = _
  rw [add_div,mul_div_cancel_left₀ _ ok.1.ne',Sample.density]
  ring

theorem first_exact (hs : s ∈ law.active) {a : Sample J} (ok : Sample.Positive a) :
    a.first s s base = min 1 ((3/2 + a.density/2) / exponent) := by
  rw [a.short hs (valid hs ok) (line_bound base s),mixture hs ok,
    factor_exponent,←div_eq_mul_inv]

theorem sharp (hs : s ∈ law.active) {b : I → Sample J} (ok : ∀ᶠ i in l, Sample.Positive (b i)) :
    Tendsto (fun i => (b i).first s s base) l (𝓝 ((3/2:ℝ)/exponent)) ↔
      Tendsto (fun i => (b i).averageLength) l atTop := by
  have good := ok.mono fun _ hi => valid hs hi
  rw [←long_iff good]
  constructor
  · intro h
    refine ⟨good,?_⟩
    have lim := ((h.mul_const exponent).sub_const (3/2)).const_mul 2
    rw [div_mul_cancel₀ _ exponent_pos.ne',sub_self,mul_zero] at lim
    apply lim.congr'
    filter_upwards [ok,h.eventually_lt_const unsaturated] with i hi lt
    simp only [first_exact hs hi] at lt ⊢
    have small := (min_lt_iff.mp lt).resolve_left (lt_irrefl _)
    rw [min_eq_right small.le,div_mul_cancel₀ _ exponent_pos.ne']
    ring
  intro h
  have least : IsLeast (system.scores base s) ((3/2:ℝ)/exponent) := by
    rw [←true_value hs]
    exact ((input.compatible law).relative base s hs).1
  exact h.minimum hs hs least

end DelayExample

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end

/-!
# A criterion independent of the system

Use the same lengths and weights in the systems being tested. Exclude
zero lengths carrying positive weight and require eventual positive
letter mass. The universal statement is restricted to systems in which
the requested rows can actually be read.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows

variable {I J : Type*} {l : Filter I} {b : I → Sample J}

def Universal (b : I → Sample J) (l : Filter I) : Prop :=
  ∀ {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] (g : SimInput A E) (p : Law A),
    ∀ s ∈ p.active, ∀ t ∈ p.active,
      (∀ᶠ i in l, (b i).Valid p s t) →
      let S := g.system
      let T := S.bottom p
      Ball.Hausdorff (S.measure p) (S.relative T) ∧
      Tendsto (fun i => (b i).first s t T) l (𝓝 (S.relative T))

theorem criterion [l.NeBot] (ok : ∀ᶠ i in l, Sample.Positive (b i)) :
    Universal b l ↔ Tendsto (fun i => (b i).averageLength) l atTop := by
  constructor
  · intro test
    obtain ⟨s,hs⟩ := DelayExample.active
    have h := (test DelayExample.input DelayExample.law s hs s hs
      (ok.mono fun _ pos => DelayExample.valid hs pos)).2
    apply (DelayExample.sharp hs ok).mp
    rw [← DelayExample.true_value hs]
    exact h
  intro grow A _ _ _ _ E _ _ _ _ _ g p s hs t ht valid
  exact dimension g hs ht valid grow

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end
