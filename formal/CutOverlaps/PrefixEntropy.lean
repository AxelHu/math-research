import CutOverlaps.PrefixSamples

noncomputable section

/-! The bill for the finite tuple is exactly the
block entropy at the original source. -/

open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary
open Cells

variable {A E X : Type*} [MeasurableSpace A] {p : Process A}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    {P : Measure X} [IsProbabilityMeasure P] {r : Path A → X}

theorem price_read (mp : MeasurePreserving r p.law P) (f : X → E)
    (Z : Cells (Path A)) (same : ∀ x y, f (r y) = f (r x) ↔ y ∈ Z.atPoint x) :
    price P f = entropyOf p Z := by
  rw [price,entropyOf,entropy,entropy,setIntegral_univ,setIntegral_univ,
    ←Kernel.transfer mp (score P univ (label f) (blank X))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : P.real ((label f).atPoint (r x)) = p.law.real (Z.atPoint x) := by
    have eq : r ⁻¹' (label f).atPoint (r x) = Z.atPoint x := Set.ext fun y => same x y
    rw [measureReal_def,measureReal_def,←mp.map_eq,
      Measure.map_apply mp.measurable ((label f).meas _),eq]
  rw [one_score]
  simp only [score,pointCost,pair_unit,blank_at,univ_inter,h,probReal_univ,
    show bits 1 = 0 by simp [bits],sub_zero]

variable [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (hp : p.Positive)
    {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S)

theorem Spell.price (d : ℕ) :
    Dictionary.price (Spell.law hp d).mass id = entropyOf p (words A d) := by
  have mp : MeasurePreserving (Spell.index 0 d) p.law (Spell.law hp d).mass :=
    ⟨Spell.measurable _ _,rfl⟩
  exact price_read (X := Fin (Spell.law hp d).size) mp id _ fun x y =>
    (Spell.names A d).injective.eq_iff

theorem Layout.separate :
    Frames.separate (a.laws hp) = ∑ j, entropyOf p (words A (a.len j)) :=
  Finset.sum_congr rfl fun j _ => Spell.price hp (a.len j)

theorem Layout.cost :
    price (a.joint hp) id = entropyOf p (words A N) :=
  price_read (a.source hp) id _ fun x y => a.exactRead hp y x

end CutOverlaps.Dictionary

/-! Normalized total dependence vanishes uniformly over
all such layouts. The proof uses only the ordinary
stationary entropy rate. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Information

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A} (hp : p.Positive) {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S)

theorem price_sum (u : ℝ) (budget : ∀ i ≥ n, entropyOf p (words A i) ≤ u*i) :
    Frames.separate (a.laws hp) ≤ u*N := by
  rw [a.separate]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => budget (a.len j) (a.short j))).trans ?_
  rw [←Finset.mul_sum,←Nat.cast_sum,a.total]

omit [Nonempty A] in
theorem rate (p : Process A) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≥ n,
      (sourceRate p - ε)*i ≤ entropyOf p (words A i) ∧
      entropyOf p (words A i) ≤ (sourceRate p + ε)*i := by
  have lo := (ordinary_rate p).eventually_const_lt (sub_lt_self (sourceRate p) pos)
  have hi := (ordinary_rate p).eventually_lt_const (lt_add_of_pos_right (sourceRate p) pos)
  obtain ⟨n,ok⟩ := eventually_atTop.1 ((lo.and hi).and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop n] with j hj i hi
  obtain ⟨⟨l,r⟩,g⟩ := ok i (hj.trans hi)
  have pi : 0 < (i:ℝ) := by exact_mod_cast g
  exact ⟨(lt_div_iff₀ pi).mp l |>.le,(div_lt_iff₀ pi).mp r |>.le⟩

theorem uniform (hp : p.Positive) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {N m : ℕ} {S : Finset ℕ} (a : Layout N n m S),
      n ≤ N → Frames.separate (a.laws hp) ≤ (sourceRate p+1)*N ∧
        Frames.separate (a.laws hp) - price (a.joint hp) id ≤ ε*N := by
  filter_upwards [rate p zero_lt_one, rate p (half_pos pos)] with n big near N m S a high
  refine ⟨a.price_sum hp _ fun i h => (big i h).2,?_⟩
  rw [a.cost]
  have hi := a.price_sum hp (sourceRate p+ε/2) fun i h => (near i h).2
  linarith only [hi,(near N high).1]

end CutOverlaps.Dictionary.Layout
