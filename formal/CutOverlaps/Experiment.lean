import MobiusOverlaps.Window
import MobiusOverlaps.Positivity

/-! Independent past, stationary word and a prescribed future.
The dependence on the future law is explicit on half-path space. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

abbrev Future (A : Type*) := ℕ → A

variable {A : Type*} [MeasurableSpace A]

def future (x : Path A) : Future A := fun i => x i

def attach (b : ℕ) (z : Path A × Future A) : Path A :=
  fun i => if i < (b : ℤ) then z.1 i else z.2 (i-b).toNat

theorem measurable_future : Measurable (future (A := A)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem measurable_attach (b : ℕ) : Measurable (attach (A := A) b) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i < (b : ℤ)
  · simp only [attach,hi,if_true]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [attach,hi,if_false]
    exact (measurable_pi_apply _).comp measurable_snd

omit [MeasurableSpace A] in
theorem before_attach (b : ℕ) (x : Path A) (y : Future A) :
    block 0 b (attach b (x,y)) = block 0 b x := by
  funext i
  have h : (0:ℤ) + i.val < b := by omega
  simp only [block,attach,Nat.cast_zero,h,if_true]

variable (p : Process A) (b : ℕ) (ν : Measure (Future A))

def base := p.law.map future

def right := (p.law.prod ν).map (attach b)

def experiment := (p.law.prod (right p b ν)).map (splice 0)

instance base_prob : IsProbabilityMeasure (base p) :=
  Measure.isProbabilityMeasure_map measurable_future.aemeasurable

instance right_prob [IsProbabilityMeasure ν] : IsProbabilityMeasure (right p b ν) :=
  Measure.isProbabilityMeasure_map (measurable_attach _).aemeasurable

instance experiment_prob [IsProbabilityMeasure ν] : IsProbabilityMeasure (experiment p b ν) :=
  Measure.isProbabilityMeasure_map (measurable_splice _).aemeasurable

theorem right_base : right p b (base p) = joint p.law b := by
  let g := future ∘ shift (A := A) b
  have mg : Measurable g := measurable_future.comp (measurable_shift _)
  have e : (p.law.prod p.law).map (Prod.map id g) = p.law.prod (base p) := by
    rw [←Measure.map_prod_map p.law p.law measurable_id mg,Measure.map_id]
    unfold g
    rw [←Measure.map_map measurable_future (measurable_shift _),p.stationary,base]
  have eq : attach b ∘ Prod.map id g = splice (A := A) b := by
    funext z i
    by_cases hi : i < (b : ℤ)
    · simp [attach,splice,hi]
    · simp only [Function.comp_apply,attach,splice,hi,if_false,Prod.map_snd,g,future,shift]
      rw [show ((i-b).toNat : ℤ) + b = i by omega]
  rw [right,←e,Measure.map_map (measurable_attach _) (measurable_id.prodMap mg),eq,joint]

theorem right_ac (ac : ν ≪ base p) : right p b ν ≪ p.law := by
  have refl : p.law ≪ p.law := Measure.AbsolutelyContinuous.rfl
  have h : right p b ν ≪ right p b (base p) :=
    (refl.prod ac).map (measurable_attach _)
  rw [right_base] at h
  exact h.trans (p.cut_ac _)

theorem experiment_ac (ac : ν ≪ base p) : experiment p b ν ≪ p.law := by
  have refl : p.law ≪ p.law := Measure.AbsolutelyContinuous.rfl
  exact ((refl.prod (right_ac p b ν ac)).map (measurable_splice 0)).trans p.cut

def wordEvent {b : ℕ} (w : Word A b) : Set (Path A) := {x | block 0 b x = w}

variable [MeasurableSingletonClass A]

theorem word_measurable {b : ℕ} (w : Word A b) : MeasurableSet (wordEvent w) :=
  cylinder_measurable 0 w

theorem experiment_mass [IsProbabilityMeasure ν] (w : Word A b) :
    (experiment p b ν).real (wordEvent w) = p.law.real (wordEvent w) := by
  have W := word_measurable w
  have a : splice (A := A) 0 ⁻¹' wordEvent w = univ ×ˢ wordEvent w := by
    ext ⟨x,y⟩
    change block 0 b (splice 0 (x,y)) = w ↔ x ∈ univ ∧ block 0 b y = w
    simp only [mem_univ,true_and]
    rw [show block 0 b (splice 0 (x,y)) = block 0 b y by
      simpa only [Nat.cast_zero] using after_splice 0 b x y]
  have c : attach b ⁻¹' wordEvent w = wordEvent w ×ˢ univ := by
    ext ⟨x,y⟩
    change block 0 b (attach b (x,y)) = w ↔ block 0 b x = w ∧ y ∈ univ
    rw [before_attach]
    simp
  rw [experiment,measureReal_def,Measure.map_apply (measurable_splice _) W,a,
    Measure.prod_prod,measure_univ,one_mul,right,Measure.map_apply (measurable_attach _) W,c,
    Measure.prod_prod,measure_univ,mul_one,measureReal_def]

end CutOverlaps
