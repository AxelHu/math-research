import CutOverlaps.GroupGainSpelling

/-! An injectively spelt finite experiment whose atom weights are
all multiplied by the same constant is exactly the conditioned
experiment on the image of the spelling. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped ENNReal
namespace CutOverlaps.GroupGain

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Finite X] [Finite Y]

theorem condition_range (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y)
    (g : X → Y) (one : Function.Injective g) {a : ℝ≥0∞} (pa : 0 < a) (fa : a ≠ ∞)
    (factor : ∀ x, Q {g x} = a * P {x}) :
    Q (range g) = a ∧ MeasurePreserving g P (ProbabilityTheory.cond Q (range g)) := by
  have mg := measurable_of_countable g
  have r : Q.restrict (range g) = a • P.map g := by
    apply Measure.ext_of_singleton
    intro y
    rw [Measure.restrict_apply (measurableSet_singleton _),Measure.smul_apply,smul_eq_mul,
      Measure.map_apply mg (measurableSet_singleton _)]
    by_cases hy : y ∈ range g
    · obtain ⟨x,rfl⟩ := hy
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr (mem_range_self x))]
      have e : g ⁻¹' {g x} = {x} := by ext z; exact one.eq_iff
      rw [e,factor]
    · have e : g ⁻¹' {y} = ∅ := by ext x; simp [show g x ≠ y from fun h => hy ⟨x,h⟩]
      have d : {y} ∩ range g = ∅ := by
        ext z
        simp
        rintro rfl x e
        exact hy ⟨x,e⟩
      rw [e,d,measure_empty,measure_empty,mul_zero]
  have mass : Q (range g) = a := by
    have q := congrArg (fun m : Measure Y => m univ) r
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.smul_apply,
      smul_eq_mul,Measure.map_apply mg MeasurableSet.univ,preimage_univ,measure_univ,mul_one]
      using q
  refine ⟨mass,mg,?_⟩
  rw [ProbabilityTheory.cond,mass,r,smul_smul,ENNReal.inv_mul_cancel pa.ne' fa,one_smul]

variable {U : Type*} {a b l n : ℕ}

theorem append_inj {u u' : Word U a} {v v' : Word U b}
    (e : Fin.append u v = Fin.append u' v') : u = u' ∧ v = v' := by
  constructor
  · funext i
    simpa only [Fin.append_left] using congrFun e (Fin.castAdd b i)
  · funext i
    simpa only [Fin.append_right] using congrFun e (Fin.natAdd a i)

theorem single_inj {W : Bool → Word U l} (ne : W false ≠ W true)
    {s s' : Mark U b} {x x' : Word U b} (h : single W s x = single W s' x') :
    s = s' ∧ x = x' := by
  have hi : Function.Injective W := by
    rintro (_|_) (_|_) e <;> first | rfl | contradiction | exact (ne e.symm).elim
  obtain ⟨a,z⟩ := append_inj h
  obtain ⟨i,z⟩ := append_inj z
  obtain ⟨b,r⟩ := append_inj z
  exact ⟨Prod.ext (Prod.ext a r) (hi i), b⟩

theorem spell_injective {W : Bool → Word U l} (ne : W false ≠ W true) :
    Function.Injective (spell (b := b) W n) := by
  induction n with
  | zero =>
    intro u v _
    exact Subsingleton.elim u v
  | succ n ih =>
    intro u v h
    rw [spell_succ,spell_succ] at h
    obtain ⟨s,t⟩ := append_inj h
    obtain ⟨a,r⟩ := single_inj ne s
    have e := ih t
    apply Prod.ext
    · funext i
      exact Fin.cases a (fun j => congrFun (congrArg Prod.fst e) j) i
    · funext i
      exact Fin.cases r (fun j => congrFun (congrArg Prod.snd e) j) i

end CutOverlaps.GroupGain
