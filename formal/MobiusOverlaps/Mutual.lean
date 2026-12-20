import MobiusOverlaps.Adjacent
import MobiusOverlaps.TotalErgodicity
import MobiusOverlaps.ManyCuts

/-! The direction of absolute continuity in the cut assumption
self-improves. Saturate a null event by its integer translates,
then apply ergodicity. The same conclusion holds for any fixed
finite number of independent cuts. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] [Countable A] (p : Process A)

theorem joint_dom (b : ℤ) : joint p.law b ≪ joint p.law 0 := by
  have pair (k : ℕ) : joint p.law k ≪ joint p.law 0 ∧ joint p.law (-(k:ℤ)) ≪ joint p.law 0 := by
    induction k with
    | zero => simp only [Nat.cast_zero,neg_zero]; exact ⟨.rfl,.rfl⟩
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ⟨(p.adjacent_forward _).trans ih.1,?_⟩
      have h := p.adjacent_backward (-((k:ℤ)+1))
      rw [show -((k:ℤ)+1)+1 = -k by omega] at h
      exact h.trans ih.2
  rcases le_total 0 b with h|h
  · simpa only [Int.toNat_of_nonneg h] using (pair b.toNat).1
  · have e : -(((-b).toNat):ℤ) = b := by omega
    simpa only [e] using (pair (-b).toNat).2

theorem reverse_cut : p.law ≪ joint p.law 0 := by
  refine Measure.AbsolutelyContinuous.mk fun S hs h => ?_
  let T := ⋃ j : ℤ, shift j ⁻¹' S
  have meas : MeasurableSet T := MeasurableSet.iUnion fun j => hs.preimage (measurable_shift j)
  have null : joint p.law 0 T = 0 := by
    refine measure_iUnion_null fun j => ?_
    have e := p.joint_dom (-j) h
    rwa [←p.shift_joint,neg_neg,Measure.map_apply (measurable_shift _) hs] at e
  have inv : shift 1 ⁻¹' T = T := by
    ext x
    simp only [T,mem_preimage,mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨1+j,by rw [shift_add]; exact hj⟩
    · rintro ⟨j,hj⟩
      refine ⟨j-1,?_⟩
      change (shift (j-1) ∘ shift 1) x ∈ S
      rwa [←shift_add,show 1+(j-1)=j by omega]
  rcases p.invariant_trivial (by decide : (0:ℤ) < 1) meas inv with a|a
  · exact measure_mono_null (fun x hx => mem_iUnion.mpr ⟨0,by simpa using hx⟩) a
  · have b := p.cut a
    have z := measure_union_null null b
    rw [union_compl_self,measure_univ] at z
    exact False.elim (one_ne_zero z)

theorem mutual_cut (b : ℤ) : joint p.law b ≪ p.law ∧ p.law ≪ joint p.law b := by
  have h := p.reverse_cut.map (measurable_shift (-b))
  rw [p.stationary,p.shift_joint] at h
  exact ⟨p.cut_ac b,h⟩

theorem reference_mutual (b : ℕ → ℤ) (n : ℕ) :
    p.reference b n ≪ p.law ∧ p.law ≪ p.reference b n := by
  induction n with
  | zero => exact ⟨.rfl,.rfl⟩
  | succ n ih =>
    rw [reference]
    have refl := Measure.AbsolutelyContinuous.refl p.law
    exact ⟨((ih.1.prod refl).map (measurable_splice _)).trans (p.mutual_cut (b n)).1,
      (p.mutual_cut (b n)).2.trans ((ih.2.prod refl).map (measurable_splice _))⟩

end MobiusOverlaps.Cuts.Process
