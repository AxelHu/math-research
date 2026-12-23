import CutOverlaps.HistoryTailUpper
import CutOverlaps.PacketGainStageCount

/-! An exterior record may have arbitrarily many duplicate spellings.
Charge only the actual original piece (with its length). -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (P : A → Piece G)
    (μ : Measure unitInterval) [IsProbabilityMeasure μ]

theorem exterior_count (short : ∀ i, (P i).length ≤ m) :
    (Dictionary.label P).parts.card ≤ 2^((1+G.family.system.letters.card)*m) := by
  let E := PacketGain.Stage.VariableWords G m
  let decode := fun z : E => Piece.mk z.1.val z.2
  let fibre := fun z : E => {i | P i = decode z}
  have le : (Dictionary.label P).parts ⊆ Finset.univ.image fibre := by
    intro U hU
    obtain ⟨i,rfl⟩ := (Dictionary.label P).represented hU
    let z : E := ⟨⟨(P i).length,Nat.lt_succ_of_le (short i)⟩,(P i).value⟩
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  refine ((Finset.card_le_card le).trans Finset.card_image_le).trans ?_
  rw [Finset.card_univ]
  refine (PacketGain.Stage.variable_size G m).trans ?_
  rw [Nat.add_mul,Nat.one_mul,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)

theorem exterior_price (short : ∀ i, (P i).length ≤ m) :
    Dictionary.price ν P ≤ ((1+G.family.system.letters.card)*m:ℕ) := by
  let j := (1+G.family.system.letters.card)*m
  have size : ((Dictionary.label P).parts.card:ℝ) ≤ 2^j := by
    exact_mod_cast exterior_count P short
  have pay : ((Dictionary.label P).parts.card:ℝ) * tolerance j ≤ 1 := by
    rw [tolerance_nat,div_pow,one_pow,← div_eq_mul_one_div,div_le_one (by positivity)]
    exact size
  simpa only [probReal_univ,one_mul] using
    Angles.cell_ceiling ν MeasurableSet.univ (Dictionary.label P) (blank _) pay

theorem chosen_price :
    H (ν.prod μ) ((Dictionary.label P).read measurable_fst) = Dictionary.price ν P :=
  pull (show MeasurePreserving Prod.fst (ν.prod μ) ν from
    ⟨measurable_fst,Measure.fst_prod⟩) _

theorem image_upper (u : ℕ) :
    level (image ν P μ) u ≤ Dictionary.price ν P + level μ u + three := by
  have mp : MeasurePreserving Prod.snd (ν.prod μ) μ := ⟨measurable_snd,Measure.snd_prod⟩
  unfold level
  rw [←pull mp,←chosen_price ν P μ]
  refine le_trans ?_ (add_le_add (H_pair _ _) le_rfl)
  refine charge_level (eval_map ν P μ) ?_
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have same : P j = P i := h.1
  change dist ((P i).act x) ((P j).act y) ≤ _
  rw [same]
  have le : tolerance (P i).cost ≤ 1 :=
    (tolerance_anti (cost_nn _)).trans_eq (by simp [tolerance])
  exact (forward _ _ _).trans ((mul_le_of_le_one_left dist_nonneg le).trans (bin_dist h.2))

theorem image_lower (D : Distortion.Data G.map Line.segment)
    (short : ∀ i, charge D (P i) ≤ m) (u : ℕ) :
    level μ (u-m) ≤ Dictionary.price ν P + level (image ν P μ) u + three := by
  have mp : MeasurePreserving Prod.snd (ν.prod μ) μ := ⟨measurable_snd,Measure.snd_prod⟩
  unfold level
  rw [←pull (eval_map ν P μ),←chosen_price ν P μ]
  refine le_trans ?_ (add_le_add (H_pair _ _) le_rfl)
  refine charge_level mp ?_
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have same : P j = P i := h.1
  have close : dist ((P i).act x) ((P j).act y) ≤ period u := bin_dist h.2
  rw [same] at close
  change dist x y ≤ period (u-m)
  by_cases enough : m ≤ u
  · apply le_of_mul_le_mul_left _ (period_pos m)
    have e := Angles.period_add m (u-m)
    rw [Nat.add_sub_of_le enough] at e
    rw [←e]
    exact (mul_le_mul_of_nonneg_right (tolerance_anti (short i)) dist_nonneg).trans
      ((inverse D _ _ _).trans close)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge enough),period,tolerance_nat,pow_zero]
  rw [Subtype.dist_eq,Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ y.property.1).trans x.property.2,
    (sub_le_self _ x.property.1).trans y.property.2⟩

end CutOverlaps.History.Tail
