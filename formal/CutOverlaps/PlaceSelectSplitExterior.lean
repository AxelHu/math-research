import CutOverlaps.PlaceSelectSplitWide

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (P : Y → List A)
    (μ : Measure K) [IsProbabilityMeasure μ]

theorem exterior_count (short : ∀ i, (P i).length ≤ m) :
    (Dictionary.label P).parts.card ≤ 2^((Fintype.card A+1)*m) := by
  let code := fun y : Y => fun j : Fin m => (P y)[j.val]?
  have read (x y : Y) : code x = code y ↔ P x = P y := by
    refine ⟨fun h => List.ext_getElem? ?_,fun h => ?_⟩
    · intro j
      by_cases hj : j < m
      · exact congrFun h ⟨j,hj⟩
      rw [List.getElem?_eq_none ((short x).trans (not_lt.mp hj)),
        List.getElem?_eq_none ((short y).trans (not_lt.mp hj))]
    · unfold code
      rw [h]
  let fibre := fun z => {i | code i = z}
  have le : (Dictionary.label P).parts ⊆ Finset.univ.image fibre := by
    intro U hU
    obtain ⟨i,rfl⟩ := (Dictionary.label P).represented hU
    exact Finset.mem_image.mpr ⟨code i,Finset.mem_univ _,Set.ext fun z => read z i⟩
  refine ((Finset.card_le_card le).trans Finset.card_image_le).trans ?_
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _

theorem exterior_price (short : ∀ i, (P i).length ≤ m) :
    Dictionary.price ν P ≤ ((Fintype.card A+1)*m:ℕ) := by
  let j := (Fintype.card A+1)*m
  have size : ((Dictionary.label P).parts.card:ℝ) ≤ 2^j := by
    exact_mod_cast exterior_count P short
  have pay : ((Dictionary.label P).parts.card:ℝ) * tolerance j ≤ 1 := by
    rw [tolerance_nat,div_pow,one_pow,← div_eq_mul_one_div,div_le_one (by positivity)]
    exact size
  simpa only [probReal_univ,one_mul] using
    Angles.cell_ceiling ν MeasurableSet.univ (Dictionary.label P) (blank _) pay

omit [Fintype A] in
theorem chosen_price :
    Tail.H (ν.prod μ) ((Dictionary.label P).read measurable_fst) = Dictionary.price ν P :=
  Tail.pull (show MeasurePreserving Prod.fst (ν.prod μ) ν from
    ⟨measurable_fst,Measure.fst_prod⟩) _

variable (d₀ : Disks.Ground F K D I V i r)

set_option maxHeartbeats 600000 in
theorem image_upper (u : ℕ) :
    level (image d₀.base.core ν P μ) u ≤ Dictionary.price ν P + level μ u + price d₀ := by
  have mp : MeasurePreserving Prod.snd (ν.prod μ) μ := ⟨measurable_snd,Measure.snd_prod⟩
  unfold level
  rw [←Tail.pull mp,←chosen_price ν P μ]
  refine le_trans ?_ (add_le_add (Tail.H_pair _ _) le_rfl)
  refine wide_charge d₀ (eval_map d₀.base.core ν P μ) ?_
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have same : P j = P i := h.1
  change dist (run (P i) x) (run (P j) y) ≤ _
  rw [same]
  exact forward d₀ _ (interior_subset (d₀.base.sub x.property))
    (interior_subset (d₀.base.sub y.property))
      (show ((0:ℕ):ℝ) ≤ loss φ I (P i) by rw [Nat.cast_zero]; exact loss_nn d₀ _)
      (bin_dist d₀.base.core.compact (x := x) (y := y) (n := u) h.2)

theorem image_lower (short : ∀ i, fee d₀ (P i) ≤ m) (u : ℕ) :
    level μ (u-m) ≤ Dictionary.price ν P + level (image d₀.base.core ν P μ) u + price d₀ := by
  have mp : MeasurePreserving Prod.snd (ν.prod μ) μ := ⟨measurable_snd,Measure.snd_prod⟩
  unfold level
  rw [←Tail.pull (eval_map d₀.base.core ν P μ),←chosen_price ν P μ]
  refine le_trans ?_ (add_le_add (Tail.H_pair _ _) le_rfl)
  refine wide_charge d₀ mp ?_
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have same : P j = P i := h.1
  have close : dist (run (P i) x) (run (P j) y) ≤ 2*period u :=
    bin_dist d₀.base.core.compact (x := act d₀.base.core (P i) x)
      (y := act d₀.base.core (P j) y) h.2
  rw [same] at close
  change dist (x:ℂ) y ≤ band d₀*period (u-m)
  by_cases enough : m ≤ u
  · apply le_of_mul_le_mul_left _ (period_pos m)
    rw [mul_left_comm,←Probe.period_sum,Nat.add_sub_of_le enough]
    have le := (expand d₀ (P i) (interior_subset (d₀.base.sub x.property))
      (interior_subset (d₀.base.sub y.property))).trans close
    refine (mul_le_mul_of_nonneg_right (tolerance_anti (short i)) dist_nonneg).trans
      (le.trans (mul_le_mul_of_nonneg_right ?_ (period_pos _).le))
    exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) d₀.one).trans (wide d₀).2
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge enough),period,tolerance_nat,pow_zero,mul_one]
  rw [dist_eq_norm]
  refine (norm_sub_le _ _).trans (le_trans ?_ (wide d₀).2)
  rw [two_mul]
  exact add_le_add (d₀.bound _ (d₀.base.core.sub x.property))
    (d₀.bound _ (d₀.base.core.sub y.property))

end Split

end CutOverlaps.History.Sets
