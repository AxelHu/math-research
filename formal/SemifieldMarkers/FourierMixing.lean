import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Real.Sqrt

namespace SemifieldMarkers.FourierMixing

open Finset
open scoped BigOperators ComplexConjugate
open scoped Classical

variable {X : Type*} [AddCommGroup X] [Fintype X]

noncomputable def rawCoeff (f : X → ℂ) (χ : AddChar X ℂ) : ℂ :=
  ∑ x, χ (-x) * f x

theorem raw_inversion (f : X → ℂ) (x : X) :
    (∑ χ : AddChar X ℂ, rawCoeff f χ * χ x) = (Fintype.card X : ℂ) * f x := by
  classical
  calc
    _ = ∑ y, f y * ∑ χ : AddChar X ℂ, χ (x-y) := by
      simp only [rawCoeff,Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro χ _
      rw [sub_eq_add_neg,χ.map_add_eq_mul]
      ring
    _ = _ := by
      simp only [AddChar.sum_apply_eq_ite,sub_eq_zero,mul_ite,mul_zero]
      rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ x),mul_comm]

theorem raw_conj (f : X → ℂ) (χ : AddChar X ℂ) :
    conj (rawCoeff f χ) = ∑ x, χ x * conj (f x) := by
  simp only [rawCoeff,map_sum,map_mul,χ.map_neg_eq_inv,AddChar.inv_apply_eq_conj,starRingEnd_self_apply]

theorem raw_parseval_complex (f : X → ℂ) :
    (∑ χ : AddChar X ℂ, rawCoeff f χ * conj (rawCoeff f χ)) =
      (Fintype.card X : ℂ) * ∑ x, f x * conj (f x) := by
  simp_rw [raw_conj,Finset.mul_sum]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,raw_inversion]

theorem raw_parseval (f : X → ℂ) :
    (∑ χ : AddChar X ℂ, ‖rawCoeff f χ‖^2) =
      (Fintype.card X : ℝ) * ∑ x, ‖f x‖^2 := by
  have h := raw_parseval_complex f
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,
    ← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_inj] at h
  exact h

noncomputable def indicator (S : Set X) (x : X) : ℂ :=
  if x ∈ S then 1 else 0

noncomputable def Rindicator (S : Set X) (x : X) : ℝ :=
  if x ∈ S then 1 else 0

omit [AddCommGroup X] [Fintype X] in
theorem indicator_norm (S : Set X) (x : X) : ‖indicator S x‖ = Rindicator S x := by
  classical
  by_cases h : x ∈ S <;> simp [indicator,Rindicator,h]

omit [AddCommGroup X] [Fintype X] in
theorem indicator_sq (S : Set X) (x : X) : (Rindicator S x)^2 = Rindicator S x := by
  classical
  by_cases h : x ∈ S <;> simp [Rindicator,h]

theorem indicator_parseval (S : Set X) :
    (∑ χ : AddChar X ℂ, ‖rawCoeff (indicator S) χ‖^2) =
      (Fintype.card X : ℝ) * ∑ x, Rindicator S x := by
  rw [raw_parseval]
  simp only [indicator_norm,indicator_sq]

theorem raw_zero (S : Set X) :
    rawCoeff (indicator S) 0 = ((∑ x, Rindicator S x : ℝ) : ℂ) := by
  classical
  rw [Complex.ofReal_sum,rawCoeff]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [indicator,Rindicator,hx]

theorem indicator_l1 (S : Set X) :
    (∑ χ : AddChar X ℂ, ‖rawCoeff (indicator S) χ‖) ≤
      (Fintype.card X : ℝ) * Real.sqrt (∑ x, Rindicator S x) := by
  let N : ℝ := Fintype.card X
  let B := ∑ x, Rindicator S x
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro x _
    by_cases hx : x ∈ S <;> simp [Rindicator,hx]
  have hSq := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (AddChar X ℂ)) (fun _ => (1:ℝ))
    (fun χ => ‖rawCoeff (indicator S) χ‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    AddChar.card_eq,indicator_parseval] at hSq
  change (∑ χ, ‖rawCoeff (indicator S) χ‖)^2 ≤ N*(N*B) at hSq
  have hr : (N*Real.sqrt B)^2 = N*(N*B) := by
    rw [mul_pow,Real.sq_sqrt hB]
    ring
  exact (sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hN (Real.sqrt_nonneg _))).mp
    (hSq.trans_eq hr.symm)


variable {Y H : Type*} [Fintype Y] [Fintype H]

noncomputable def sumInd {A : Type*} [Fintype A] (S : Set A) : ℝ :=
  ∑ i, Rindicator S i

theorem sumInd_nonneg {A : Type*} [Fintype A] (S : Set A) : 0 ≤ sumInd S :=
  Finset.sum_nonneg fun y _ => by by_cases h : y ∈ S <;> simp [Rindicator,h]

noncomputable def phaseSum (T : Y → H → X) (χ : AddChar X ℂ) (y : Y) : ℂ :=
  ∑ h, χ (T y h)

noncomputable def mixedPhase (A : Set Y) (T : Y → H → X) (χ : AddChar X ℂ) : ℂ :=
  ∑ y, indicator A y * phaseSum T χ y

noncomputable def mixedCount (A : Set Y) (I : Set X) (T : Y → H → X) : ℂ :=
  ∑ y, ∑ h, indicator A y * indicator I (T y h)

omit [Fintype X] in
theorem mixedPhase_zero (A : Set Y) (T : Y → H → X) :
    mixedPhase A T 0 = (Fintype.card H : ℂ) * (sumInd A : ℂ) := by
  rw [sumInd,Complex.ofReal_sum,mixedPhase,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : y ∈ A <;> simp [phaseSum,indicator,Rindicator,h]

theorem mixed_inversion (A : Set Y) (I : Set X) (T : Y → H → X) :
    (∑ χ : AddChar X ℂ, rawCoeff (indicator I) χ * mixedPhase A T χ) =
      (Fintype.card X : ℂ) * mixedCount A I T := by
  simp only [mixedPhase,phaseSum,mixedCount,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  calc
    _ = indicator A y * ∑ χ : AddChar X ℂ, rawCoeff (indicator I) χ * χ (T y h) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro χ _
      ring
    _ = _ := by rw [raw_inversion]; ring

omit [Fintype X] in
theorem phase_cs (A : Set Y) (T : Y → H → X) (χ : AddChar X ℂ) :
    ‖mixedPhase A T χ‖ ≤ Real.sqrt (sumInd A * ∑ y, ‖phaseSum T χ y‖^2) := by
  have h1 : ‖mixedPhase A T χ‖ ≤ ∑ y, Rindicator A y * ‖phaseSum T χ y‖ := by
    simpa only [mixedPhase,norm_mul,indicator_norm] using
      norm_sum_le (Finset.univ : Finset Y) (fun y => indicator A y * phaseSum T χ y)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
    (fun y => Rindicator A y) (fun y => ‖phaseSum T χ y‖)
  simp only [indicator_sq] at h2
  change _ ≤ sumInd A * _ at h2
  exact h1.trans (Real.le_sqrt_of_sq_le h2)

theorem raw_mixing_bound (A : Set Y) (I : Set X) (T : Y → H → X) (M : ℝ)
    (hphase : ∀ χ : AddChar X ℂ, χ ≠ 0 → (∑ y, ‖phaseSum T χ y‖^2) ≤ M) :
    ‖(Fintype.card X : ℂ) * mixedCount A I T -
      (Fintype.card H : ℂ) * (sumInd A : ℂ) * (sumInd I : ℂ)‖ ≤
      (Fintype.card X : ℝ) * Real.sqrt (sumInd I) * Real.sqrt (sumInd A * M) := by
  classical
  let c (χ : AddChar X ℂ) := rawCoeff (indicator I) χ * mixedPhase A T χ
  let S : Finset (AddChar X ℂ) := Finset.univ.erase 0
  have hsplit : (∑ χ ∈ S, c χ) =
      (Fintype.card X : ℂ) * mixedCount A I T -
        (Fintype.card H : ℂ) * (sumInd A : ℂ) * (sumInd I : ℂ) := by
    have he : (∑ χ ∈ S, c χ) + c 0 = (Fintype.card X : ℂ) * mixedCount A I T := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar X ℂ))]
      exact mixed_inversion A I T
    rw [show c 0 = (Fintype.card H : ℂ) * (sumInd A : ℂ) * (sumInd I : ℂ) by
      dsimp only [c]
      rw [raw_zero,mixedPhase_zero]
      change (sumInd I : ℂ) * _ = _
      ring] at he
    exact eq_sub_of_add_eq he
  let R := Real.sqrt (sumInd A * M)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  rw [← hsplit]
  calc
    _ ≤ ∑ χ ∈ S, ‖c χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ S, ‖rawCoeff (indicator I) χ‖ * R := by
      apply sum_le_sum
      intro χ hχ
      dsimp only [c]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((phase_cs A T χ).trans ?_) (norm_nonneg _)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (hphase χ (Finset.ne_of_mem_erase hχ)) (sumInd_nonneg A))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun i _ _ => norm_nonneg _)).trans (indicator_l1 I)) hR


omit [AddCommGroup X] [Fintype X] in
noncomputable def mixedCountR (A : Set Y) (I : Set X) (T : Y → H → X) : ℝ :=
  ∑ y, ∑ h, Rindicator A y * Rindicator I (T y h)

omit [AddCommGroup X] [Fintype X] in
theorem indicator_cast (S : Set X) (x : X) :
    indicator S x = (Rindicator S x : ℂ) := by
  by_cases h : x ∈ S <;> simp [indicator,Rindicator,h]

omit [AddCommGroup X] [Fintype X] in
theorem mixed_cast (A : Set Y) (I : Set X) (T : Y → H → X) :
    mixedCount A I T = (mixedCountR A I T : ℂ) := by
  simp only [mixedCount,mixedCountR,indicator_cast,Complex.ofReal_sum,Complex.ofReal_mul]

theorem abs_mixing_bound (A : Set Y) (I : Set X) (T : Y → H → X)
    [Nonempty Y] [Nonempty H] (ε : ℝ) (hε : 0 ≤ ε)
    (hphase : ∀ χ : AddChar X ℂ, χ ≠ 0 → (∑ y, ‖phaseSum T χ y‖^2) ≤
      (Fintype.card Y : ℝ) * (Fintype.card H : ℝ)^2 * ε) :
    |mixedCountR A I T / ((Fintype.card Y : ℝ)*(Fintype.card H : ℝ)) -
      (sumInd A/(Fintype.card Y : ℝ)) * (sumInd I/(Fintype.card X : ℝ))| ≤
      Real.sqrt ((sumInd A/(Fintype.card Y : ℝ)) *
        (sumInd I/(Fintype.card X : ℝ)) * (Fintype.card X : ℝ) * ε) := by
  let n : ℝ := Fintype.card X
  let m : ℝ := Fintype.card Y
  let l : ℝ := Fintype.card H
  let a := sumInd A
  let b := sumInd I
  let c := mixedCountR A I T
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := X))
  have hm : 0 < m := Nat.cast_pos.mpr (Fintype.card_pos (α := Y))
  have hl : 0 < l := Nat.cast_pos.mpr (Fintype.card_pos (α := H))
  have ha : 0 ≤ a := sumInd_nonneg A
  have hb : 0 ≤ b := sumInd_nonneg I
  have hRaw := raw_mixing_bound A I T (m*l^2*ε) hphase
  simp only [mixed_cast,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hRaw
  change |n*c-l*a*b| ≤ n*Real.sqrt b*Real.sqrt (a*(m*l^2*ε)) at hRaw
  change |c/(m*l) - (a/m)*(b/n)| ≤ Real.sqrt ((a/m)*(b/n)*n*ε)
  have hprod : 0 < n*m*l := mul_pos (mul_pos hn hm) hl
  have hleft : n*c-l*a*b = n*m*l*(c/(m*l)-(a/m)*(b/n)) := by
    field_simp
  rw [hleft,abs_mul,abs_of_pos hprod] at hRaw
  have hRight : n*Real.sqrt b*Real.sqrt (a*(m*l^2*ε)) =
      n*m*l*Real.sqrt ((a/m)*(b/n)*n*ε) := by
    have hL : 0 ≤ n*Real.sqrt b*Real.sqrt (a*(m*l^2*ε)) :=
      mul_nonneg (mul_nonneg hn.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hR : 0 ≤ n*m*l*Real.sqrt ((a/m)*(b/n)*n*ε) := mul_nonneg hprod.le (Real.sqrt_nonneg _)
    have hg : 0 ≤ (a/m)*(b/n)*n*ε :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg ha hm.le) (div_nonneg hb hn.le)) hn.le) hε
    apply (sq_le_sq₀ hL hR).mp ?_ |>.antisymm ((sq_le_sq₀ hR hL).mp ?_)
    all_goals
      simp only [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt (mul_nonneg ha
        (mul_nonneg (mul_nonneg hm.le (sq_nonneg l)) hε)),Real.sq_sqrt hg]
      field_simp; ring_nf; exact le_rfl
  rw [hRight] at hRaw
  exact (mul_le_mul_iff_of_pos_left hprod).mp hRaw


omit [Fintype X] [Fintype H] in
noncomputable def corr (T : Y → H → X) (χ : AddChar X ℂ) (h h' : H) :=
  ∑ y, χ (T y h - T y h')

theorem moment_pair_expansion (T : Y → H → X) (χ : AddChar X ℂ) :
    ((∑ y, ‖phaseSum T χ y‖^2 : ℝ) : ℂ) = ∑ h', ∑ h, corr T χ h h' := by
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,phaseSum,
    map_sum,Finset.sum_mul,Finset.mul_sum,corr]
  calc
    _ = ∑ h', ∑ y, ∑ h, χ (T y h) * conj (χ (T y h')) := sum_comm
    _ = ∑ h', ∑ h, ∑ y, χ (T y h) * conj (χ (T y h')) := by
      apply sum_congr rfl
      intro h' _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro h' _
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro y _
      rw [sub_eq_add_neg,χ.map_add_eq_mul,χ.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

omit [Fintype H] in
theorem corr_trivial (T : Y → H → X) (χ : AddChar X ℂ) (h h' : H) :
    ‖corr T χ h h'‖ ≤ (Fintype.card Y : ℝ) := by
  simpa only [corr,χ.norm_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    norm_sum_le (Finset.univ : Finset Y) (fun y => χ (T y h - T y h'))

theorem moment_bound_of_few_bad_pairs (T : Y → H → X) (χ : AddChar X ℂ)
    (bad : H → Finset H) (K : ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hCount : ∀ h', ((bad h').card : ℝ) ≤ K)
    (hCorr : ∀ h h', h ∉ bad h' → ‖corr T χ h h'‖ ≤ (Fintype.card Y : ℝ)*η) :
    (∑ y, ‖phaseSum T χ y‖^2) ≤
      (Fintype.card H : ℝ) * ((Fintype.card Y : ℝ) * (K+(Fintype.card H : ℝ)*η)) := by
  classical
  let ny : ℝ := Fintype.card Y
  let nh : ℝ := Fintype.card H
  have hny : 0 ≤ ny := Nat.cast_nonneg _
  have hC (h' : H) : (∑ h, ‖corr T χ h h'‖) ≤ ny*(K+nh*η) := by
    have hB (h : H) : ‖corr T χ h h'‖ ≤ ny*((if h ∈ bad h' then 1 else 0)+η) := by
      by_cases hh : h ∈ bad h'
      · rw [if_pos hh]
        exact (corr_trivial T χ h h').trans (by nlinarith [mul_nonneg hny hη])
      · simpa only [if_neg hh,zero_add] using hCorr h h' hh
    have hI : (∑ h, if h ∈ bad h' then (1:ℝ) else 0) = ((bad h').card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    calc
      _ ≤ ∑ h, ny*((if h ∈ bad h' then 1 else 0)+η) :=
        sum_le_sum (fun h _ => hB h)
      _ = ny*(((bad h').card : ℝ)+nh*η) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,hI,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (hCount h') _) hny
  have hx := congrArg norm (moment_pair_expansion T χ)
  have hpos : 0 ≤ ∑ y, ‖phaseSum T χ y‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos] at hx
  rw [hx]
  calc
    _ ≤ ∑ h', ‖∑ h, corr T χ h h'‖ := norm_sum_le _ _
    _ ≤ ∑ h', ny*(K+nh*η) := by
      apply sum_le_sum
      intro h' _
      exact (norm_sum_le _ _).trans (hC h')
    _ = _ := by simp [ny,nh]

theorem abs_mixing_of_few_bad_pairs (A : Set Y) (I : Set X) (T : Y → H → X)
    [Nonempty Y] [Nonempty H] (bad : AddChar X ℂ → H → Finset H)
    (K η : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hCount : ∀ χ : AddChar X ℂ, χ ≠ 0 → ∀ h', ((bad χ h').card : ℝ) ≤ K)
    (hCorr : ∀ χ : AddChar X ℂ, χ ≠ 0 → ∀ h h', h ∉ bad χ h' →
      ‖corr T χ h h'‖ ≤ (Fintype.card Y : ℝ)*η) :
    |mixedCountR A I T / ((Fintype.card Y : ℝ)*(Fintype.card H : ℝ)) -
      (sumInd A/(Fintype.card Y : ℝ)) * (sumInd I/(Fintype.card X : ℝ))| ≤
      Real.sqrt ((sumInd A/(Fintype.card Y : ℝ)) *
        (sumInd I/(Fintype.card X : ℝ)) * (Fintype.card X : ℝ) *
          (K/(Fintype.card H : ℝ)+η)) := by
  have hH : 0 < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply abs_mixing_bound A I T _ (add_nonneg (div_nonneg hK hH.le) hη)
  intro χ hχ
  have h := moment_bound_of_few_bad_pairs T χ (bad χ) K η hη (hCount χ hχ) (hCorr χ hχ)
  refine h.trans_eq ?_
  field_simp


theorem sumInd_card {A : Type*} [Fintype A] (S : Set A) :
    sumInd S = (Nat.card S : ℝ) := by
  classical
  change (∑ i, if i ∈ S then (1:ℝ) else 0) = _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  let f : Finset A := Finset.univ.filter (· ∈ S)
  let iF : Fintype (↥f) := Fintype.ofFinite _
  have e : (↥f) ≃ S := Equiv.subtypeEquivRight (fun x => Finset.mem_filter_univ x)
  have h := Nat.card_congr e
  have hc := @Fintype.card_eq_nat_card (↥f) iF
  have hd := @Fintype.card_coe A f iF
  change (f.card : ℝ) = _
  exact_mod_cast hd.symm.trans (hc.trans h)

omit [AddCommGroup X] [Fintype X] in
theorem mixedCount_card (A : Set Y) (I : Set X) (T : Y → H → X) :
    mixedCountR A I T = (Nat.card {w : Y × H // w.1 ∈ A ∧ T w.1 w.2 ∈ I} : ℝ) := by
  classical
  let S : Set (Y × H) := {w | w.1 ∈ A ∧ T w.1 w.2 ∈ I}
  have he : mixedCountR A I T = sumInd S := by
    unfold mixedCountR sumInd
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro h _
    by_cases hy : y ∈ A <;> by_cases hh : T y h ∈ I <;> simp [Rindicator,S,hy,hh]
  exact he.trans (sumInd_card S)

end SemifieldMarkers.FourierMixing
