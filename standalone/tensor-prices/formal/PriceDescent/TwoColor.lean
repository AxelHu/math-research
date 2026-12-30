module

public import PriceDescent.Colors

/-! Exact representative degree for the two-color construction, uniformly
over every list of projective readouts and every nontrivial character. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open Finset
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def colorValue (p : ℕ) (w : I → ℕ) (x : (I → K) × (I → K)) : K :=
  ∑ i ∈ univ.filter (fun i => w i = 0), x.2 i * ∏ t ∈ univ.erase i, x.1 t ^ (p ^ w t)

theorem sum_color_axis (s : Finset I) (v : I → K) (i : I) :
    (∑ j, colorAxis s j (v j)).1 i = (if i ∈ s then 0 else v i) ∧
    (∑ j, colorAxis s j (v j)).2 i = (if i ∈ s then v i else 0) := by
  rw [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Finset.sum_apply,sum_eq_single i]
  · rw [sum_eq_single i]
    · by_cases hi : i ∈ s <;> simp [colorAxis,hi]
    · intro j _ hj
      by_cases h : j ∈ s <;> simp [colorAxis,h,hj.symm]
    · simp
  · intro j _ hj
    by_cases h : j ∈ s <;> simp [colorAxis,h,hj.symm]
  · simp

theorem colorValue_one (p : ℕ) (w : I → ℕ) (j : I) (hj : w j = 0) (v : I → K) :
    colorValue p w (∑ i, colorAxis {j} i (v i)) = ∏ i, v i ^ (p ^ w i) := by
  rw [colorValue,sum_eq_single j]
  · rw [(sum_color_axis {j} v j).2,ite_eq_left (mem_singleton_self j),
      ← mul_prod_erase univ _ (mem_univ j),hj,pow_zero,pow_one]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [(sum_color_axis {j} v i).1,ite_eq_right (mt mem_singleton.mp (mem_erase.mp hi).1)]
  · intro i _ hi
    rw [(sum_color_axis {j} v i).2,ite_eq_right (mt mem_singleton.mp hi),zero_mul]
  · simp [hj]

variable {p : ℕ} [hp : Fact p.Prime]

theorem colorValue_many (w : I → ℕ) (s : Finset I) (hs : 1 < s.card) (v : I → K) :
    colorValue p w (∑ i, colorAxis s i (v i)) = 0 := by
  apply sum_eq_zero
  intro i _
  obtain ⟨j,hj,hne⟩ := exists_mem_ne hs i
  have hz : ∏ t ∈ univ.erase i, (∑ u, colorAxis s u (v u)).1 t ^ (p ^ w t) = 0 := by
    refine prod_eq_zero (mem_erase.mpr ⟨hne,mem_univ j⟩) ?_
    rw [(sum_color_axis s v j).1,ite_eq_left hj,zero_pow (pow_pos hp.out.pos _).ne']
  rw [hz,mul_zero]

omit [DecidableEq I] in
def dilateRight (z : K) : (I → K) × (I → K) →+ (I → K) × (I → K) :=
  (AddMonoidHom.id _).prodMap (AddMonoidHom.mulLeft (fun _ => z))

omit [DecidableEq I] in
theorem twoReadout_dilate (c : I → K) (z : K) :
    (twoReadout c).comp (dilateRight z) =
      ((AddMonoidHom.id _).prodMap (Witt.scale z)).comp (twoReadout c) := by
  apply AddMonoidHom.ext
  intro x
  refine Prod.ext rfl ?_
  change ∑ i, c i * (z * x.2 i) = z * ∑ i, c i * x.2 i
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fact p.Prime] in
theorem colorValue_dilate (w : I → ℕ) (z : K) (x : (I → K) × (I → K)) :
    colorValue p w (dilateRight z x) = z * colorValue p w x := by
  rw [colorValue,colorValue,mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

variable [Fintype K]
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

theorem colorTable_detect (w : I → ℕ) (s : Finset I) (j : I) (hs : 1 < s.card)
    (hj : w j = 0) (hw : ∀ i, p ^ w i < Fintype.card K) :
    pairing ρ (colorValue p w) (colorTable p K w s j) ≠ 0 := by
  rw [colorTable,map_sub,blockTable_detect _ _ _ hw (colorValue_one p w j hj),
    blockTable_vanish _ _ _ (colorValue_many w s hs),sub_zero]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

variable [CharP K p]

omit [Fintype K] in
theorem colorValue_degree (w : I → ℕ) :
    DegreeLT (Fintype.card I + 1) (colorValue (K := K) p w) := by
  unfold colorValue
  refine degree_sum (univ.filter (fun i => w i = 0))
    (fun i (x : (I → K) × (I → K)) => x.2 i * ∏ t ∈ univ.erase i, x.1 t ^ (p ^ w t)) ?_
  intro i _
  let l : I → ((I → K) × (I → K) →+ K) := fun t =>
    if t = i then (Pi.evalAddMonoidHom (fun _ => K) i).comp (AddMonoidHom.snd _ _)
    else (iterateFrobenius K p (w t)).toAddMonoidHom.comp
      ((Pi.evalAddMonoidHom (fun _ => K) t).comp (AddMonoidHom.fst _ _))
  have he (x : (I → K) × (I → K)) :
      x.2 i * ∏ t ∈ univ.erase i, x.1 t ^ (p ^ w t) = ∏ t, l t x := by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    have hi : l i x = x.2 i := by dsimp only [l]; rw [ite_eq_left rfl]; rfl
    rw [hi]
    congr 1
    refine prod_congr rfl fun t ht => ?_
    dsimp only [l]
    rw [ite_eq_right (mem_erase.mp ht).1]
    rfl
  rw [funext he]
  exact degree_product l univ (le_of_eq card_univ)

/-- No restriction on the number or support of the readouts. The sum
of the powers over the exchanged set need only be congruent to 1 modulo
q - 1. In particular it can be the integer q, also for q = 2. -/
theorem color_degree_all {J : Type*} [Fintype J] (w : I → ℕ) (s : Finset I)
    (j : I) (hs : 1 < s.card) (hj : j ∉ s) (hwj : w j = 0)
    (hw : ∀ i, p ^ w i < Fintype.card K)
    (he : (∑ i ∈ s, p ^ w i) ≡ 1 [MOD Fintype.card K - 1])
    (c : J → I → K) (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    DegreeLT (Fintype.card I + 1) (ψ ∘ colorValue p w) ∧
      ¬ ∃ g, Local (fun i => twoReadout (c i)) g ∧
        DegreeLT (Fintype.card I) ((ψ ∘ colorValue p w)-g) := by
  have hs' : s.Nonempty := card_pos.mp (by omega)
  have hpow : Witt.ExponentsEq K (∑ i ∈ s, p ^ w i) (p ^ w j) := by
    intro z
    rw [hwj,pow_zero]
    by_cases hz : z = 0
    · have hpos : 0 < ∑ i ∈ s, p ^ w i := sum_pos (fun _ _ => pow_pos hp.out.pos _) hs'
      rw [hz,zero_pow hpos.ne',pow_one]
    · exact pow_eq_pow_of_modEq he (FiniteField.pow_card_sub_one_eq_one z hz)
  refine ⟨degree_character ψ (colorValue_degree _),?_⟩
  refine witt_no_lower_degree_of_homogeneous _ _ (Fintype.card_pos_iff.mpr ⟨j⟩)
    (colorTable_mem w s j) ?_ (colorTable_detect w s j hs hwj hw) ψ hψ
  intro z
  refine ⟨dilateRight z,colorValue_dilate w z,fun i => ?_⟩
  rw [twoReadout_dilate,← push_push,colorTable_balanced _ w s j hs' hj hpow,map_zero]

end PhasePrices.Polar
