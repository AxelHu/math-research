import EntropyIncrements.Choice

/-!
# Exact fractional superadditivity of the shifted entropy power

The inequality uses scalar data and requires no differentiability
of M. Strictness only requires differentiability of the score norm
for one factor whose entropy is positive and strictly smaller.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace RealData

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ}
variable (A : RealData w H L)

include A

theorem target {K : ℝ} (hp : 0 < K) (hb : exp H-1 ≤ K)
    (hs : totalPower w L = K^2) : K ≤ exp H-1 := by
  have he := (A.estimate (A.choice hp hb hs)).1
  rw [A.common_sum hp hb hs] at he
  have hh := (Real.log_le_iff_le_exp (by positivity : 0 < 1+K)).mp he
  linarith only [hh]

/-- No restriction on the total weight. -/
theorem exact_power : (∑ j, w j * shifted (L j)) ≤ shifted H := by
  change totalPower w L ≤ (exp H-1)^2
  by_contra! ht
  let K := Real.sqrt (totalPower w L)
  have hp : 0 < K := Real.sqrt_pos.mpr ((sq_nonneg _).trans_lt ht)
  have hs : totalPower w L = K^2 := (Real.sq_sqrt A.total_nonneg).symm
  have hb : exp H-1 < K := by
    by_contra! h
    exact ht.not_ge (hs.trans_le (pow_le_pow_left₀ hp.le h _))
  exact hb.not_ge (A.target hp hb.le hs)

omit A in
theorem shifted_pos {m : ℝ} (hm : 0 < m) : 0 < shifted m :=
  pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hm)) _

/-- Strictness for a single intermediate factor. -/
theorem strict_power (j : J) (hw : 0 < w j) (hl : 0 < L j) (hu : L j < H)
    (hd : Differentiable ℝ (A.part j).M) :
    (∑ i, w i * shifted (L i)) < shifted H := by
  apply lt_of_le_of_ne A.exact_power
  intro he
  have hp : 0 < exp H-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (hl.trans hu))
  have hs : totalPower w L = (exp H-1)^2 := he
  have ht := (A.estimate (A.choice hp le_rfl hs)).2 j
    (A.positive_mass hp le_rfl hs j hw hl)
    (A.positive_length hp le_rfl hs j hl (sub_lt_sub_right (exp_lt_exp.mpr hu) 1)) hl hd
  rw [A.common_sum hp le_rfl hs,add_sub_cancel,log_exp] at ht
  exact ht.false

/-- The positive-mass, positive-entropy terms, counted by weight. -/
def activeWeight (w L : J → ℝ) :=
  ∑ j, if 0 < w j ∧ 0 < L j then w j else 0

theorem value_on_active
    (hl : ∀ j, 0 < w j → 0 < L j → L j = H) :
    (∑ j, w j * shifted (L j)) = activeWeight w L * shifted H := by
  rw [activeWeight,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    rw [hl j h.1 h.2]
  rename_i h
  rcases (A.weight j).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  have he' := le_antisymm (le_of_not_gt (fun h' => h ⟨he,h'⟩)) (A.part j).terminal
  simp [he',shifted]

theorem equality (hh : 0 < H) (hd : ∀ j, Differentiable ℝ (A.part j).M) :
    (∑ j, w j * shifted (L j)) = shifted H ↔
      activeWeight w L = 1 ∧ ∀ j, 0 < w j → 0 < L j → L j = H := by
  constructor
  · intro he
    have hl (j : J) (hw : 0 < w j) (hp : 0 < L j) : L j = H :=
      (A.part_le j).eq_or_lt.resolve_right fun hu =>
        (A.strict_power j hw hp hu (hd j)).ne he
    refine ⟨?_,hl⟩
    apply mul_right_cancel₀ (shifted_pos hh).ne'
    rw [one_mul,← A.value_on_active hl,he]
  · rintro ⟨h₁,h₂⟩
    rw [A.value_on_active h₂,h₁,one_mul]

end RealData
end EntropyIncrements
