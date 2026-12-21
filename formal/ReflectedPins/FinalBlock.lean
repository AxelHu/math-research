import ReflectedPins.Pullback

/-! Charge every marked position in the terminal block and preserve all earlier unused incoming information. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def blockCost (n : ℕ) (p q E C r : ℝ) := floorCost p q C r*√(n*E)+2*E

namespace Rows

variable {n b v d : ℕ} {p q E C r : ℝ} (R : Rows n p q E)

def early (v : ℕ) := ∑ k ∈ range v, R.spare k
def tail (v b : ℕ) := R.S.filter fun k => v ≤ k ∧ k < b

theorem early_mono (h : v ≤ b) : R.early v ≤ R.early b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => R.spare_nn k)

theorem early_nn (v : ℕ) : 0 ≤ R.early v := sum_nonneg fun k _ => R.spare_nn k

theorem mass_difference (h : v ≤ b) : ((R.tail v b).card:ℝ) = R.M b - R.M v := by
  let s := R.S.filter fun k => k < b
  let t := R.S.filter fun k => k < v
  have he : R.tail v b = s \ t := by
    ext k
    simp only [tail,s,t,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hk,h₁,h₂⟩
      exact ⟨⟨hk,h₂⟩,fun hh => hh.2.not_ge h₁⟩
    · rintro ⟨⟨hk,hb⟩,hx⟩
      exact ⟨hk,le_of_not_gt fun hh => hx ⟨hk,hh⟩,hb⟩
  have hs : t ⊆ s := by
    intro k hk
    obtain ⟨hk,he'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk,he'.trans_le h⟩
  rw [he,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  rfl

theorem terminal (C : ℝ) (h : v ≤ b) (hv : b-d ≤ v) :
    C*(R.M b-R.M v) ≤
      (∑ k ∈ Ico (b-d) b, R.want C k) + ∑ k ∈ Ico v b, R.spare k := by
  have he (i : ℕ) (hi : i ∈ R.tail v b) : C ≤ R.want C i+R.spare i := by
    rw [spare,R.active_zero _ (mem_filter.mp hi).1,sub_zero]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  have hs := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,R.mass_difference h,mul_comm,sum_add_distrib] at hs
  have hvb : R.tail v b ⊆ Ico v b := fun _ hi => mem_Ico.mpr (mem_filter.mp hi).2
  have hb' : R.tail v b ⊆ Ico (b-d) b := fun i hi => by
    obtain ⟨hl,hr⟩ := mem_Ico.mp (hvb hi)
    exact mem_Ico.mpr ⟨hv.trans hl,hr⟩
  exact hs.trans (add_le_add
    (sum_le_sum_of_subset_of_nonneg hb' (fun _ _ _ => R.positive _ _))
    (sum_le_sum_of_subset_of_nonneg hvb (fun _ _ _ => R.spare_nn _)))

theorem block (g : Gain p q C r) (hc : R.Gap C r)
    (hb : b ∈ R.S) (hd : d ≤ b) (h : R.Dense C b d)
    (hv : v ≤ b) (hx : b-d ≤ v)
    (move : d = b ∨ ∃ u ∈ R.S, u ≤ b ∧ d = shift b u) :
    R.loss C b ≤ C*R.M v-R.early v+blockCost n p q E C r := by
  have hh := R.terminal C hv hx
  rw [sum_Ico_eq_sub R.spare hv] at hh
  unfold loss early blockCost
  linarith only [hh,R.cancel C hd move,R.floor_sum g hc hb hd h,R.account hb]

end Rows

end ReflectedPins
