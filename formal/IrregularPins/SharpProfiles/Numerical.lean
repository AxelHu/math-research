import IrregularPins.SharpProfiles.Optimum

/-! Equivalent tests in the plane and at equal source and pin exponents. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {d h s t : ℝ}

theorem plane_value (ht : 1 ≤ t) (ht' : t ≤ 2) : sharp 2 1 t = (t+1)/3 := by
  have P : Parameters 2 2 1 t := ⟨le_rfl,le_rfl,by norm_num,by norm_num,ht,ht'⟩
  have W := bend_params P (by unfold alpha; linarith)
  have he : sharp 2 1 t = firstTerm 2 1 t :=
    le_antisymm ((sharp_lower P W.profile).trans W.upper_score) (le_max_left _ _)
  rw [he,firstTerm]
  ring

theorem plane_threshold (hs : 1 ≤ s) (ht : 1 ≤ t) (ht' : t ≤ 2) :
    (∀ f, Profile 2 t f → 2-s < T f 2 2 (min s (min t (2-1)))) ↔ 5 < 3*s+t := by
  have P : Parameters 2 2 1 t := ⟨le_rfl,le_rfl,by norm_num,by norm_num,ht,ht'⟩
  rw [show (2:ℝ)-1 = 1 by norm_num,min_eq_right ht,min_eq_right hs,threshold P,plane_value ht ht']
  constructor <;> intro he <;> linarith only [he]

theorem equal_value (P : Parameters d h s s) : sharp h s s = h*s/(h+1) := by
  have W := bend_params P (mul_le_of_le_one_left P.pos.le P.alpha_lt.le)
  have he : sharp h s s = firstTerm h s s :=
    le_antisymm ((sharp_lower P W.profile).trans W.upper_score) (le_max_left _ _)
  rw [he,firstTerm]
  ring

theorem equal_threshold (P : Parameters d h s s) :
    (∀ f, Profile d s f → d-s < T f d h s) ↔ d/2+d/(4*h+2) < s := by
  have hp : 0 < h+1 := by linarith [P.two]
  have hq : 0 < 4*h+2 := by linarith [P.two]
  rw [threshold P,equal_value P,← sub_lt_iff_lt_add',lt_div_iff₀ hp,add_comm (d/2),
    ← lt_sub_iff_add_lt,div_lt_iff₀ hq]
  constructor <;> intro he <;> linarith only [he]

theorem ceiling_threshold {D : ℕ} (hd : 2 ≤ D) (hs : (D:ℝ)/2 < s)
    (hu : s ≤ (D:ℝ)-1) :
    let H := (⌈s⌉₊:ℝ)+1
    (∀ f, Profile D s f → (D:ℝ)-s < T f D H s) ↔ (D:ℝ)/2 + D/(4*H+2) < s := by
  intro H
  have hs₀ : 0 < s := by linarith [Nat.cast_nonneg (α:=ℝ) D]
  have hj : 1 ≤ (⌈s⌉₊:ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hs₀
  have hk : ⌈s⌉₊ ≤ D-1 := by
    apply Nat.ceil_le.mpr
    rwa [Nat.cast_sub (show 1 ≤ D by omega),Nat.cast_one]
  have hh : H ≤ D := by
    unfold H
    rw [← Nat.cast_add_one]
    exact_mod_cast (show ⌈s⌉₊+1 ≤ D by omega)
  apply equal_threshold
  exact ⟨by unfold H; linarith,hh,hs₀,by unfold H; linarith [Nat.le_ceil s],le_rfl,by linarith⟩

end SharpProfiles
