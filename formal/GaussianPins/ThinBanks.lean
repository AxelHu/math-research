import GaussianPins.ThinMesh
import GaussianPins.Examples

/-! Four separated rectangles of Gaussian rational digits, and their
unrotated companions. The narrow side may be asymptotically negligible. -/
noncomputable section
open Complex Set Metric
namespace GaussianPins.Thin

abbrev Tags := Fin 2 × Fin 2
abbrev Labels (m h : ℕ) := Tags × Box m h
def count (m h : ℕ) := Fintype.card (Labels m h)
lemma count_eq (m h : ℕ) : count m h = 4*((2*m+1)*(2*h+1)) := by
  simp [count,Labels,Tags,Box]
def dec (m h : ℕ) : Fin (count m h) ≃ Labels m h :=
  (Fintype.equivFin (Labels m h)).symm

private def shift (m : ℕ) (j : Fin 2) : ℤ := if j = 0 then -2*(m:ℤ) else 2*m
def ctr (m : ℕ) (k : Tags) : ℂ := ⟨shift m k.1,shift m k.2⟩
private lemma shift_abs (m : ℕ) (i : Fin 2) : |(shift m i:ℝ)| = 2*m := by
  unfold shift; split <;> push_cast <;> simp
private lemma shift_gap (m : ℕ) {i j : Fin 2} (h : i ≠ j) :
    |(shift m i:ℝ) - (shift m j:ℝ)| = 4*m := by
  fin_cases i <;> fin_cases j <;> norm_num [shift] at *
  all_goals first | omega | ring_nf; simp
lemma ctr_bound (m : ℕ) (k : Tags) : ‖ctr m k‖ ≤ 4*(m:ℝ) := by
  have e := norm_le_abs_re_add_abs_im (ctr m k)
  change ‖ctr m k‖ ≤ |(shift m k.1:ℝ)| + |(shift m k.2:ℝ)| at e
  rw [shift_abs,shift_abs] at e; linarith
lemma ctr_gap (m : ℕ) {i j : Tags} (h : i ≠ j) : 4*(m:ℝ) ≤ ‖ctr m i-ctr m j‖ := by
  by_cases e : i.1 = j.1
  · have h' : i.2 ≠ j.2 := fun he => h (Prod.ext e he)
    exact (shift_gap m h').symm.le.trans (abs_im_le_norm (ctr m i-ctr m j))
  · exact (shift_gap m e).symm.le.trans (abs_re_le_norm (ctr m i-ctr m j))

def factor (B : Bool) : ℝ := if B then denom else 1
def spin (B : Bool) (i : Tags) : Circle := if B then turn i.1 * axis i.2 else 1
lemma factor_pos (B : Bool) : 0 < factor B := by cases B <;> simp [factor,denom_pos]
def raw (B : Bool) (m h : ℕ) (k : Labels m h) : ℂ :=
  ctr m k.1 + (spin B k.1:ℂ)*rect m h k.2
def digit (B : Bool) (m h : ℕ) (k : Fin (count m h)) : ℂ :=
  (factor B : ℂ) * raw B m h (dec m h k)
lemma raw_bound (B : Bool) (m h : ℕ) (k : Labels m h) (hh : h ≤ m) :
    ‖raw B m h k‖ ≤ 6*(m:ℝ) := by
  unfold raw
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Circle.norm_coe,one_mul]
  have := rect_bound m h k.2; have := ctr_bound m k.1
  have : (h:ℝ) ≤ m := by exact_mod_cast hh
  linarith
lemma raw_gap {m h : ℕ} (B : Bool) (hm : 1 ≤ m) (hh : 2*h ≤ m)
    {k l : Labels m h} (hne : k ≠ l) : 1 ≤ ‖raw B m h k - raw B m h l‖ := by
  by_cases e : k.1 = l.1
  · have h' : k.2 ≠ l.2 := fun f => hne (Prod.ext e f)
    simpa [raw,e,←mul_sub,Complex.dist_eq] using rect_gap m h h'
  · let a := (↑(spin B k.1):ℂ)*rect m h k.2
    let b := (↑(spin B l.1):ℂ)*rect m h l.2
    have ha : ‖a‖ ≤ (m:ℝ)+h := by simpa [a] using rect_bound m h k.2
    have hb : ‖b‖ ≤ (m:ℝ)+h := by simpa [b] using rect_bound m h l.2
    have he := norm_sub_norm_le (ctr m k.1-ctr m l.1) (-(a-b))
    rw [sub_neg_eq_add,norm_neg] at he
    change 1 ≤ ‖ctr m k.1 + a - (ctr m l.1+b)‖
    rw [add_sub_add_comm]
    have := ctr_gap m e
    have hh' : 2*(h:ℝ) ≤ m := by exact_mod_cast hh
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith [norm_sub_le a b]
lemma digit_lat (B : Bool) (m h : ℕ) (k : Fin (count m h)) : lattice (digit B m h k) := by
  let l := dec m h k
  have ho : lattice (ctr m l.1) := ⟨_,_,rfl,rfl⟩
  have ha : lattice ((axis l.1.2):ℂ) := by
    by_cases e : l.1.2=0
    · exact ⟨1,0,by simp [axis,e],by simp [axis,e]⟩
    · exact ⟨0,1,by simp [axis,e,quarter],by simp [axis,e,quarter]⟩
  cases B
  · simpa [digit,raw,spin,factor,l] using ho.add (rect_lat m h l.2)
  · have hf : lattice (denom:ℂ) := ⟨250000000001,0,by simp [denom],by simp⟩
    have e := (hf.mul ho).add (((turn_integral l.1.1).mul ha).mul (rect_lat m h l.2))
    simpa only [digit,raw,spin,factor,ite_true,Circle.coe_mul,mul_add,mul_assoc,l] using e

def system (B : Bool) {m h : ℕ} (hh : h ≤ m) {b : ℂ} (hb : ‖b‖ = 25*(m:ℝ))
    (hn : 1 < 25*(m:ℝ)) : System (count m h) where
  b := b
  N := 25*(m:ℝ)
  digit := digit B m h
  C := factor B * (6*(m:ℝ))
  hN := hn
  hb := hb
  hC := mul_nonneg (factor_pos _).le (by positivity)
  bd := fun j => by
    rw [digit,norm_mul,norm_real,Real.norm_of_nonneg (factor_pos _).le]
    exact mul_le_mul_of_nonneg_left (raw_bound _ _ _ _ hh) (factor_pos _).le

lemma separated {m h : ℕ} (B : Bool) (hh : 2*h ≤ m) (hm : 2 ≤ m) {b : ℂ}
    (hb : ‖b‖ = 25*(m:ℝ)) (hn : 1 < 25*(m:ℝ)) :
    (system B (show h ≤ m by omega) hb hn).Spaced (factor B/4) := by
  refine ⟨by positivity [factor_pos B],fun i j hij => ?_⟩
  have gap := raw_gap B (by omega : 1 ≤ m) hh ((dec m h).injective.ne hij)
  have hpos : 0 < 25*(m:ℝ)-1 := by linarith
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hc : 6*(m:ℝ)/(25*m-1) ≤ 1/4 := by
    apply (div_le_iff₀ hpos).mpr; linarith
  change factor B / 4 + 2 * (factor B * (6*(m:ℝ))/(25*m-1)) ≤ dist _ _
  change _ ≤ dist ((factor B:ℂ)*_) ((factor B:ℂ)*_)
  rw [Complex.dist_eq,←mul_sub,norm_mul,norm_real,Real.norm_of_nonneg (factor_pos _).le]
  have h := mul_le_mul_of_nonneg_left hc (factor_pos B).le
  rw [←mul_div_assoc] at h
  nlinarith [mul_le_mul_of_nonneg_left gap (factor_pos B).le, factor_pos B]

set_option maxHeartbeats 600000 in
lemma bright_net {m h : ℕ} (hH : H ≤ h) (hm : 4*(H+1) ≤ m) (hh : h ≤ m) {b : ℂ}
    (hb : ‖b‖ = 25*(m:ℝ)) (hn : 1 < 25*(m:ℝ)) :
    (system true hh hb hn).Net (denom*((m:ℝ)/2)) := by
  intro v
  obtain ⟨i,hi⟩ := two_turns v
  obtain ⟨j,hj⟩ := axis_choice (v*turn i)
  let k : Tags := (i,j)
  let w := (v*turn i)*axis j
  obtain ⟨z,hz⟩ := rect_surj (m:=m) (h:=h) (a:=0) (b:=0) (by simp) (by simp)
  have hz' : rect m h z = 0 := hz.trans (by apply Complex.ext <;> simp)
  refine ⟨(dec m h).symm (k,z),?_⟩
  intro t ht
  have hp := denom_pos
  have htt : |t/denom| ≤ (m:ℝ)/2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]; exact ht
  obtain ⟨l,hl⟩ := mesh (fine_axis hi j) hj hH hm htt
  refine ⟨(dec m h).symm (k,l),?_⟩
  change |t-(project v (digit true m h _) - project v (digit true m h _))| ≤ _
  have pe (l : Box m h) : project v (digit true m h ((dec m h).symm (k,l))) =
      denom * (project v (ctr m k) + project w (rect m h l)) := by
    simp only [digit,Equiv.apply_symm_apply,raw,spin,factor,ite_true,project,Circle.coe_mul]
    rw [mul_left_comm (v:ℂ),mul_add,Complex.mul_re ((denom:ℝ):ℂ)]
    simp [w,k,Circle.coe_mul,mul_assoc]
  rw [pe,pe,hz']; simp only [project, mul_zero,zero_re,add_zero] at *
  rw [show t - (denom*(_+_)-denom*_) = denom*(t/denom-((w:ℂ)*rect m h l).re) by
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']; ring, abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left hl hp.le).trans_eq
  change denom * (1/50) = denom * ((m:ℝ)/2) / (25*(m:ℝ))
  have hmp : (m:ℝ) ≠ 0 := by
    have hmpos : 0 < m := by omega
    exact_mod_cast hmpos.ne'
  field_simp; ring

end GaussianPins.Thin
