import GaussianPins.Twin

/-! Uniform fine projected mesh from four long thin rationally rotated rectangles.
Unlike the square-grid proof, the transverse radius only needs to exceed a
fixed absolute constant. -/
noncomputable section
open Complex Set Metric
namespace GaussianPins.Thin
abbrev H : ℕ := 5000000000
abbrev Box (m h : ℕ) := Fin (2*m+1) × Fin (2*h+1)
def rect (m h : ℕ) (j : Box m h) : ℂ := ⟨coord j.1, coord j.2⟩
lemma rect_lat (m h : ℕ) (j : Box m h) : lattice (rect m h j) := ⟨_,_,rfl,rfl⟩
lemma rect_bound (m h : ℕ) (j : Box m h) : ‖rect m h j‖ ≤ (m:ℝ)+h :=
  (norm_le_abs_re_add_abs_im _).trans (add_le_add (coord_bound j.1) (coord_bound j.2))
lemma rect_gap (m h : ℕ) {a b : Box m h} (h' : a ≠ b) :
    1 ≤ dist (rect m h a) (rect m h b) := by
  rw [Complex.dist_eq]
  by_cases e : a.1 = b.1
  · exact (coord_separated (fun f => h' (Prod.ext e f))).trans (abs_im_le_norm (rect m h a - rect m h b))
  · exact (coord_separated e).trans (abs_re_le_norm (rect m h a - rect m h b))
lemma rect_surj {m h : ℕ} {a b : ℤ} (ha : |a| ≤ (m:ℤ)) (hb : |b| ≤ (h:ℤ)) :
    ∃ j : Box m h, rect m h j = ⟨a,b⟩ := by
  rw [abs_le] at ha hb
  let i : Fin (2*m+1) := ⟨(a+m).toNat,by omega⟩
  let j : Fin (2*h+1) := ⟨(b+h).toNat,by omega⟩
  have hi : coord i = a := by unfold coord i; dsimp; omega
  have hj : coord j = b := by unfold coord j; dsimp; omega
  exact ⟨(i,j),by simp [rect,hi,hj]⟩

def quarter : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr norm_I⟩
def axis (j : Fin 2) : Circle := if j = 0 then 1 else quarter

lemma axis_choice (w : Circle) : ∃ j : Fin 2, 2/3 ≤ |(((w * axis j : Circle):ℂ)).re| := by
  have he := Complex.sq_norm (w:ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at he
  by_cases h : 2/3 ≤ |(w:ℂ).re|
  · exact ⟨0,by simpa [axis] using h⟩
  refine ⟨1,?_⟩
  simp [axis,quarter, Complex.mul_re]
  by_contra! e
  have hr := abs_lt.mp (not_le.mp h)
  have hi := abs_lt.mp e
  nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0 < (w:ℂ).re + 2/3),
    mul_pos (sub_pos.mpr hi.2) (by linarith [hi.1] : 0 < (w:ℂ).im + 2/3)]

lemma fine_axis {w : Circle} (hf : Fine w) (j : Fin 2) : Fine (w*axis j) := by
  by_cases e : j = 0
  · simpa [axis,e] using hf
  obtain ⟨z,hz,h1,h2,h3⟩ := hf
  have ha : lattice (-I) := ⟨0,-1,by simp,by simp⟩
  have he : project (w*axis j) (-I*z) = project w z := by
    rw [project,project,Circle.coe_mul]
    simp [axis,e,quarter,mul_assoc]; ring
  refine ⟨_,ha.mul hz,by simpa using h1,?_,?_⟩ <;> rwa [he]

/-- In a well-aligned rectangle, first round along its long axis, then
correct the bounded error in a fixed square using the paper's small turn. -/
lemma mesh {v : Circle} (hf : Fine v) (hv : 2/3 ≤ |(v:ℂ).re|)
    {m h : ℕ} (hh : H ≤ h) (hm : 4*(H+1) ≤ m)
    {t : ℝ} (ht : |t| ≤ (m:ℝ)/2) :
    ∃ j : Box m h, |t - project v (rect m h j)| ≤ 1/50 := by
  let c := (v:ℂ).re
  have hc : 0 < |c| := by dsimp [c]; linarith
  have hu : |c| ≤ 1 := (abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  let k := round (t/c)
  have hk : |t/c-(k:ℝ)| ≤ 1/2 := abs_sub_round _
  have hab : |t/c| ≤ 3*(m:ℝ)/4 := by
    rw [abs_div,div_le_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 3*(m:ℝ)/4)
    dsimp [c]; linarith
  have hk' : |(k:ℝ)| ≤ 3*(m:ℝ)/4+1 := by
    rw [abs_le] at hk hab ⊢; constructor <;> linarith
  have he : |t-(k:ℝ)*c| ≤ 1 := by
    have eq' : t-(k:ℝ)*c = (t/c-k)*c := by rw [sub_mul,div_mul_cancel₀ _ (abs_pos.mp hc)]
    rw [eq', abs_mul]
    exact (mul_le_mul hk hu (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨i,hi⟩ := hf.cover (m:=H) (by norm_num) (t:=t-k*c) (by norm_num [H] at *; linarith)
  let a : ℤ := coord (pair H i).1
  let b : ℤ := coord (pair H i).2
  have ha : |(a:ℝ)| ≤ H := coord_bound _
  have hb : |(b:ℝ)| ≤ H := coord_bound _
  have hm' : 4*((H:ℝ)+1) ≤ m := by exact_mod_cast hm
  have hma : |((k+a : ℤ):ℝ)| ≤ m := by
    rw [Int.cast_add]; exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨j,hj⟩ := rect_surj (h:=h) (by exact_mod_cast hma)
    (by exact_mod_cast hb.trans (by exact_mod_cast hh : (H:ℝ) ≤ h))
  have hj' : rect m h j = (k:ℂ) + grid H i := by
    rw [hj]; apply Complex.ext <;> simp [grid,a,b]
  have e : project v (rect m h j) = (k:ℝ)*c + project v (grid H i) := by
    rw [hj',project,project,mul_add,add_re]
    simp [Complex.mul_re,c,mul_comm]
  exact ⟨j,by rw [e,←sub_sub]; exact hi⟩

end GaussianPins.Thin
