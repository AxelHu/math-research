import GaussianPins.Mesh
import Mathlib.Algebra.Order.Round

/-!
# Uniform net by two rounds of integer rounding
-/
noncomputable section
open Complex Set
namespace GaussianPins

lemma short_round (v : Circle) (t : ℝ) :
    ∃ w : ℂ, lattice w ∧ ‖w‖ ≤ |t|+1 ∧ |t-project v w| ≤ 1 := by
  let s := (v : ℂ)⁻¹ * (t : ℂ)
  let w : ℂ := ⟨round s.re,round s.im⟩
  have he : ‖s-w‖ ≤ 1 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add (abs_sub_round s.re) (abs_sub_round s.im)).trans (by norm_num)
  have hs : ‖s‖ = |t| := by simp [s]
  have hp : project v (s-w) = t - project v w := by
    simp [s,project,mul_sub]
  refine ⟨w,⟨_,_,rfl,rfl⟩,?_,hp ▸ (project_bound v (s-w)).trans he⟩
  linarith [norm_sub_norm_le w s, norm_sub_rev s w]

lemma fine_round {d h : ℝ} (hd : |d| ≤ 1) (hl : 1/1000000 ≤ |h|) (hu : |h| ≤ 1/50) :
    ∃ n : ℤ, |(n:ℝ)| ≤ 2000000 ∧ |d - n*h| ≤ 1/50 := by
  have hp : 0 < |h| := by linarith
  have he : |d/h| ≤ 1000000 := by rw [abs_div,div_le_iff₀ hp]; linarith
  let n := round (d/h)
  have hr : |d/h - n| ≤ 1/2 := abs_sub_round _
  refine ⟨n,?_,?_⟩
  · rw [abs_le] at hr he ⊢
    constructor <;> linarith
  · have hne := abs_pos.mp hp
    rw [show d - n*h = (d/h-n)*h by rw [sub_mul,div_mul_cancel₀ _ hne],abs_mul]
    exact (mul_le_mul_of_nonneg_right (show |d/h-n| ≤ 1 by linarith)
      hp.le).trans (by simpa only [one_mul] using hu)

lemma Fine.cover {v : Circle} (hf : Fine v) {m : ℕ} (hm : 5000000000 ≤ (m:ℝ))
    {t : ℝ} (ht : |t| ≤ m/2) : ∃ i : Index m, |t - project v (grid m i)| ≤ 1/50 := by
  obtain ⟨z,hz,hu,hl,hh⟩ := hf
  obtain ⟨w,hw,hw',he⟩ := short_round v t
  obtain ⟨n,hn,ha⟩ := fine_round he hl hh
  let a := w + n*z
  have hlat : lattice a := hw.add ((show lattice (n:ℂ) from ⟨n,0,by simp,by simp⟩).mul hz)
  have ha' : ‖a‖ ≤ (m:ℝ) := by
    have e : ‖(n:ℂ)‖ ≤ 2000000 := by exact_mod_cast (show |n| ≤ 2000000 by exact_mod_cast hn)
    have hx := mul_le_mul e hu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2000000)
    unfold a
    linarith [norm_add_le w ((n:ℂ)*z),norm_mul (n:ℂ) z]
  obtain ⟨x,y,hx,hy⟩ := hlat
  have h1 := (abs_re_le_norm a).trans ha'
  have h2 := (abs_im_le_norm a).trans ha'
  rw [hx] at h1
  rw [hy] at h2
  obtain ⟨i,hi⟩ := grid_surj (m := m) (a := x) (b := y) (by exact_mod_cast h1)
    (by exact_mod_cast h2)
  have hia : grid m i = a := hi.trans (Complex.ext hx.symm hy.symm)
  have hp : project v a = project v w + n*project v z := by
    rw [show a = w + ((n:ℝ):ℂ)*z by simp [a],project,mul_add,
      mul_left_comm (v:ℂ) _,Complex.add_re,Complex.mul_re ((n:ℝ):ℂ)]
    simp [project]
  refine ⟨i,?_⟩
  rw [hia,hp,← sub_sub]
  exact ha

end GaussianPins
