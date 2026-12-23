import CutOverlaps.PlaceSelectComplexSeries

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {t c d e : ℂ}

theorem shifts (large : 1 < ‖t‖) (nr : t.im ≠ 0) (c d e : ℂ) :
    ∀ p ∈ noise t c d e, t ≠ p.1 := by
  have diff (z : ℂ) (h : ‖t‖ ≠ ‖z‖) : t ≠ z := fun l => h (congrArg norm l)
  have u := inv_lt_one_of_one_lt₀ large
  have r : ‖t‖⁻¹^2 < 1 := pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) u (by decide)
  have l := lt_self_pow₀ large (by decide : 1 < 2)
  intro p hp
  simp only [noise,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact diff _ (by rw [norm_one]; exact large.ne')
  · exact diff _ (by rw [norm_inv]; exact (u.trans large).ne')
  · exact diff _ (by rw [norm_pow]; exact l.ne)
  · exact diff _ (by rw [norm_pow,norm_inv]; exact (r.trans large).ne')
  · exact fun eq => nr (Complex.conj_eq_iff_im.mp eq.symm)
  · exact diff _ (by rw [Complex.norm_conj,norm_inv]; exact (u.trans large).ne')
  · exact diff _ (by rw [Complex.norm_conj,norm_pow]; exact l.ne)
  exact diff _ (by rw [Complex.norm_conj,norm_pow,norm_inv]; exact (r.trans large).ne')

theorem nine (large : 1 < ‖t‖) (nr : t.im ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (e : ℂ) : ∃ k < 9, (wave t c d e k ^ 2).im ≠ 0 := by
  have nt := norm_pos_iff.mp (zero_lt_one.trans large)
  have nz := mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) nc) nd
  obtain ⟨k,small,test⟩ := leader _ nz (shifts large nr c d e)
  refine ⟨k,Nat.lt_succ_of_le small,fun bad => test ?_⟩
  rw [← read_noise nt, Complex.conj_eq_iff_im.mpr bad, sub_self]

theorem block (large : 1 < ‖t‖) (nr : t.im ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (e : ℂ) (m : ℕ) : ∃ k < 9, (wave t c d e (m+k) ^ 2).im ≠ 0 := by
  have nt := norm_pos_iff.mp (zero_lt_one.trans large)
  obtain ⟨k,s,h⟩ := nine large nr nc (mul_ne_zero nd (pow_ne_zero m nt)) (e*t⁻¹^m)
  exact ⟨k,s,by simpa only [wave,pow_add,mul_assoc] using h⟩

end Twist

end CutOverlaps.PlaceSelect
