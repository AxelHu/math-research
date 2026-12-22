import CutOverlaps.PairScale
import CutOverlaps.PairResult

/-! Equal-length continuations of the stopped prefix. They may
be chosen to be constant words, each repeating one fixed letter. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {m n : ℕ}
    (s : Interval f) (q : SwapPair f)

include s in
theorem two_centers (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x) :
    ∃ i j : A, ∃ x y : ℝ, x ∈ segment ∧ y ∈ segment ∧ f i x = x ∧ f j y = y ∧ y ≠ x := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨x,hx,ix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (s.analytic i).continuousOn zero_le_one (s.forward i)
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ a, f a x = x from fun h => moves ⟨x,hx,h⟩)
  obtain ⟨y,hy,jy⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (s.analytic j).continuousOn zero_le_one (s.forward j)
  exact ⟨i,j,x,y,hx,hy,ix.eq,jy.eq,fun eq => hj (eq ▸ jy.eq)⟩

include s in
theorem SwapPair.approx (d : Distortion.Data f segment) (W : Word A m) (P : Word A n)
    {i : A} {c ξ : ℝ} (hc : c ∈ segment) (fixed : f i c = c)
    {l : ℕ} (small : q.hi * d.ρ ^ l ≤ ξ) :
    ∀ x ∈ segment, |q.signal W (product f P (product f (fun _ : Fin l => i) x)) -
      q.signal W (product f P c)| ≤ ξ * wordScale f P := by
  intro x hx
  rw [product_repeat]
  have inside := (s.forward i).iterate l hx
  have upper := (q.comparison s d W P inside hc).2
  have near := Swap.approaches d hc fixed hx l
  exact upper.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left near q.hi_pos.le).trans small) (wordScale_pos d P).le)

include s in
theorem SwapPair.separated [Fintype A]
    (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x) : q.Separated := by
  obtain ⟨d⟩ := s.word_data
  obtain ⟨i,j,x,y,hx,hy,ix,jy,ne⟩ := two_centers s moves
  have sep := dist_pos.mpr ne
  have pos := zero_lt_one.trans_le d.large
  refine ⟨q.lo / d.maximum * dist y x,q.hi * dist y x,
    mul_pos (div_pos q.lo_pos pos) sep,mul_pos q.hi_pos sep,?_⟩
  intro ξ hξ
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (div_pos hξ q.hi_pos) d.small.2
  have small := ((lt_div_iff₀' q.hi_pos).mp hl).le
  refine ⟨l,fun _ => i,fun _ => j,?_⟩
  intro m n W P
  have pair := q.comparison s d W P hy hx
  exact ⟨q.signal W (product f P x),q.signal W (product f P y),pair.1,pair.2,
    q.approx s d W P hx ix small,q.approx s d W P hy jy small⟩

include s in
theorem Interval.swap_pair_separated [Fintype A]
    (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x)
    (nc : ¬ Nonempty (Chart f)) : ∃ p : SwapPair f, p.Separated := by
  obtain ⟨p⟩ := s.swap_pair moves nc
  exact ⟨p,p.separated s moves⟩

end CutOverlaps.Line
