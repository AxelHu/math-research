import CutOverlaps.HistoryComplexGrouping

/-! Every two consecutive block lengths contain a length with a
nonreal periodic multiplier. The witness is the original word
iterated as many times as the block length, grouped into blocks. -/
noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts (Word)
open TestGeometry (product)

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A} {L n : ℕ}

theorem nonreal_consecutive {z : ℂ} (ne : z.im ≠ 0) (n : ℕ) :
    (z^n).im ≠ 0 ∨ (z^(n+1)).im ≠ 0 := by
  by_cases h : (z^n).im = 0
  · have nz : z ≠ 0 := fun eq => ne (by simp [eq])
    have nonzero : (z^n).re ≠ 0 := fun eq =>
      (pow_ne_zero n nz) (Complex.ext eq h)
    right
    rw [pow_succ,Complex.mul_im,h,zero_mul,add_zero]
    exact mul_ne_zero nonzero ne
  exact Or.inl h

theorem blocked_multiplier [Nonempty A] (family : OpenFamily Δ φ) (ne : w ≠ [])
    (ho : o ∈ Δ) (fix : RealMultipliers.word φ w o = o)
    (test : ((deriv (RealMultipliers.word φ w) o)^L).im ≠ 0) :
    ¬ AllReal Δ (product φ : Word A L → ℂ → ℂ) := by
  obtain ⟨v,len,eq⟩ := group_iterate φ w L
  have nv : v ≠ [] := fun h => ne (List.length_eq_zero_iff.mp (by rw [← len,h]; rfl))
  intro real
  have reading := real v nv o ho
  rw [eq,((family.hol w o ho).differentiableAt.hasDerivAt.iterate o fix L).deriv] at reading
  exact test (reading (iterate_fixed fix L))

theorem blocked_nonreal [Nonempty A] (family : OpenFamily Δ φ)
    (nr : ¬ AllReal Δ φ) (n : ℕ) :
    ∃ L, n ≤ L ∧ L ≤ n+1 ∧ ¬ AllReal Δ (product φ : Word A L → ℂ → ℂ) := by
  unfold AllReal at nr
  push Not at nr
  obtain ⟨w,ne,o,ho,fix,test⟩ := nr
  rcases nonreal_consecutive test n with diff | diff
  · exact ⟨n,le_rfl,by omega,blocked_multiplier family ne ho fix diff⟩
  exact ⟨n+1,by omega,le_rfl,blocked_multiplier family ne ho fix diff⟩

end CutOverlaps.History
