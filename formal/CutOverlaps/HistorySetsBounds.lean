import CutOverlaps.HistorySetsScale

/-! Lower and upper exponential bounds on the original levels.
The uniform factor in the upper bound disappears after blocking. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] {F : OpenFamily Ω f}

namespace Core
variable (c : Core F K)
include c

theorem lower (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a ∈ level F m, ∀ x ∈ K, r ≤ slope a x := by
  have h (s : Finset (Function.End Ω)) (sub : s ⊆ level F m) :
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a ∈ s, ∀ x ∈ K, r ≤ slope a x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨r,hr,le,other⟩ := ih ((Finset.subset_insert _ _).trans sub)
      have ha := sub (Finset.mem_insert_self a s)
      obtain ⟨x,hx,low⟩ := c.compact.exists_isMinOn c.live (c.continuous ha)
      refine ⟨min r (slope a x),lt_min hr (c.positive ha hx),(min_le_left _ _).trans le,?_⟩
      intro b hb y hy
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (min_le_right _ _).trans (low hy)
      exact (min_le_left _ _).trans (other b hb y hy)
  exact h _ (Finset.Subset.refl _)

theorem exponential_lower :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ n, ∀ a ∈ level F n, r^n ≤ scale K a := by
  obtain ⟨r,hr,le,bound⟩ := c.lower 1
  refine ⟨r,hr,le,?_⟩
  intro n
  induction n with
  | zero =>
    intro a ha
    simp only [level,pow_zero,Finset.mem_one] at ha
    rw [ha,c.unit,pow_zero]
  | succ n ih =>
    intro a ha
    rw [Nat.add_comm,level_add] at ha
    obtain ⟨b,hb,g,hg,rfl⟩ := Finset.mem_mul.mp ha
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih g hg) hr.le).trans
      (c.prepend hb hg (bound b hb))

theorem exponential_upper :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n, ∀ a ∈ level F n, scale K a ≤ C*q^n := by
  obtain ⟨q,hq,q1,_,high⟩ := open_decay F
  obtain ⟨C,hC,bd⟩ := high _ c.sub c.compact
  refine ⟨C,q,hC,hq,q1,?_⟩
  intro n a ha
  apply c.scale_le ha
  obtain ⟨w,rfl,rfl⟩ := (mem_level F).mp ha
  intro x hx
  have eq : act (read F w) =ᶠ[𝓝 x] RealMultipliers.word f w :=
    mem_of_superset (F.op.mem_nhds (c.sub hx)) fun _ h => read_word F w h
  rw [slope,eq.deriv_eq]
  exact bd w x hx

theorem contracting :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a ∈ level F n, scale K a ≤ r := by
  obtain ⟨C,q,hC,hq,q1,high⟩ := c.exponential_upper
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le q1).const_mul C
  rw [mul_zero] at small
  filter_upwards [small.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact ⟨_,mul_pos hC (pow_pos hq n),hn,high n⟩

end Core

end CutOverlaps.History.Sets
