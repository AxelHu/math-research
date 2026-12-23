import CutOverlaps.HistorySetsSplit

/-! Changing one letter of the long-block alphabet costs a fixed
factor. The fixed prefix can be empty, and the suffix has arbitrary
length including a short remainder. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}

structure Alternatives (F : OpenFamily Ω f) (K : Set ℂ) where
  q : Control F K
  d : ℕ
  pos : 0 < d
  long : q.N ≤ d
  choices : ∀ a ∈ level F d, ∃ b ∈ level F d, Apart K a b
  high : ∀ a ∈ level F d, scale K a ≤ 1
  r : ℝ
  positive : 0 < r
  small : r ≤ 1
  low : ∀ a ∈ level F d, ∀ x ∈ K, r ≤ slope a x

theorem Core.alternatives (c : Core F K) : Nonempty (Alternatives F K) := by
  obtain ⟨q⟩ := c.control
  obtain ⟨d,⟨_,_,one,bound⟩,sep,hn,pos⟩ := (c.contracting.and
    (c.disjoint_blocks.and ((eventually_ge_atTop q.N).and (eventually_gt_atTop 0)))).exists
  obtain ⟨r,hr,le,low⟩ := c.lower d
  exact ⟨q,d,pos,hn,sep,fun _ ha => (bound _ ha).trans one.le,r,hr,le,low⟩

namespace Alternatives
omit [Nonempty A]
variable (h : Alternatives F K)

def δ := h.r / h.q.C

theorem live : 0 < h.δ := div_pos h.positive h.q.pos

theorem bounded : h.δ ≤ 1 := (div_le_one h.q.pos).mpr (h.small.trans h.q.big)

theorem compare (c : Core F K) (ha : a ∈ level F m) (long : m = 0 ∨ h.q.N ≤ m)
    (hu : u ∈ level F h.d) (hv : v ∈ level F h.d) (hz : z ∈ level F n) :
    h.δ * scale K (a*u*z) ≤ scale K (a*v*z) := by
  have h₁ : u*z ∈ level F (h.d+n) := by rw [level_add]; exact Finset.mul_mem_mul hu hz
  have h₂ : v*z ∈ level F (h.d+n) := by rw [level_add]; exact Finset.mul_mem_mul hv hz
  have upper : scale K (u*z) ≤ scale K z :=
    (c.submult hu hz).trans (mul_le_of_le_one_left (c.pos hz).le (h.high _ hu))
  have bound : scale K a * scale K (v*z) ≤ h.q.C * scale K (a*(v*z)) := by
    rcases long with rfl | hm
    · simp only [level,pow_zero,Finset.mem_one] at ha
      rw [ha,c.unit,one_mul,one_mul]
      exact le_mul_of_one_le_left (c.pos h₂).le h.q.big
    exact h.q.quasi c hm ha h₂
  rw [mul_assoc,mul_assoc a v]
  apply le_of_mul_le_mul_left _ h.q.pos
  have base : h.q.C * h.δ = h.r := mul_div_cancel₀ _ h.q.pos.ne'
  rw [←mul_assoc,base]
  calc
    _ ≤ h.r * (scale K a * scale K z) := mul_le_mul_of_nonneg_left
      ((c.submult ha h₁).trans (mul_le_mul_of_nonneg_left upper (c.pos ha).le)) h.positive.le
    _ = scale K a * (h.r * scale K z) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (c.prepend hv hz (h.low _ hv)) (c.pos ha).le).trans bound

end Alternatives

end CutOverlaps.History.Sets
