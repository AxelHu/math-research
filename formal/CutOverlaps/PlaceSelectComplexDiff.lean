import CutOverlaps.PlaceSelectBasic

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

/-- Remove geometric sequences one at a time. Repeated nuisance
frequencies are allowed. -/
def mix : List (ℂ × ℂ) → ℕ → ℂ
  | [], _ => 0
  | (b,c) :: l, n => c*b^n + mix l n

def kill (a : ℂ) (l : List (ℂ × ℂ)) : List (ℂ × ℂ) :=
  l.map fun p => (p.1, p.2*(p.1-a))

theorem eliminate (a : ℂ) (l : List (ℂ × ℂ)) (n : ℕ) :
    mix (kill a l) n = mix l (n+1) - a * mix l n := by
  induction l with
  | nil => simp [mix,kill]
  | cons p l ih =>
    rcases p with ⟨b,c⟩
    rw [show kill a ((b,c)::l) = (b,c*(b-a))::kill a l by simp [kill]]
    rw [mix,mix,mix,ih,pow_succ]
    ring

theorem leader {t d : ℂ} (l : List (ℂ × ℂ)) (nz : d ≠ 0) (distinct : ∀ p ∈ l, t ≠ p.1) :
    ∃ k : ℕ, k ≤ l.length ∧ d*t^k + mix l k ≠ 0 := by
  cases l with
  | nil => exact ⟨0,le_rfl,by simpa [mix] using nz⟩
  | cons p l =>
    rcases p with ⟨a,b⟩
    have ne := distinct (a,b) List.mem_cons_self
    have ok : ∀ p ∈ kill a l, t ≠ p.1 := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact distinct q (List.mem_cons_of_mem _ hq)
    obtain ⟨k,bound,good⟩ := leader (t:=t) (kill a l) (d:=d*(t-a)) (mul_ne_zero nz (sub_ne_zero.mpr ne)) ok
    simp [kill] at bound
    by_contra! h
    rw [List.length_cons] at h
    have v := h k (by omega)
    have w := h (k+1) (by omega)
    rw [mix] at v w
    rw [pow_succ,pow_succ] at w
    apply good
    rw [eliminate]
    linear_combination w - a*v
termination_by l.length
decreasing_by simp [kill]; subst_vars; simp

end Twist

end CutOverlaps.PlaceSelect
