import CutOverlaps.HistorySetsReplace

/-! The sum of derivative weights divided by any single weight.
Induction over replacement sites only requires left cancellation
and the uniform one-site comparison. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}

namespace Alternatives
omit [Nonempty A]
variable (h : Alternatives F K)

theorem branch (c : Core F K) (hs : 0 ≤ s) (k : ℕ) (hn : k*h.d ≤ n)
    (ha : a ∈ level F m) (long : m = 0 ∨ h.q.N ≤ m) (hb : b ∈ level F n) :
    (1+h.δ^s)^k * scale K (a*b)^s ≤ mass F K s a n := by
  induction k generalizing a b m n with
  | zero =>
    rw [pow_zero,one_mul]
    exact singleton_mass hb K s a
  | succ k ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show h.d ≤ n by omega)
    rw [level_add] at hb
    obtain ⟨u,hu,z,hz,rfl⟩ := Finset.mem_mul.mp hb
    obtain ⟨v,hv,sep⟩ := h.choices _ hu
    have head (u : Function.End Ω) (hu : u ∈ level F h.d) : a*u ∈ level F (m+h.d) := by
      rw [level_add]
      exact Finset.mul_mem_mul ha hu
    have next : m+h.d = 0 ∨ h.q.N ≤ m+h.d := Or.inr (h.long.trans (Nat.le_add_left _ _))
    have step := add_le_add (ih (n := l) (by omega) (head u hu) next hz)
      (ih (n := l) (by omega) (head v hv) next hz)
    refine le_trans ?_ (step.trans (split_mass c hu hv sep s a l))
    have comp := Real.rpow_le_rpow (mul_nonneg h.live.le (scale_nonneg _ _))
      (h.compare c ha long hu hv hz) hs
    rw [Real.mul_rpow h.live.le (scale_nonneg _ _)] at comp
    have nonneg := Real.rpow_nonneg h.live.le s
    rw [pow_succ,←mul_assoc a u,←mul_add]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul,one_mul]
    exact add_le_add_right comp _

theorem spread (c : Core F K) (hs : 0 ≤ s) (ha : a ∈ level F n) :
    (1+h.δ^s)^(n/h.d) * scale K a ^ s ≤ Z K F s n := by
  have bound := h.branch c hs (n/h.d) (Nat.div_mul_le_self n h.d)
    (one_mem F) (Or.inl rfl) ha
  simpa only [mass,one_mul,Z,part] using bound

end Alternatives

theorem Core.spread (c : Core F K) :
    ∃ d : ℕ, 0 < d ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ s : ℝ, 0 ≤ s → ∀ n, ∀ a ∈ level F n,
        (1+δ^s)^(n/d) * scale K a ^ s ≤ Z K F s n := by
  obtain ⟨h⟩ := c.alternatives
  exact ⟨h.d,h.pos,h.δ,h.live,h.bounded,fun _ hs _ _ ha => h.spread c hs ha⟩

end CutOverlaps.History.Sets
