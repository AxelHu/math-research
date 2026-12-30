module
public import CommutingLifts.FusionCartierEliminate
public import CommutingLifts.FusionCartierLaurent

/-!
# Encoding every pivot with prescribed support by an integral system
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {ι τ : Type*} [Fintype ι] (K : Type) [Field K]

def equations (A : τ → ι → ℤ) : Submodule K (ι → K) where
  carrier := {f | ∀ t, ∑ i, (A t i : K) * f i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg t
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hf t, hg t, add_zero]
  smul_mem' := by
    intro c f hf t
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hf t, mul_zero]

variable [LinearOrder ι]

def augmented (A : τ → ι → ℤ) (a : ι) (s : Finset ι) : τ ⊕ Option ι → ι → ℤ
  | .inl t => A t
  | .inr none => fun i => if a = i then 1 else 0
  | .inr (some j) =>
      fun i => if (j ∉ s ∨ a < j) then (if j = i then 1 else 0) else 0

def unitRow (τ ι : Type*) : τ ⊕ Option ι → ℤ
  | .inr none => 1
  | _ => 0

def occurs (S : Submodule K (ι → K)) (a : ι) (s : Finset ι) : Prop :=
  ∃ f ∈ S, Pivot a f ∧ ∀ i, f i ≠ 0 → i ∈ s

theorem occurs_iff_rhs (A : τ → ι → ℤ) (a : ι) (s : Finset ι) :
    occurs K (equations K A) a s ↔
      rhs K univ (augmented A a s) (unitRow τ ι) := by
  constructor
  · rintro ⟨f,hf,hp,hs⟩
    refine ⟨f, ?_⟩
    rintro (t | (_ | j))
    · simpa [augmented,unitRow] using hf t
    · simp [augmented, unitRow, ite_mul, hp.1]
    · by_cases h : j ∉ s ∨ a < j
      · have hz : f j = 0 := by
          rcases h with h | h
          · exact of_not_not fun hn => h (hs j hn)
          exact hp.2 j h
        simp [augmented, unitRow, h, ite_mul, hz]
      simp [augmented, unitRow, h]
  · rintro ⟨f, hf⟩
    have hzero (j : ι) (h : j ∉ s ∨ a < j) : f j = 0 := by
      simpa [augmented, unitRow, h, ite_mul] using hf (.inr (some j))
    refine ⟨f, ?_, ?_, ?_⟩
    · intro t
      simpa [augmented,unitRow] using hf (.inl t)
    · refine ⟨?_, fun j hj => hzero j (.inr hj)⟩
      simpa [augmented, unitRow, ite_mul] using hf (.inr none)
    · exact fun j hj => of_not_not fun hn => hj (hzero j (.inl hn))

/-- The integer produced by elimination works simultaneously for all pivots
and all support masks, including the empty mask. -/
theorem common_exception (A : τ → ι → ℤ) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ C : ι → Finset ι → Prop, ∀ (F : Type) [Field F], (n : F) ≠ 0 →
      ∀ a s, occurs F (equations F A) a s ↔ C a s := by
  choose N hN C hC using fun (a : ι) (s : Finset ι) =>
    uniform_rhs univ (augmented A a s) (unitRow τ ι)
  refine ⟨∏ a, ∏ s, N a s, ?_, C, ?_⟩
  · exact prod_ne_zero_iff.mpr fun a _ => prod_ne_zero_iff.mpr fun s _ => hN a s
  intro F _ h a s
  simp only [Int.cast_prod] at h
  rw [occurs_iff_rhs]
  exact hC a s F (prod_ne_zero_iff.mp (prod_ne_zero_iff.mp h a (mem_univ _)) s (mem_univ _))

end FusionCartier

end
end CommutingLifts
