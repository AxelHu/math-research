import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalPinRowSelection
variable {A E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
def selected (U:Submodule ℝ E) (R:ℕ→A→E) (a:ℕ→A) : ℕ→Submodule ℝ E
  | 0 => U
  | n+1 => selected U R a n ⊔ Submodule.span ℝ {R n (a n)}
omit [FiniteDimensional ℝ E] in
theorem congr {U:Submodule ℝ E} {R:ℕ→A→E} {a b:ℕ→A} (n:ℕ) (h:∀ i<n,a i=b i) :
    selected U R a n=selected U R b n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [selected,selected,ih (fun i hi=>h i (by omega)),h n (by omega)]
/-- Pick genuine values of each independent row on its prescribed patch.
The seed may already contain a row and its pin derivative; this gives
the independent completion used for the motion test as well as the rank test.
No independence or a common maximal point is postulated. -/
theorem select [Nonempty A] (U W:Submodule ℝ E) (R:ℕ→A→E) (D:ℕ→Set A) (n:ℕ)
    (ne:∀ i<n,(D i).Nonempty)
    (span:∀ i<n,W≤Submodule.span ℝ {f | ∃ z∈D i,∃ w∈D i,f=R i z-R i w}):
    ∃ a:ℕ→A,(∀ i<n,a i∈D i) ∧
      min (Module.finrank ℝ W) (Module.finrank ℝ U+n) ≤ Module.finrank ℝ (selected U R a n) := by
  classical
  induction n with
  | zero=>exact ⟨fun _=>Classical.arbitrary A,by simp,by simpa only [selected,Nat.add_zero] using min_le_right (Module.finrank ℝ W) (Module.finrank ℝ U)⟩
  | succ n ih=>
    obtain ⟨a,ha,hr⟩:=ih (fun i hi=>ne i (by omega)) (fun i hi=>span i (by omega))
    let S:=selected U R a n
    have pick : ∃ x∈D n,Module.finrank ℝ S<Module.finrank ℝ W → R n x∉S:=by
      by_cases h:Module.finrank ℝ S<Module.finrank ℝ W
      · by_contra! hno
        have hs:W≤S:=(span n (by omega)).trans (Submodule.span_le.mpr (by
          rintro _ ⟨z,hz,w,hw,rfl⟩
          exact S.sub_mem (hno z hz).2 (hno w hw).2))
        exact h.not_ge (Submodule.finrank_mono hs)
      · obtain ⟨x,hx⟩:=ne n (by omega);exact ⟨x,hx,fun h'=>False.elim (h h')⟩
    obtain ⟨x,hx,hpick⟩:=pick
    let b:=Function.update a n x
    have he (i:ℕ) (hi:i<n):b i=a i:=Function.update_of_ne (by omega) ..
    have eq:selected U R b n=S:=congr n he
    have step:selected U R b (n+1)=S⊔Submodule.span ℝ {R n x}:=by
      rw [selected,eq];simp [b]
    have hle:S≤selected U R b (n+1):=step ▸ le_sup_left
    refine ⟨b,?_,?_⟩
    · intro i hi;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [he _ lt];exact ha i lt
      · simpa [b] using hx
    · by_cases lt:Module.finrank ℝ S<Module.finrank ℝ W
      · have hs:S<selected U R b (n+1):=lt_of_le_of_ne hle (by
          intro eq'
          apply hpick lt
          rw [eq',step]
          exact (le_sup_right : Submodule.span ℝ {R n x}≤S⊔Submodule.span ℝ {R n x})
            (Submodule.subset_span (mem_singleton _)))
        have hlt:=Submodule.finrank_lt_finrank_of_lt hs
        change min _ _ ≤ Module.finrank ℝ S at hr
        omega
      · have hle':=Submodule.finrank_mono hle
        omega
#print axioms select
end ConditionalPowers.OriginalPinRowSelection
