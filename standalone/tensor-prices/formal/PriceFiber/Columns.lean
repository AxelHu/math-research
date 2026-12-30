module

public import PriceFiber.Span

/-! Passing from rays to colored letters, then to several argument slots. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {I R V : Type*} [AddCommMonoid I] [CommRing R] [AddCommGroup V]
variable {m n r : ℕ}


namespace Products

variable (A : Products R V I)

def columns (m : ℕ) : Products R (Fin m → V) (Fin m → I) where
  degree :=
    { toFun := fun i => ∑ j, A.degree (i j)
      map_zero' := by simp
      map_add' := by intros; simp [sum_add_distrib] }
  holds i z := ∃ u : Fin m → Table R V, z = box u ∧ ∀ j, A.holds (i j) (u j)
  empty := ⟨1,box_one.symm,fun _ => A.empty⟩
  mul := by
    rintro i j _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    exact ⟨u*v,box_mul.symm,fun k => A.mul (hu k) (hv k)⟩

theorem single (c : Fin m) {x : Table R V} (h : x ∈ A.span n) :
    push R (slot V c) x ∈ (A.columns m).span n := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul z _ _ h => rw [push_scale]; exact Submodule.smul_mem _ z h
  | mem x h =>
    obtain ⟨i,hi,ha⟩ := h
    refine (A.columns m).mem_span (i:=Pi.single c i) ⟨here c x,(here_box c x).symm,?_⟩ ?_
    · intro k
      by_cases hk : k = c
      · simpa [hk,here] using ha
      · simpa [here,hk] using A.empty
    · change n ≤ ∑ j, A.degree ((Pi.single c i : Fin m → I) j)
      exact hi.trans (by simpa using single_le_sum (f := fun j => A.degree
        ((Pi.single c i : Fin m → I) j)) (fun _ _ => Nat.zero_le _) (mem_univ c))

theorem all_columns (h : ∀ v, step R v ∈ A.span 1)
    (v : Fin m → V) : step R v ∈ (A.columns m).span 1 := by
  have ht : ∀ s : Finset (Fin m),
      step R (∑ i ∈ s, Pi.single i (v i)) ∈ (A.columns m).span 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [step]
    | insert i s hi ih =>
      have hu := A.single i (h (v i))
      rw [push_step] at hu
      have add (x y : Fin m → V) :
          step R (x+y) = step R x + step R y + step R x * step R y := by
        simp only [step,pt_sum]
        ring
      rw [sum_insert hi,add]
      exact add_mem (add_mem hu ih) ((A.columns m).times_one hu ih)
  simpa only [Finset.univ_sum_single v] using ht univ

end Products

end PhasePrices.Fiber
