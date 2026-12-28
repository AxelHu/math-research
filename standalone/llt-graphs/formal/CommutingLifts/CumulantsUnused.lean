module
public import CommutingLifts.CumulantsStable

/-!
# Absent colors cancel even when represented by empty diagrams
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace ChainWeight
open Restrictions Finset
open scoped Classical
attribute [local instance] partType
variable {s : ℕ} {M : Type*} [AddCommGroup M]

theorem zero_meet (η : Part s) (he : η ≠ ⊤) (w : Part s → M)
    (hw : ∀ π, w (π ⊓ η) = w π) :
    ∑ π, Series.mu π • w π = 0 := by
  trans ∑ τ, fiber η τ • w τ
  · simp only [fiber,sum_smul,sum_filter]
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun π _ => ?_
    simp [hw,factorial,Series.mu]
  · exact sum_eq_zero fun τ _ => by rw [weisner η τ he,zero_smul]

theorem split_ne_top (h : 0 < s) (i : Clr s) :
    Setoid.ker (fun j : Clr s => j = i) ≠ ⊤ := by
  have hc : ∃ j : Clr s, j ≠ i := by
    cases i with
    | none => exact ⟨some ⟨0,h⟩,by simp⟩
    | some _ => exact ⟨none,by simp⟩
  obtain ⟨j,hj⟩ := hc
  intro he
  have ht : Setoid.ker (fun x : Clr s => x = i) j i := by rw [he]; trivial
  exact hj (Eq.mpr (show (j = i) = (i = i) from ht) rfl)

end ChainWeight

namespace Grid.Setting
open ColorTable Restrictions Finset Stock Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType
variable {T V C : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s n : ℕ}
    (D : g.Setting s)

theorem missing (hs : 0 < s) (i : Clr s) (hi : ∀ v : V, D.c (g.tag v) ≠ i)
    (n : ℕ) : D.cumulant n = 0 := by
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Alternant.nonzero s))
  rw [← D.normalization,D.raw_eq,mul_zero,enumerate]
  refine sum_eq_zero fun u _ => ?_
  suffices h : D.weighted u = 0 by rw [h,map_zero]
  apply ChainWeight.zero_meet _ (ChainWeight.split_ne_top hs i)
  intro π
  suffices he : D.total (π ⊓ Setoid.ker (fun j : Clr s => j = i)) u =
      D.total π u by unfold value; rw [he]
  refine sum_congr rfl fun t _ => ?_
  by_cases e : g.attacks u t = 0
  · simp only [e,Nat.zero_sub,ite_self]
  obtain ⟨⟨x,y⟩,hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero e)
  have he : (D.c t.val.1 = i) = (D.c t.val.2 = i) := by
    have ha : g.original t x y := (mem_filter.mp hy).2.1
    rcases ha with ⟨a,b,_⟩|⟨b,a,_⟩ <;> rw [← a,← b] <;> simp [hi]
  simp only [Setoid.inf_iff_and,Setoid.ker_def,he,and_true]

end Grid.Setting

end Cumulants

end
end CommutingLifts
