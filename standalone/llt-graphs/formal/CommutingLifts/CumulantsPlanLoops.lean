module
public import CommutingLifts.CumulantsPlanKernel

/-!
# The missing shifts at a terminal cube and contraction accounting
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

namespace Plan
open Equiv Stock

variable (P : g.Plan s n) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (d : ℕ)

omit [Fintype T] in
theorem loops_tail {Q : g.Plan s (n+1)} (h : Q.Loops) (b : Bool) : (Q.tail b).Loops :=
  fun i => h i.succ

theorem delay (h : P.Loops) (x : Vertex n) :
    Delay (standard V) (P.atV x) (P.atV (final n)) (n - weight x) := by
  induction n with
  | zero =>
    cases x
    exact Delay.refl _ _
  | succ n ih =>
    cases x with
    | bit b x =>
      cases b
      · have hs := ih (P.tail true) (loops_tail h true) x
        have hb := Delay.from_loop (standard V) (P.rise (.head x)) (h 0)
        rw [weight,show n+1-weight x = 1+(n-weight x) by have := bound x; omega]
        exact Delay.trans _ hs hb
      · rw [weight,Nat.add_sub_add_right]
        exact ih (P.tail true) (loops_tail h true) x

variable (p : ℕ)
abbrev lastSpace := (P.atV (final n)).RSpace d K

def terminalEquiv (h : P.Loops) (i : Layer n p) :
    P.lastSpace K d ≃ₗ[K] (P.cube K (n-p+d)).V i.val :=
  ((P.delay h i.val).regrade K (d := n-p+d) (f := d) (by rw [i.property])).equiv.symm

theorem terminal_act (h : P.Loops) (σ : Perm V) (i : Layer n p) (v : P.lastSpace K d) :
    P.action K (n-p+d) σ i.val (P.terminalEquiv K d p h i v) =
      P.terminalEquiv K d p h i ((P.atV (final n)).rep d K σ v) := by
  let u := (P.delay h i.val).regrade K (d := n-p+d) (f := d) (by rw [i.property])
  apply u.equiv.injective
  change u.equiv ((P.atV i.val).onTop _ (act_nat K σ) (u.equiv.symm v)) =
    u.equiv (u.equiv.symm ((P.atV (final n)).onTop _ (act_nat K σ) v))
  rw [u.natural,u.equiv.apply_symm_apply,u.equiv.apply_symm_apply]

/-- A spanning forest is placed first in the edge order. Each step
uses two distinct current colors. The terminal plan has only loops. -/
inductive Contracts : {s n t m : ℕ} → g.Plan s n → g.Plan t m → Prop where
  | stop {s n : ℕ} {P : g.Plan s n} (h : P.Loops) : Contracts P P
  | step {s n t m : ℕ} {Q : g.Plan (s+1) (n+1)} {Z : g.Plan t m}
      (H : Fusion (Q.c Q.first.val.1) (Q.c Q.first.val.2))
      (tail : Contracts (Q.shrink H) Z) : Contracts Q Z

omit [Fintype T] in
theorem accounting {t m : ℕ} {Z : g.Plan t m} (h : P.Contracts Z) :
    t ≤ s ∧ m ≤ n ∧ s + m = t + n ∧ Z.Loops := by
  induction h with
  | stop h => exact ⟨le_rfl,le_rfl,rfl,h⟩
  | step H _ ih => exact ⟨by omega, by omega, by omega, ih.2.2.2⟩

end Plan
end Grid

end Cumulants

end
end CommutingLifts
