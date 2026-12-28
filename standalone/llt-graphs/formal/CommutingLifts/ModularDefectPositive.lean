module
public import CommutingLifts.ModularDefectSeries

/-!
# A positive Hilbert defect from transverse factorizations on a fiber
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Polynomial

variable {K I : Type*} [Field K] [Fintype I] {d e h : I → ℕ}

def Positive (P : ℤ[X]) : Prop :=
  ∃ (N : ℕ) (w : ℕ → ℕ), P = (X-1)^2 * trunc w N

theorem two_series (a b : ℕ → ℕ) (N : ℕ) (ha : a 0 = 0) (hb : b 0 = 0)
    (hn : a N = b N) :
    (advance b N - trunc b N) - X * (advance a N - trunc a N) =
      (1-X) * (advance b N - trunc a N) := by
  have H := shift a N
  have G := shift b N
  rw [ha, hn] at H
  rw [hb] at G
  linear_combination H - G

theorem Step.identity (S : Step K d e) (T : Step K e h)
    (hd : Disjoint (LinearMap.range S.up) (LinearMap.range T.back))
    (hs : LinearMap.range S.up ⊔ LinearMap.range T.back = ⊤)
    {N : ℕ} (hi : ∀ i, d i < N) (hj : ∀ i, e i < N) (hl : ∀ i, h i < N) :
    (1+X)*weights e-X*weights d-weights h =
      (X-1)^2 * trunc (fun k => T.forward (k+1) - S.forward k) N := by
  have hn : S.forward N = T.forward N := by
    rw [S.stable T hd hs hi (fun i => (hj i).trans (Nat.lt_succ_self _))
      (fun i => (hl i).trans (Nat.lt_succ_self _))]
    unfold forward
    rw [window_all _ hj,window_all _ (fun i => (hj i).trans (Nat.lt_succ_self _))]
  have dt : trunc (fun k => T.forward (k+1) - S.forward k) N =
      advance T.forward N - trunc S.forward N := by
    unfold advance trunc
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [Nat.cast_sub (S.compare T hd k),sub_mul]
  rw [dt]
  calc
    _ = (weights e - weights h) - X * (weights d - weights e) := by ring
    _ = (1-X)*((advance T.forward N - trunc T.forward N) -
          X * (advance S.forward N - trunc S.forward N)) := by
        rw [T.weights_sub hj hl,S.weights_sub hi hj]
        ring
    _ = _ := by
        rw [two_series _ _ N S.start T.start hn]
        ring

theorem Step.positive (S : Step K d e) (T : Step K e h)
    (hd : Disjoint (LinearMap.range S.up) (LinearMap.range T.back))
    (hs : LinearMap.range S.up ⊔ LinearMap.range T.back = ⊤) :
    Positive ((1+X)*weights e-X*weights d-weights h) := by
  let N := (univ.sup d + univ.sup e + univ.sup h) + 1
  have hi (i : I) : d i < N := by
    have := le_sup (f := d) (mem_univ i)
    unfold N
    omega
  have hj (i : I) : e i < N := by
    have := le_sup (f := e) (mem_univ i)
    unfold N
    omega
  have hl (i : I) : h i < N := by
    have := le_sup (f := h) (mem_univ i)
    unfold N
    omega
  exact ⟨N,_,S.identity T hd hs hi hj hl⟩

end ModularDefect

end
end CommutingLifts
