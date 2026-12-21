import CutOverlaps.InitialCost

/-! A one-sided conditional Shannon--McMillan bound. The final
finite observation may change with the horizon, provided it is
included in the moving histories after a sublinear delay. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {D Z : ℕ → Cells (Path A)} {m : ℕ → ℕ} {t r : ℝ}

theorem fine_history
    (inc : ∀ i j : ℕ, i ≤ j → (D j).refines (D i))
    (grows : ∀ i, (Grid.moved (D (i+1)) (i+1)).refines
      ((Grid.moved (D i) i).pair (nextLetter A i)))
    (sees : ∀ᶠ n in atTop, ∀ i < n, m n ≤ i →
      (Grid.moved (D i) i).refines (given (Z n) i))
    (short : Short m)
    (cost : ∀ i, r ≤ entropy p.law univ (words A 1) (D i)) (lt : t < r) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, n*t ≤ bill p (Z n) n x := by
  let ε := (r-t)/4
  have he : 0 < ε := by unfold ε; linarith only [lt]
  obtain ⟨N,f,C,mf,it,cap,mean,lower⟩ := (stable_floor p.law (words A 1) inc he).exists
  have below : t+2*ε < ∫ x, f x ∂p.law := by
    unfold ε at *
    linarith only [mean,cost N,lt]
  have erg := Drift.point_lower (p.ergodic (b := 1) one_ne_zero) mf it
    (fun x => (cap x).2) below
  let k := fun n => m n + N
  let total := fun n (x : Path A) => ∑ i ∈ Finset.range n, if i < k n then 0 else
    score p.law univ (nextLetter A i) (Grid.moved (D i) i) x
  have exp : ∀ᶠ n in atTop, Moment p.law (fun x => total n x - bill p (Z n) n x) (1^n) := by
    filter_upwards [sees] with n seen
    rw [one_pow]
    exact strong_history p (Z n) (R := fun i => Grid.moved (D i) i)
      (fun i _ => grows i) (fun i hi big => seen i hi (le_trans (Nat.le_add_right _ _) big))
  have gain := Moment.eventual zero_le_one
    (Real.one_lt_exp_iff.mpr (mul_pos he log_two_pos)) exp
  have bound := (short.plus N).charge (max 0 C) he
  filter_upwards [erg,gain,simultaneously p lower] with x hx hx' good
  filter_upwards [hx,hx',bound] with n drift market fee
  have block : Drift.total (shift 1) f n x ≤ total n x + n*ε := by
    rw [Drift.path_total]
    refine le_trans ?_ (add_le_add le_rfl fee)
    exact charge_initial (k n) n (le_max_left 0 C)
      (fun i => (cap _).2.trans (le_max_right _ _))
      (fun i hi => good i (le_trans (Nat.le_add_left _ _) hi))
  change total n x - bill p (Z n) n x ≤ n*ε at market
  linarith only [block,market,drift]

end CutOverlaps.Information
