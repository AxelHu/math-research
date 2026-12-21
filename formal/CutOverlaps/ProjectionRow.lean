import CutOverlaps.ProjectionCost

/-! Keep the mark used to issue a quote separate from the sample
being scored. This makes the counterfactual tests well-defined even
when the sample is incompatible with that mark. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Packet
open Transfer

variable {E L K : Type*} [Fintype K] (p : Law E) (f : E → L)
    (Y : E → Space K) (θ : K → Fin 3) (t k : ℕ) (δ : ℝ) (v : L) (b : K → ℤ)

def priorRow := Kernel.sample p.mass {i | stripKey f Y θ t (p.value i) = (v,b)}

def rowBid := quote (priorRow p f Y θ t v b).mass
  (fun i => withinGrid θ t (Y (p.value ((priorRow p f Y θ t v b).value i)))) k δ

theorem bid_limit (hd : 0 ≤ δ) (z : Space K) :
    0 ≤ rowBid p f Y θ t k δ v b z ∧ rowBid p f Y θ t k δ v b z ≤ capScore K k δ :=
  score_range _ _ _ _ hd z

theorem bid_same {x y : Space K} (h : mesh (2^k) x = mesh (2^k) y) :
    rowBid p f Y θ t k δ v b x = rowBid p f Y θ t k δ v b y :=
  quote_same _ _ _ _ h

end CutOverlaps.Dictionary.Packet

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)

variable (j : Fin m) (v : RatioMark K) (t : ℕ) (x : Samples q)

def remPoint := withinGrid θ t (a.location s c q j x)

def offer := rowBid (q j) (a.mark s j) ((a.frames s c).field q x j)
  θ t k δ v (a.tag s c q θ j x t)

def bidAgainst := a.offer s c q θ k δ j v t x (a.remPoint s c q θ j t x)

def scored := a.bidAgainst s c q θ k δ j (a.marker s c q j x) t x

theorem bidAgainst_range (hd : 0 ≤ δ) :
    0 ≤ a.bidAgainst s c q θ k δ j v t x ∧ a.bidAgainst s c q θ k δ j v t x ≤ capScore K k δ :=
  bid_limit _ _ _ _ _ _ _ _ _ hd _

theorem offer_same {y : Samples q}
    (field : (a.frames s c).field q y j = (a.frames s c).field q x j)
    (tag : a.tag s c q θ j y t = a.tag s c q θ j x t) :
    a.offer s c q θ k δ j v t y = a.offer s c q θ k δ j v t x := by
  rw [offer,offer,field,tag]

theorem bidAgainst_same {y : Samples q}
    (field : (a.frames s c).field q y j = (a.frames s c).field q x j)
    (tag : a.tag s c q θ j y t = a.tag s c q θ j x t)
    (fine : a.tag s c q θ j y (t+k) = a.tag s c q θ j x (t+k)) :
    a.bidAgainst s c q θ k δ j v t y = a.bidAgainst s c q θ k δ j v t x := by
  rw [bidAgainst,bidAgainst,a.offer_same s c q θ k δ j v t x field tag]
  exact bid_same _ _ _ _ _ _ _ _ _ ((piece_same θ t _ _ k tag).mpr fine)

theorem scored_read {y : Samples q}
    (hy : y ∈ ((a.frames s c).history q θ t).atPoint x) :
    a.scored s c q θ k δ j t y =
      a.offer s c q θ k δ j (a.marker s c q j x) t x (a.remPoint s c q θ j t y) := by
  let w := a.frames s c
  have h := w.same q θ hy
  have e : w.field q y j = w.field q x j := by unfold Frames.field; rw [h]
  have b : a.tag s c q θ j y t = a.tag s c q θ j x t :=
    (Prod.mk.inj (congrFun (show w.test q θ t y = _ from hy) j)).2
  rw [scored,bidAgainst,show a.marker s c q j y = a.marker s c q j x from congrFun h j,
    a.offer_same s c q θ k δ j _ t x e b]

theorem scored_known {y : Samples q}
    (hy : y ∈ ((a.frames s c).history q θ (t+k)).atPoint x) :
    a.scored s c q θ k δ j t y = a.scored s c q θ k δ j t x := by
  let w := a.frames s c
  have h := w.same q θ hy
  have e : w.field q y j = w.field q x j := by unfold Frames.field; rw [h]
  have tag (l) (hz : y ∈ (w.history q θ l).atPoint x) :
      a.tag s c q θ j y l = a.tag s c q θ j x l :=
    (Prod.mk.inj (congrFun (show w.test q θ l y = _ from hz) j)).2
  rw [scored,scored,show a.marker s c q j y = a.marker s c q j x from congrFun h j]
  exact a.bidAgainst_same s c q θ k δ j _ t x e (tag t (w.earlier q θ (Nat.le_add_right _ _) x hy))
    (tag _ hy)

end CutOverlaps.Dictionary.Layout
