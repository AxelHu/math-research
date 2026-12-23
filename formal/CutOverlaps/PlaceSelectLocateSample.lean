import CutOverlaps.PlaceSelectLocateTune

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ
variable {c : Atlas I V} {X Y : Type*} [Fintype X] [Nonempty X]
    {p w o T N G u : ℕ} {s : ℝ}

namespace Budget
variable {d} (h : Budget d c C n p e v o T N)
    (g : Gaps n s t w) (card : (Fintype.card X:ℝ) ≤ (2:ℝ)^p)
include h g

omit h in
theorem stop : n*n ≤ depth t := by
  have start := g.start.trans ((Scale.resolution_mono g.order).trans (depth_ge t))
  exact_mod_cast start

theorem rates (card : (Fintype.card X:ℝ) ≤ (2:ℝ)^p) :
    Rates c v (depth t) (depth s+p+1) (2*depth t) (period e*mesh X (depth t))
      (period (depth s+p+1)) := by
  have a := h.cap
  have b := stop g
  exact Locate.rates ((Jet.anti h.small).trans h.fixed.margin) card
    (depth_mono g.order) (by omega) (gap g (by omega) h.cost)

variable [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

theorem sample {p₀ : ℕ} (eq : p = p₀*n)
    (card : (Fintype.card X:ℝ) ≤ (2:ℝ)^p) (lim : ⌈t⌉₊ ≤ G*n)
    (U : X → List A) (H : Y → List A)
    (short : ∀ y, attr φ (H y) ≤ period (v+(G+1)*n))
    (power : Power ν (fun y => run (H y) 0) v (period ((3*p₀+G+1)*n))) :
    ∃ bad : Set Y, ν.real bad ≤ 1/(Fintype.card X:ℝ) ∧ ∀ y ∉ bad,
      ∀ C, 2 ≤ C → ∀ i m, Pair φ I (U i) (U m) (H y) (depth t) C
        (period e*mesh X (depth t)) (period (depth s+p+1)) := by
  subst p
  exact Locate.sample d (h.rates g card) U H
    (fun y => h.fixed.fits lim (short y)) (period_pos _).le power (h.fixed.paid lim card)

omit [Nonempty X] in
theorem ready (high : 2*d.data.maximum ≤ C)
    (card : (Fintype.card X:ℝ) ≤ (2:ℝ)^p) (U : X → List A) (H : List A)
    {S : Set X} {x₀ : X} (hx : x₀ ∈ S) (step : k ≤ n) (early : n+e+(T+N) ≤ u)
    (speed : ∀ x ∈ S, period e ≤ attr φ (join U H x))
    (near : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ I, dist (run (U x) z) (run (U y) z) ≤ k*period u)
    (pairs : ∀ x y, Pair φ I (U x) (U y) H (depth t) C
      (period e*mesh X (depth t)) (period (depth s+p+1))) :
    Ready d U H S x₀ C (period (depth s+p+1)) (error w o) (T+N) (depth t) N e := by
  have cap := h.cap
  have pc : 0 ≤ C := by linarith only [d.data.large,high]
  refine ⟨high,(Jet.anti h.time).trans h.fixed.small,hx,speed,?_,pairs,
    Locate.price pc card h.fixed.cap (by have := g.stop; omega)⟩
  exact fun x hx y hy z hz => (near x hx y hy z hz).trans (narrow step early)

end Budget
end Locate

end CutOverlaps.History.Sets
