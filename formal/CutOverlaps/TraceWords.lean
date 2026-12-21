import CutOverlaps.RealSlice

/-! Exact interval products agree if and only if the lifted
products agree on the whole connected complex core. We also
identify the derivatives of every finite composition. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift
open Components

variable {A : Type*} {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ}

theorem Trace.words (h : Trace f g I) (inv : ∀ a, MapsTo (f a) I I)
    (n : ℕ) (w : Path A) {x : ℝ} (hx : x ∈ I) :
    composeMaps g n w x = Complex.ofReal (composeMaps f n w x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [composeMaps,composeMaps,Function.comp_apply,Function.comp_apply,
      h.eq (w n) x hx,ih (inv (w n) hx)]

variable [MeasurableSpace A] {r : Realized f I Unit} {q : Realized g J Unit}

structure Aligned (r : Realized f I Unit) (q : Realized g J Unit) : Prop where
  trace : Trace f g I
  forward : ∀ a, MapsTo (f a) I I
  nontrivial : (interior I).Nonempty
  inside : line I ⊆ q.core
  connected : IsPreconnected q.core
  analytic : ∀ a, AnalyticOnNhd ℂ (g a) q.core

namespace Aligned

variable (h : Aligned r q)
include h

theorem mem {x : ℝ} (hx : x ∈ I) : (x:ℂ) ∈ q.core :=
  h.inside ⟨x,hx,rfl⟩

theorem derivative (n : ℕ) (w : Path A) {x : ℝ} (hx : x ∈ I) :
    deriv (composeMaps g n w) (x:ℂ) = Complex.ofReal (deriv (composeMaps f n w) x) := by
  induction n generalizing w with
  | zero => simp [composeMaps]
  | succ n ih =>
    rw [q.system.derivative_first _ _ (q.system.sub (h.mem hx)),
      r.system.derivative_first _ _ (r.system.sub (r.contains hx)),
      h.trace.words h.forward _ _ hx,
      h.trace.slope _ _ (compose_invariant h.forward _ _ hx),ih,Complex.ofReal_mul]

theorem same (n : ℕ) (w v : Path A) :
    multiply q.system.inner n w = multiply q.system.inner n v ↔
      EqOn (composeMaps f n w) (composeMaps f n v) I := by
  rw [q.system.same]
  constructor
  · intro eq x hx
    have e := eq (h.mem hx)
    rw [h.trace.words h.forward _ _ hx,h.trace.words h.forward _ _ hx] at e
    exact Complex.ofReal_injective e
  intro eq
  obtain ⟨x,hx⟩ := h.nontrivial
  refine (q.system.analytic_words h.analytic n w).eqOn_of_preconnected_of_frequently_eq
    (q.system.analytic_words h.analytic n v) h.connected (h.mem (interior_subset hx)) (often ?_)
  have near : ∀ᶠ y in 𝓝 x, y ∈ I := mem_interior_iff_mem_nhds.mp hx
  filter_upwards [near] with y hy
  rw [h.trace.words h.forward _ _ hy,h.trace.words h.forward _ _ hy,eq hy]

variable [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem labels : productLabel q.system.inner = originalLabel f I := by
  rw [←r.label]
  funext n
  apply Cells.ext
  intro w
  ext v
  rw [product_eq,product_eq,h.same,r.same]

theorem rate (p : Process A) : rateOf q.system.inner p = rateOf r.system.inner p := by
  refine tendsto_nhds_unique ?_ (r.rate p)
  rw [←h.labels]
  exact rate_limit _ _

end Aligned
end CutOverlaps.Lift
