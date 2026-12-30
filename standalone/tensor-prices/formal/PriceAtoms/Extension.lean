module

public import PriceAtoms.Cost

/-!
# Extending an additive price from a submonoid

The logarithm of the atomic cost is the largest gauge bounded above by
the given prices on atoms. Separating supports guarantee that it attains
every one of these prices.
-/

@[expose] public section
namespace PhasePrices

open Real

noncomputable section

variable {T : Type*} [CommMonoid T]

def atomicGauge (S : Model T) (M : Submonoid T) (f : M → ℝ) (x : T) : ℝ :=
  log (atomicCost S M f x)

variable {S : Model T} {M : Submonoid T} {f : M → ℝ} {L : M → T → ℝ}

theorem atomicGauge_atom (ha : AtomicCover S M f) (hs : AtomSupport S M L)
    (hc : AtomComparison f L) (u : M) : atomicGauge S M f u = f u := by
  rw [atomicGauge,ha.atom hs hc,log_exp]

theorem atomicGauge_isGauge (hf : AdditivePrice f) (ha : AtomicCover S M f)
    (hs : AtomSupport S M L) (hc : AtomComparison f L) : Gauge S (atomicGauge S M f) := by
  have hp := ha.pos hf hs hc
  constructor
  · exact (atomicGauge_atom ha hs hc 1).trans (atom_price_unit hf)
  · intro x y
    unfold atomicGauge
    rw [← log_mul (hp x).ne' (hp y).ne']
    exact log_le_log (hp _) (ha.mul hf (hp y))
  · intro x y h
    exact log_le_log (hp y) (ha.mono h)
  · intro r x
    unfold atomicGauge
    rw [ha.scale,log_mul (exp_pos _).ne' (hp x).ne',log_exp]
  · intro x y z h
    simp only [atomicGauge,exp_log (hp _)]
    exact ha.tri h

/-- Main extension theorem. Both the cover and the support comparison
are explicit assumptions on the original model and submonoid. -/
theorem exists_atomicGauge (hf : AdditivePrice f) (ha : AtomicCover S M f)
    (hs : AtomSupport S M L) (hc : AtomComparison f L) :
    ∃ g : T → ℝ, Gauge S g ∧ ∀ u : M, g u = f u :=
  ⟨atomicGauge S M f,atomicGauge_isGauge hf ha hs hc,atomicGauge_atom ha hs hc⟩

theorem Cert.bounds_gauge {g : T → ℝ} {x : T} {a : ℝ} (h : Cert S M f x a)
    (hg : Gauge S g) (hu : ∀ u : M, g u ≤ f u) : exp (g x) ≤ a := by
  induction h with
  | atom u => exact exp_le_exp.mpr (hu u)
  | step he _ ih => exact (exp_le_exp.mpr (hg.mono he)).trans ih
  | scale r _ ih =>
    rw [hg.scale,exp_add]
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le
  | unscale r _ ih =>
    rw [hg.scale,exp_add] at ih
    rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm _ (exp r)]
    exact ih
  | sum he _ _ ih ik => exact (hg.tri he).trans (add_le_add ih ik)

/-- Maximality needs no separating supports if a comparison gauge is given. -/
theorem Gauge.le_atomicGauge {g : T → ℝ} (hg : Gauge S g)
    (ha : AtomicCover S M f) (hu : ∀ u : M, g u ≤ f u) :
    g ≤ atomicGauge S M f := by
  intro x
  have he : exp (g x) ≤ atomicCost S M f x :=
    ha.le_cost fun _ h => h.bounds_gauge hg hu
  exact (le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he

end
end PhasePrices
