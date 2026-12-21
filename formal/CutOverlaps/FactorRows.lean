import CutOverlaps.FactorAverage

/-! Read the deterministic panel at a word and at its
translated mask. The estimated law is the original
posterior translation law, before adding the factors. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Lags

variable {A E G L : Type*} [Nonempty A] [Fintype A] [AddCommMonoid E]
    {g : Gauge E} {b t : ℕ} {f : A → AddMonoid.End E} {c : A → E}
    {ε C : ℝ} (u : Panel g (dictionary f c b t) (t*b) ε C)

def rows : Profile A (t*b) where
  weight w := (u.mask (factors f b t w)).weight
  nn w := (u.mask (factors f b t w)).nn
  one w := (u.mask (factors f b t w)).one
  total w := (u.mask (factors f b t w)).total

def cost (w : Word A (t*b)) (T : Finset ℤ) :=
  ∑ h ∈ T, (rows u).weight w h

theorem bounded (w : Word A (t*b)) :
    ∃ B, ∀ T, ‖cost u w T‖ ≤ B := by
  refine ⟨((t*b:ℕ):ℝ),fun T => ?_⟩
  have nn : 0 ≤ cost u w T := sum_nonneg fun _ _ => (rows u).nn _ _
  rw [Real.norm_eq_abs,abs_of_nonneg nn]
  exact (rows u).total w T

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype G]
    [PseudoMetricSpace E] {p : Process A}

theorem prior (a : Grids g G L) (hp : p.Positive) (pos : 0 ≤ C)
    (q : Law (Word A (t*b))) (ok : g.valid (projected f c b t q)) (T : Finset ℤ) :
    (projected f c b t q).information ≤ q.mean (bill p f b t) +
      (ε*((t*b:ℕ):ℝ) + C*(2*g.tail (projected f c b t q) T +
        q.mean (fun w => cost u w T))) := by
  let σ (i) := factors f b t (q.value i)
  have le := u.priced a pos ok (supports f c b t q) T (code p f b t)
    (code_supported p f b t hp q.value)
    (kraft p f b t (fun i : Split.Tags σ => i.val) Subtype.val_injective)
  exact le

end CutOverlaps.Dictionary.Affine
