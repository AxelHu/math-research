import CutOverlaps.Exceptions

/-! Costs on an arbitrary finite list of strict refinements. At a
given refinement the number of targets, discarded set, ambiguity
sets and residual word exception may all change. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A ι : Type*} [MeasurableSpace A]

structure Level (A : Type*) [MeasurableSpace A] where
  k : ℕ
  pos : 0 < k
  discard : Set (Path A)
  ambiguous : ℕ → Set (Path A)
  rare : Set (Path A)
  md : MeasurableSet discard
  me : ∀ i < k, MeasurableSet (ambiguous i)
  mr : MeasurableSet rare

namespace Level

variable (r : Level A) (p : Process A)

def loss (s : ℕ) (u : Path A → ℝ) :=
  charge p s r.k r.discard r.ambiguous u

def weight (s : ℕ) := rate s r.k r.discard r.ambiguous

def extra (s : ℕ) (G : Set (Path A)) :=
  rate s r.k r.rare (residual s G r.ambiguous)

def covered (n s : ℕ) (U V : Set (Path A)) : Prop :=
  r.discard ⊆ U ∪ (shift (spanLength n s r.k) ⁻¹' V) ∪ r.rare

def small (s : ℕ) (G : Set (Path A)) (d : ℝ) : Prop :=
  ∀ i < r.k, p.law.real r.rare + p.law.real (residual s G r.ambiguous i) ≤ d

theorem centered_loss (s : ℕ) {u : Path A → ℝ} (hu : Integrable u p.law) :
    r.loss p s u = ∫ x, r.weight s x * u x ∂p.law :=
  centered p s r.md r.me hu

theorem extra_nonneg (s : ℕ) (G : Set (Path A)) (x : Path A) :
    0 ≤ r.extra s G x := (rate_bounds (s := s) (k := r.k) (D := r.rare)
      (E := residual s G r.ambiguous) x).1

theorem extra_integrable (s : ℕ) {G : Set (Path A)} (hG : MeasurableSet G) :
    Integrable (r.extra s G) p.law :=
  rate_integrable p s r.mr (residual_measurable s hG r.me)

theorem extra_mean {s : ℕ} {G : Set (Path A)} (hG : MeasurableSet G)
    {d : ℝ} (hd : 0 ≤ d) (h : r.small p s G d) :
    (∫ x, r.extra s G x ∂p.law) ≤ d :=
  rate_mean p s r.mr (residual_measurable s hG r.me) hd h

end Level

def spill (V : Path A → ℝ) (L : ℝ) (x : Path A) :=
  if L < V x then V x else 0

variable {n s : ℕ} {U W : Set (Path A)} {a L : ℝ}
    {t : Finset ι} {r : ι → Level A} {u : ι → Path A → ℝ}

theorem ledger_point (ha : 0 < a) (hL : 0 ≤ L)
    (cover : ∀ i ∈ t, (r i).covered n s U W) (G : Set (Path A))
    {V : Path A → ℝ} (x : Path A) (pos : ∀ i ∈ t, 0 ≤ u i x)
    (total : ∑ i ∈ t, u i x ≤ V x) :
    (∑ i ∈ t, (r i).weight s x * u i x) ≤
      L * ((common n s U W a x + bit Gᶜ x) + ∑ i ∈ t, (r i).extra s G x) +
        2 * spill V L x := by
  let c := common n s U W a x + bit Gᶜ x
  let e := ∑ i ∈ t, (r i).extra s G x
  have hc : 0 ≤ c := add_nonneg (common_nonneg _ _ _ _ ha.le _) (bit_nonneg _ _)
  have he : 0 ≤ e := Finset.sum_nonneg fun i _ => (r i).extra_nonneg s G x
  by_cases b : L < V x
  · rw [spill,if_pos b]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hL (add_nonneg hc he)))
    calc
      _ ≤ ∑ i ∈ t, 2 * u i x := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (rate_bounds (s := s) (k := (r i).k)
          (D := (r i).discard) (E := (r i).ambiguous) x).2 (pos i hi)
      _ ≤ _ := by rw [←Finset.mul_sum]; gcongr
  · rw [spill,if_neg b,mul_zero,add_zero]
    have v := total.trans (le_of_not_gt b)
    have base : ∀ i ∈ t, (r i).weight s x ≤ c + e := by
      intro i hi
      have h := split_rate (r i).pos ha (cover i hi) G (r i).ambiguous x
      have j : (r i).extra s G x ≤ e :=
        Finset.single_le_sum (f := fun j => (r j).extra s G x)
          (fun j _ => (r j).extra_nonneg _ _ _) hi
      exact h.trans (add_le_add le_rfl j)
    calc
      _ ≤ ∑ i ∈ t, (c+e) * u i x := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (base i hi) (pos i hi)
      _ = (∑ i ∈ t, u i x) * (c+e) := by rw [←Finset.mul_sum,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right v (add_nonneg hc he)

end CutOverlaps
