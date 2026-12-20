import DelayedFibres.Conditioned
import Mathlib.Tactic.Abel

/-! Entropy of the difference of conditionally independent copies.
All arguments are made on finite probability spaces. -/
noncomputable section
namespace DelayedFibres

open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω)
variable (k : Ω → K) (f : Ω → X) (g : Ω → Y)

/-- A quantity recoverable from either observation is paid for by their mutual information. -/
theorem common_information
    (hf : ∀ x y, 0 < μ.p x → 0 < μ.p y → f x = f y → k x = k y)
    (hg : ∀ x y, 0 < μ.p x → 0 < μ.p y → g x = g y → k x = k y) :
    μ.H k ≤ μ.H f + μ.H g - μ.H (finer f g) := by
  have h₁ := CE_condition μ k f g
  have h₂ : μ.H (finer k f) = μ.H f :=
    H_equiv _ fun x y hx hy =>
      ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (hf x y hx hy h) h⟩
  have h₃ : μ.H (finer k g) = μ.H g :=
    H_equiv _ fun x y hx hy =>
      ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (hg x y hx hy h) h⟩
  have h₄ : μ.H (finer f g) ≤ μ.H (finer (finer k f) g) := by
    apply μ.H_mono
    intro x y h
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2
  unfold CE at h₁
  linarith

/-- A function of two samples on the same level set, read on both sides. -/
theorem anchored_reading {D : Type*} (δ : Ω × Ω → D)
    (determined : ∀ x y, f x = f y → g x = g y → k x = k y)
    (left : ∀ x y : Ω × Ω, k x.1 = k x.2 → k y.1 = k y.2 →
      twice f x = twice f y → δ x = δ y)
    (right : ∀ x y : Ω × Ω, twice g x = twice g y → δ x = δ y) :
    CE (resample μ k) (fun t => k t.1) δ ≤
      μ.H k + 2 * (μ.H f + μ.H g - μ.H (finer f g)) := by
  have hi := common_information (resample μ k) δ (twice f) (twice g)
    (fun x y hx hy => left x y (same_key _ _ hx) (same_key _ _ hy))
    (fun x y _ _ => right x y)
  have ht : (resample μ k).H (finer (twice f) (twice g)) =
      (resample μ k).H (twice (finer f g)) := by
    apply Law.H_congr
    intro x y
    simp [finer, twice, and_assoc, and_left_comm]
  have hk : μ.H (finer k (finer f g)) = μ.H (finer f g) := by
    apply Law.H_congr
    intro x y
    exact ⟨fun h => (Prod.mk.inj h).2, fun h =>
      Prod.ext (determined _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2) h⟩
  have hc := twice_lower μ k (finer f g)
  rw [CE, hk] at hc
  exact (CE_le _ _ _).trans (by
    linarith only [hi, ht, hc, twice_upper μ k f, twice_upper μ k g])

variable {G D : Type*} [AddCommGroup G] [AddCommGroup D]
variable (a : D →+ G) (u : Ω → G) (v : Ω → D)

def anchor (x : Ω) := u x + a (v x)

def difference (p : Ω × Ω) := v p.1 - v p.2

omit [Fintype Ω] in
lemma same_anchor (t : Ω × Ω) (h : anchor a u v t.1 = anchor a u v t.2) :
    a (difference v t) = u t.2 - u t.1 := by
  unfold anchor at h
  rw [difference, map_sub, sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using h

/-- Conditioning on the sum of two dependent observations. The loss is twice their
mutual information. The additive map can be the identity or multiplication by two. -/
theorem anchor_difference (ha : Function.Injective a) :
    CE (resample μ (anchor a u v)) (fun t => anchor a u v t.1) (difference v) ≤
      μ.H (anchor a u v) + 2 * (μ.H u + μ.H v - μ.H (finer u v)) := by
  apply anchored_reading μ (anchor a u v) u v (difference v)
  · intro x y hu hv
    rw [anchor, anchor, hu, hv]
  · intro x y hx hy hxy
    apply ha
    rw [same_anchor _ _ _ x hx, same_anchor _ _ _ y hy,
      (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]
  · intro x y h
    rw [difference, difference, (Prod.mk.inj h).1, (Prod.mk.inj h).2]

theorem conditional_anchor (ha : Function.Injective a) :
    mean μ (fun x => CE (resample (post μ k x) (anchor a u v))
      (fun t => anchor a u v t.1) (difference v)) ≤
      CE μ k (anchor a u v) + 2 * (CE μ k u + CE μ k v - CE μ k (finer u v)) := by
  simp_rw [CE_eq μ k]
  rw [← mean_add, ← mean_sub, ← mean_left, ← mean_add]
  exact mean_mono _ fun x => anchor_difference (post μ k x) a u v ha

end DelayedFibres
