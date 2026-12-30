module

public import PriceCore
public import PriceReg
public import PriceAtoms

/-! Extending an exactly priced submonoid of reference objects. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

variable {M : Submonoid T} {w : M → ℝ}

/-- The price is specified on every element of a submonoid. -/
def Agrees (M : Submonoid T) (w : M → ℝ) (f : T → ℝ) : Prop :=
  ∀ x : M, f x = w x

theorem Agrees.closed : LimitClosed (Agrees M w) := by
  intro I l hl F f h ht x
  apply tendsto_nhds_unique (ht _)
  exact (tendsto_const_nhds (x := w x)).congr fun i => (h i x).symm

theorem AdditivePrice.stable {f : T → ℝ} (hf : AdditivePrice f) : Stable f := by
  intro x n
  induction n with
  | zero =>
    have e := hf 1 1
    rw [one_mul] at e
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, hf _ _, ih, Nat.cast_succ]
    ring

theorem Agrees.power {f : T → ℝ} (he : Agrees M w f) (hw : AdditivePrice w)
    (x : M) (n : ℕ) : f ((x : T) ^ n) = n * f x := by
  change f ↑(x ^ n) = n * f x
  rw [he, he, hw.stable x n]

theorem Gauge.extends_price {f : T → ℝ} (hf : Gauge S f) (hw : AdditivePrice w)
    (he : Agrees M w f) : ∃ g ≤ f, Price S g ∧ Agrees M w g := by
  obtain ⟨g, hle, ⟨hg, ha⟩, hmin⟩ :=
    minimal_gauge (P := Agrees M w) Agrees.closed hf he
  obtain ⟨p, hp, hs, hpg, hsEq⟩ := hg.regularize
  have hag : Agrees M w p := fun x => (hsEq x (ha.power hw x)).trans (ha x)
  have heq : g = p := le_antisymm (hmin ⟨hp, hag⟩ hpg) hpg
  have stable : Stable g := heq.symm ▸ hs
  have law (a : T) (e : ∀ x : M, ∀ n : ℕ, g (a ^ n * x) = g (a ^ n) + g x) :
      ∀ u, g (a * u) = g a + g u := by
    have b := shift_blocks hg stable a
    have agree : Agrees M w (Blocks.envelope (shift g a)) :=
      fun x => (shift_eq_of_full hg stable a x (e x)).trans (ha x)
    exact mul_of_shift_le hg stable (hmin ⟨b.gauge, agree⟩ (shift_le hg stable a))
  have base (a : M) (u : T) : g (a * u) = g a + g u := by
    refine law a ?_ u
    intro x n
    change g ↑(a ^ n * x) = g ↑(a ^ n) + g x
    rw [ha, ha, ha, hw _ _]
  refine ⟨g, hle, ⟨hg, ?_⟩, ha⟩
  intro a u
  refine law a ?_ u
  intro x n
  rw [mul_comm, base, add_comm]

theorem extend_atomRate {L : M → T → ℝ} {α : M → M → ℝ} (hw : AdditivePrice w)
    (ha : AtomicCover S M w) (hs : AtomSupport S M L)
    (hL : ∀ u v : M, L u v ≤ α u v)
    (hα : ∀ u v : M, 0 < α u v ∧ α u v ≤ 1)
    (hlip : ∀ u v : M, |w u - w v| ≤ atomRate α u v) :
    ∃ f, Price S f ∧ Agrees M w f := by
  obtain ⟨g, hg, he⟩ := exists_gauge_of_atomRate hw ha hs hL hα hlip
  obtain ⟨f, _, hf, eq⟩ := hg.extends_price hw he
  exact ⟨f, hf, eq⟩

end PhasePrices
