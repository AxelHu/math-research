import ReflectedPins.Glue

/-! The two reflection comparisons and continuous charging on the full support. -/

noncomputable section
open Set Filter
open scoped Classical

namespace ReflectedPins


def rate (p q : ℝ) := 2*q-p

def Z (p : ℝ) (X : ℝ → ℝ) (u : ℝ) := p*u-X (2*u)

def adjusted (p c : ℝ) (X M : ℝ → ℝ) (u : ℝ) := Z p X u-c*M u

/-- The triangular inequalities are extracted from finite reflected rows
later. In particular no monotonicity of the adjusted function is assumed. -/
structure Reflection (p q : ℝ) (X A M : ℝ → ℝ) : Prop where
  count : Counter M
  spatial_zero : X 0 = 0
  incoming_zero : A 0 = 0
  spatial : ContinuousOn X clock
  unused : MonotoneOn (fun x => A x-X x) clock
  incoming : ∀ x ∈ clock, q*x ≤ A x
  triangle : ∀ u ∈ active M, ∀ x ∈ Icc 0 u, A x+X (2*u)-X (2*u-x) ≤ p*x

namespace Reflection

variable {p q u v : ℝ} {X A M : ℝ → ℝ} (R : Reflection p q X A M)
include R

theorem whole (hu : u ∈ active M) : A u-X u ≤ Z p X u := by
  have h := R.triangle u hu u ⟨hu.1.1,le_rfl⟩
  rw [show 2*u-u = u by ring] at h
  unfold Z
  linarith only [h]

theorem nonneg (hu : u ∈ active M) : 0 ≤ Z p X u := by
  have h := R.unused ⟨le_rfl,zero_le_one⟩ hu.1 hu.1.1
  dsimp only at h
  rw [R.incoming_zero,R.spatial_zero,sub_zero] at h
  exact h.trans (R.whole hu)

theorem near (hu : u ∈ active M) (hvu : v ≤ u) (h : u ≤ 2*v) :
    Z p X v+rate p q*(u-v) ≤ Z p X u := by
  have hx : 2*(u-v) ∈ Icc 0 u := ⟨by linarith only [hvu],by linarith only [h]⟩
  have he := R.triangle u hu _ hx
  rw [show 2*u-2*(u-v) = 2*v by ring] at he
  unfold Z rate
  linarith only [he,R.incoming _ ⟨hx.1,hx.2.trans hu.1.2⟩]

theorem far (hu : u ∈ active M) (hv : 0 ≤ v) (h : 2*v ≤ u) :
    Z p X v+rate p q*v ≤ Z p X u := by
  have he : 2*v ∈ clock := ⟨by linarith only [hv],h.trans hu.1.2⟩
  have hh := R.unused he hu.1 h
  dsimp only at hh
  unfold Z rate
  apply le_trans _ (R.whole hu)
  linarith only [R.incoming _ he,hh]

theorem mono (hq : 0 ≤ rate p q) :
    MonotoneOn (adjusted p (rate p q) X M) (active M) := by
  have h : ContinuousOn (adjusted p (rate p q) X M) (active M) := by
    have h₂ : MapsTo (fun x => 2*x) (active M) clock := by
      intro x hx
      exact ⟨by linarith only [hx.1.1],by linarith only [R.count.half hx]⟩
    have hs : active M ⊆ clock := fun _ hx => hx.1
    exact ((continuousOn_id.const_mul p).sub
      (R.spatial.comp (continuousOn_id.const_mul 2) h₂)).sub
      ((R.count.cont.mono hs).const_mul _)
  apply glue (active_closed _) (fun _ hx => hx.1.1) h
  · intro a ha b hb hab h'
    unfold adjusted
    linarith only [R.near hb hab h',mul_le_mul_of_nonneg_left
      (R.count.unit a ha.1 b hb.1 hab) hq]
  · intro a ha b hb hab empty
    have he := R.count.gap ha.1 hb.1 (by linarith only [ha.1.1,hab]) empty
    unfold adjusted
    rw [he]
    linarith only [R.far hb ha.1.1 hab,mul_nonneg hq ha.1.1]

theorem charge (hq : 0 ≤ rate p q) (hu : u ∈ active M) :
    rate p q*M u ≤ Z p X u := by
  obtain ⟨a,ha⟩ := (active_compact M).exists_isLeast ⟨u,hu⟩
  have hh := R.mono hq ha.1 hu (ha.2 hu)
  unfold adjusted at hh
  rw [R.count.start ha,mul_zero] at hh
  linarith only [R.nonneg ha.1,hh]

end Reflection

end ReflectedPins
