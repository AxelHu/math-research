module

public import PricePlane.Independent
public import PricePlane.Ratios

/-!
# Exterior programs for an arbitrary endpoint coupling

Every split in the tree and every independent interpolation at a leaf
uses explicit legal integer exterior degrees on the same power n. The
estimates include the two local norm losses on each route. The separate
cost for adding the resulting tensors is treated after this finite
certificate. The active dimensions are at least two. Segment lengths
may be zero.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real

variable {I : Type*} [DecidableEq I]

def Caps (D : I → ℝ) (T : Table I) : Prop := ∀ i x, |gap T i x| ≤ D i

theorem Caps.child {T : Table I} {D : I → ℝ} (h : Caps D T)
    {i : I} {c : ℝ} (hc : |c| ≤ D i) (b : Bool) :
    Caps D (Plane.child T i c b) := by
  intro j x
  by_cases he : j = i
  · subst j
    rw [gap_child]
    cases b
    · rw [ite_eq_right (by decide)]
      rcases min_choice (gap T i x) c with h'|h' <;> rw [h']
      · exact h i x
      · exact hc
    · rw [ite_eq_left rfl]
      rcases max_choice (gap T i x) c with h'|h' <;> rw [h']
      · exact h i x
      · exact hc
  · have h0 : BoundedGaps T 0 D := by simpa [BoundedGaps,Caps] using h
    simpa using h0.other he c b x

theorem Caps.blend {T : Table I} {D t : I → ℝ} (h : Caps D T)
    (ht : ∀ j, t j ∈ Set.Icc 0 1) (i : I) : Caps D (Plane.blend t i T) := by
  intro j x
  by_cases he : j = i
  · subst j
    have hp := (abs_nonneg _).trans (h i x)
    simpa [gap,Plane.blend] using hp
  · have heq : gap (Plane.blend t i T) j x =
        (1 - t i) * gap T j (Function.update x i false) +
          t i * gap T j (Function.update x i true) := by
      unfold gap Plane.blend
      simp only [Function.update_comm he]
      ring
    rw [heq]
    have hn := sub_nonneg.mpr (ht i).2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg (ht i).1]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h j _) hn)
      (mul_le_mul_of_nonneg_left (h j _) (ht i).1)).trans_eq (by ring)

structure Geometry (I : Type*) where
  d : I → ℕ
  l : I → ℝ
  size : ∀ i, 2 ≤ d i
  length : ∀ i, 0 ≤ l i

namespace Geometry

variable (G : Geometry I)

def cap (i : I) := G.l i * log (G.d i)
def fee (lam : ℝ) (i : I) := lam * log (G.d i)

def high (n : ℕ) (i : I) (k : ℕ) := G.l i * rise (G.d i ^ n) (k+1) / n
def low (n : ℕ) (i : I) (k : ℕ) := G.l i * -rise (G.d i ^ n) k / n

omit [DecidableEq I] in
theorem select {n : ℕ} (hn : 0 < n) (i : I) (c : ℝ) (hc : |c| ≤ G.cap i) :
    ∃ k, k+2 ≤ G.d i ^ n ∧ G.high n i k ≤ c ∧ G.low n i k ≤ -c := by
  rcases (G.length i).eq_or_lt with h|h
  · have he : c = 0 := by simpa [cap,← h] using hc
    have hp : 0 < G.d i := lt_of_lt_of_le (by decide) (G.size i)
    have hd : 2 ≤ G.d i ^ n := by
      refine (G.size i).trans ?_
      simpa using Nat.pow_le_pow_right hp (show 1 ≤ n from hn)
    exact ⟨0,hd,by simp [high,← h,he],by simp [low,← h,he]⟩
  obtain ⟨k,hk,_,hu,_,hl⟩ := scaled_layer (G.size i) hn h hc
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨k,hk,(div_le_iff₀ hp).mpr (by rwa [mul_comm c]),
    (div_le_iff₀ hp).mpr (by rwa [neg_mul,mul_comm c])⟩

/-- The two routes at an interior point. The endpoint prices are per
copy, after deducting the auxiliary EPR. -/
def interior (n : ℕ) (t : I → ℝ) (i : I) (k : ℕ) (T : Table I) (x : Corner I) :=
  max (T (Function.update x i true) + (1-t i) * G.high n i k)
      (T (Function.update x i false) + t i * G.low n i k)

theorem convex_step {n : ℕ} (hn : 0 < n) {t : I → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1)
    {T : Table I} (hc : Caps G.cap T) (i : I) (x : Corner I) :
    ∃ k, k+2 ≤ G.d i ^ n ∧ G.interior n t i k T x ≤ blend t i T x := by
  obtain ⟨k,hk,hu,hl⟩ := G.select hn i _ (hc i x)
  refine ⟨k,hk,max_le ?_ ?_⟩
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu
      (sub_nonneg.mpr (ht i).2))).trans_eq (by unfold blend gap; ring)
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl
      (ht i).1)).trans_eq (by unfold blend gap; ring)

/-- At a corner one endpoint estimate is unchanged and the other can
also be obtained by the route through the neighboring degree. -/
def routed (n : ℕ) (i : I) (k : ℕ) (b : Bool) (T : Table I) (x : Corner I) :=
  if x i = b then min (T x)
    (T (Function.update x i (!b)) + if b then G.low n i k else G.high n i k)
  else T x

theorem routed_le {n : ℕ} (hn : 0 < n) (T : Table I) {i : I} {c : ℝ} (hc : |c| ≤ G.cap i) :
    ∃ k, k+2 ≤ G.d i ^ n ∧ ∀ b, G.routed n i k b T ≤ child T i c b := by
  obtain ⟨k,hk,hu,hl⟩ := G.select hn i c hc
  refine ⟨k,hk,fun b x => ?_⟩
  unfold routed child
  split
  · apply min_le_min le_rfl
    apply add_le_add le_rfl
    split
    · exact hl
    · exact hu
  · exact le_rfl

end Geometry

end PhasePrices.Plane
