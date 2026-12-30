import PrimeObstruction.Ray

/-! # From alternating forms vanishing on translation graphs to a transverse identity -/

namespace PrimeObstruction

open Finset
variable {p : ℕ} [Fact p.Prime]

abbrev Bracket (p : ℕ) [Fact p.Prime] := RowValues p →ₗ[ZMod p] RowValues p →ₗ[ZMod p] ZMod p
abbrev Pairing (p : ℕ) [Fact p.Prime] := Values p →ₗ[ZMod p] Values p →ₗ[ZMod p] ZMod p

def diagonal (v : Values p) : RowValues p := (v,v)
def opposite (v : Values p) : RowValues p := (-v,v)

def mixed (A : Bracket p) : Pairing p where
  toFun u := {
    toFun := fun v => A (diagonal u) (opposite v)
    map_add' := by
      intro v t
      have e : opposite (v+t) = opposite v + opposite t := by
        ext <;> simp [opposite, add_comm]
      rw [e, map_add]
    map_smul' := by
      intro c v
      have e : opposite (c • v) = c • opposite v := by
        ext <;> simp [opposite]
      rw [e, map_smul]
      rfl }
  map_add' := by
    intro v t
    have e : diagonal (v+t) = diagonal v + diagonal t := rfl
    ext
    simp [e]
  map_smul' := by
    intro c v
    have e : diagonal (c • v) = c • diagonal v := rfl
    ext
    simp [e]

def TransverseGraphs (A : Bracket p) (w : Point p) : Prop :=
  ∀ (z : ZMod p) (u v : Values p), A (u, shift (z • w) u) (v, shift (z • w) v) = 0

def Skew (A : Bracket p) : Prop := ∀ u v, A u v = -A v u

lemma twist_pair (hp : 2 < p) (A : Bracket p) (w : Point p)
    (hsk : Skew A) (hgl : TransverseGraphs A w) (u v : Values p) (z : ZMod p) :
    mixed A u (twist (z • w) v) = mixed A v (twist (z • w) u) := by
  let h := twist (z • w)
  have hm (f : Values p) : shift ((-z) • w) (f + h f) = f - h f := by
    change shift ((-z) • w) (f + twist (z • w) f) = f - twist (z • w) f
    rw [← twist_graph hp]
    funext x
    simp [shift, neg_smul, add_assoc]
  have e₁ : A (diagonal u + opposite (h u)) (diagonal v + opposite (h v)) = 0 := by
    have e := hgl z (u-h u) (v-h v)
    have hp' (f : Values p) : shift (z • w) (f - h f) = f + h f :=
      twist_graph hp _ _
    rw [hp', hp'] at e
    simpa [diagonal, opposite, sub_eq_add_neg] using e
  have e₂ : A (diagonal u - opposite (h u)) (diagonal v - opposite (h v)) = 0 := by
    have e := hgl (-z) (u+h u) (v+h v)
    rw [hm, hm] at e
    simpa [diagonal, opposite, sub_eq_add_neg] using e
  change A (diagonal u) (opposite (h v)) = A (diagonal v) (opposite (h u))
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
    hsk (opposite (h u)) (diagonal v)] at e₁ e₂
  apply mul_left_cancel₀ (two_ne hp)
  linear_combination e₁ - e₂

lemma transverse_pair (hp : 2 < p) (A : Bracket p) (w : Point p)
    (hsk : Skew A) (hgl : TransverseGraphs A w) (u v : Values p) :
    mixed A u (rayD w v) = mixed A v (rayD w u) := by
  apply neg_injective
  rw [← map_neg, ← map_neg, ← twist_sum hp, ← twist_sum hp]
  simp only [map_smul, map_sum, twist_pair hp A w hsk hgl u v]

end PrimeObstruction
