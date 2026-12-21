import DependentRotations.WeakTwoImprove

/-!
# A first-order penalty cannot pay for a nonzero limiting residual
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {a b c g : ℕ → K} {s t : ℕ → ℝ}

def Barrier (H : Subgroup K) (d : K → K → ℝ) (a b u v x : K) (w : ℝ) : Prop :=
  ∀ p q : H, d (moves a b u v) x ≤
    d (moves a b (u*p.val) (v*q.val)) x + w * (d p.val 1 + d q.val 1)

theorem price {r s t l e d C : ℝ} (hr : 0 < r) (hs : 0 < s) (hl : 0 < l)
    (he : s*t = r) (hd : d ≤ t*C) (hh : r ≤ e + l*s*d) :
    1 ≤ e/r + l*C := by
  apply le_of_mul_le_mul_right _ hr
  rw [one_mul,add_mul,div_mul_cancel₀ _ hr.ne']
  apply hh.trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left hd (show 0 ≤ l*s by positivity)).trans
  rw [← he]
  exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E]

theorem no_barrier {u v : ℕ → K} {A B : Op} {r l : ℕ → ℝ}
    (hf : FixedPair (bracketPlane ρ H) A B) (hx : X ∈ bracketPlane ρ H)
    (ha : Small ρ a) (hb : Small ρ b) (hu : Small ρ u) (hv : Small ρ v)
    (hA : Velocity ρ s a A) (hB : Velocity ρ s b B)
    (ht : Tendsto t atTop (𝓝 0)) (ht' : ∀ i, 0 < t i)
    (hl : Tendsto l atTop (𝓝 0)) (hl' : ∀ i, 0 < l i)
    (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) (he : ∀ i, s i * t i = r i)
    (hg : Velocity ρ r (fun i => g i * (moves (a i) (b i) (u i) (v i))⁻¹) X)
    (hd : ∀ i, rotationDist ρ (moves (a i) (b i) (u i) (v i)) (g i) = r i)
    (hm : ∀ i, Barrier H (rotationDist ρ) (a i) (b i) (u i) (v i) (g i) (l i * s i)) :
    False := by
  obtain ⟨p,q,C,hp,hq⟩ := improve hf hx ha hb hu hv hA hB ht ht' hr he hg
  have hh := hq.add (hl.mul (tendsto_const_nhds (x := C)))
  rw [zero_mul,zero_add] at hh
  obtain ⟨i,hi⟩ := ((tendsto_order.mp hh).2 _ zero_lt_one).exists
  have hi' := hm i (p i) (q i)
  rw [hd i] at hi'
  exact hi.not_ge (price (hr i) (hs i) (hl' i) (he i) (hp i) hi')

end DependentRotations.Mixing.Two
