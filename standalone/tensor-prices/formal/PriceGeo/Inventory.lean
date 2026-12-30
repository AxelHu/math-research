module

public import PriceGeo.Balanced

/-! Extending balanced inequalities without a finite-dimensionality assumption. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Geometry

variable {G : Type*} [AddCommGroup G]


namespace Balanced
variable {E : Set (G × ℝ)}

def slopes (E : Set (G × ℝ)) (x : G) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ (n • x, (n : ℝ) * r) ∈ E}

theorem slope_of_mem {x : G} {r : ℝ} (h : (x,r) ∈ E) : r ∈ slopes E x :=
  ⟨1,Nat.one_pos,by simpa using h⟩

theorem slope_pair (h : Balanced E) {x : G} {u v : ℝ}
    (hu : u ∈ slopes E x) (hv : v ∈ slopes E (-x)) :
    -v ≤ u := by
  obtain ⟨m,hm,he⟩ := hu
  obtain ⟨n,hn,hf⟩ := hv
  have hj := h.join (h.replicate he n) (h.replicate hf m)
  rw [smul_smul,smul_smul,Nat.mul_comm m n,smul_neg,add_neg_cancel] at hj
  have hp : (0:ℝ) < (n:ℝ) * m := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [h.floor hj]

theorem slope_adjunction (hm : Maximal Balanced E) (x : G)
    (full : ∀ x, ∃ r : ℝ, (x,r) ∈ E) :
    ∃ r, (x,r) ∈ E ∧ (-x,-r) ∈ E := by
  let a := sInf (slopes E x)
  obtain ⟨u,hu⟩ := full x
  obtain ⟨v,hv⟩ := full (-x)
  have hn : (slopes E x).Nonempty := ⟨u,slope_of_mem hu⟩
  have hb : BddBelow (slopes E x) :=
    ⟨-v,fun _ h => hm.1.slope_pair h (slope_of_mem hv)⟩
  refine ⟨a,adjoin hm x a ?_, adjoin hm (-x) (-a) ?_⟩
  · intro n z hn' he
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
    have hz : z / n ∈ slopes E (-x) :=
      ⟨n,hn',by rwa [smul_neg,mul_div_cancel₀ _ hp.ne']⟩
    have hle : -(z/n) ≤ a := le_csInf hn fun _ h => hm.1.slope_pair h hz
    rw [← neg_div, div_le_iff₀ hp] at hle
    linarith
  · intro n z hn' he
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
    rw [smul_neg,neg_neg] at he
    have hz : z / n ∈ slopes E x := ⟨n,hn',by rwa [mul_div_cancel₀ _ hp.ne']⟩
    have hle : a ≤ z/n := csInf_le hb hz
    rw [le_div_iff₀ hp] at hle
    linarith

theorem ceiling (h : Balanced E) {x : G} {r t : ℝ}
    (hr : (-x,-r) ∈ E) (ht : (x,t) ∈ E) : r ≤ t := by
  have hj := h.join ht hr
  rw [add_neg_cancel] at hj
  linarith [h.floor hj]

/-- Every totally accessible balanced collection of inventory changes admits
an additive choice of prices satisfying all its inequalities. -/
theorem extend (h : Balanced E) (full : ∀ x, ∃ r : ℝ, (x,r) ∈ E) :
    ∃ p : G →+ ℝ, ∀ x r, (x,r) ∈ E → p x ≤ r := by
  obtain ⟨F,sub,hm⟩ := h.maximal
  have cover (x : G) : ∃ r, (x,r) ∈ F := by
    obtain ⟨r,hr⟩ := full x
    exact ⟨r,sub hr⟩
  choose p hp hneg using fun x => slope_adjunction hm x cover
  have ha (x y : G) : p (x+y) = p x + p y := by
    refine le_antisymm (hm.1.ceiling (hneg (x+y)) (hm.1.join (hp x) (hp y))) ?_
    apply hm.1.ceiling _ (hp (x+y))
    simpa only [neg_add] using hm.1.join (hneg x) (hneg y)
  exact ⟨AddMonoidHom.mk' p ha, fun x _ h' => hm.1.ceiling (hneg x) (sub h')⟩

end Balanced

end Geometry
end PhasePrices
