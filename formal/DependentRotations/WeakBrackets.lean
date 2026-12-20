import DependentRotations.WeakPerturb

/-!
# Correcting with a product of short, small commutators

The local decomposition is a property of the ambient distance and subgroup.
The quality and size of the factors are measured using the actual residual.
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K α : Type*} [Group K] [DecidableEq α] {H : Subgroup K}
  {v : α → K} {d : K → K → ℝ} {b m q : ℕ} {A δ η : ℝ}

def bracketProduct (l : List (H × H)) : K :=
  (l.map fun p => ⁅p.1.val,p.2.val⁆).prod

def smallFactors (d : K → K → ℝ) (l : List (H × H)) (r : ℝ) : Prop :=
  ∀ p ∈ l, d p.1 1 ≤ r ∧ d p.2 1 ≤ r

def LocalBrackets (H : Subgroup K) (d : K → K → ℝ) (q : ℕ) (A η : ℝ) : Prop :=
  ∀ x : H, d x 1 ≤ η → ∃ l : List (H × H), l.length ≤ q ∧
    smallFactors d l (A * Real.sqrt (d x 1)) ∧
    d (bracketProduct l) x ≤ A * d x 1 * Real.sqrt (d x 1)

theorem LocalBrackets.at_scale (hc : LocalBrackets H d q A η)
    (hd : BracketDistance d) (hA : 0 ≤ A) (hδ : δ ≤ η) (x : H) (hx : d x 1 ≤ δ) :
    ∃ l : List (H × H), l.length ≤ q ∧ smallFactors d l (A * Real.sqrt δ) ∧
      d (bracketProduct l) x ≤ A * δ * Real.sqrt δ := by
  obtain ⟨l,hl,hs,he⟩ := hc x (hx.trans hδ)
  have hr := Real.sqrt_le_sqrt hx
  have hb := mul_le_mul_of_nonneg_left hr hA
  refine ⟨l,hl,fun p hp => ⟨(hs p hp).1.trans hb,(hs p hp).2.trans hb⟩,he.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hx hA) hr (Real.sqrt_nonneg _)
    (mul_nonneg hA ((hd.nonneg _ _).trans hx))

theorem InitialNet.brackets (hn : InitialNet H v d b m δ) (hd : BracketDistance d)
    (hp : 0 < δ) (hu : δ ≤ 1) (l : List (H × H)) (hs : smallFactors d l (A * Real.sqrt δ)) :
    ∃ z : H, FixedProduct H v b (l.length * (4*m)) z.val ∧
      d z (bracketProduct l) ≤ l.length * ((4*A+2)*δ*Real.sqrt δ) := by
  induction l with
  | nil =>
    refine ⟨1,by simpa using fixed_one H v b,?_⟩
    simp only [Subgroup.coe_one,bracketProduct,List.map_nil,List.prod_nil,hd.diag,
      List.length_nil,Nat.cast_zero,zero_mul,le_refl]
  | cons p l ih =>
    obtain ⟨z,hz,he⟩ := ih (fun w hw => hs w (List.mem_cons_of_mem _ hw))
    obtain ⟨hx,hy⟩ := hs p List.mem_cons_self
    obtain ⟨x,hx',hX⟩ := hn p.1
    obtain ⟨y,hy',hY⟩ := hn p.2
    have hc := hd.perturb hp hu hx hy hx'.le hy'.le
    refine ⟨⁅x,y⁆ * z, ?_, ?_⟩
    · rw [List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]
      exact (hX.commutator hY).mul hz
    · change d (⁅x.val,y.val⁆ * z.val) (⁅p.1.val,p.2.val⁆ * bracketProduct l) ≤ _
      apply (hd.mul_le _ _ _ _).trans
      apply (add_le_add hc he).trans
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)

end DependentRotations.Mixing
