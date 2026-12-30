module

public import OrderedTranslation.Leading

@[expose] public section

/-!
# Modeling a layer coefficient in a group of functions

The multiplier e is the intended monomial evaluated in natural
representatives. Normality is automatic since the image of the
coefficient in the corresponding quotient is central.
-/

namespace OrderedPhases.Calculus

open scoped commutatorElement

variable {G I : Type*} [Group G]

def Models (r : ℕ) (U : Subgroup (I → G)) (e : I → ℕ) : Subgroup G where
  carrier := {x | x ∈ lowerCentralSeries G r ∧ ∃ F ∈ U, ∀ t,
    trunc G (r+1) (F t) = trunc G (r+1) (x ^ e t)}
  one_mem' := ⟨Subgroup.one_mem _,1,U.one_mem,by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,F,hF,hf⟩ ⟨hy,K,hK,hk⟩
    refine ⟨Subgroup.mul_mem _ hx hy, F*K, U.mul_mem hF hK, fun t => ?_⟩
    rw [Pi.mul_apply,map_mul,hf,hk,map_pow,map_pow,map_pow,map_mul,
      (trunc_commute _ hx y).mul_pow]
  inv_mem' := by
    rintro x ⟨hx,F,hF,hf⟩
    refine ⟨Subgroup.inv_mem _ hx, F⁻¹, U.inv_mem hF, fun t => ?_⟩
    rw [Pi.inv_apply,map_inv,hf,inv_pow,map_inv]

instance normal_models (r : ℕ) (U : Subgroup (I → G)) (e : I → ℕ) :
    (Models r U e).Normal := by
  constructor
  rintro x ⟨hx,F,hF,hf⟩ y
  refine ⟨(inferInstance : (lowerCentralSeries G r).Normal).conj_mem _ hx _,F,hF,fun t => ?_⟩
  rw [hf,map_pow,map_pow,map_mul,map_mul,map_inv,(trunc_commute _ hx y).symm.mul_inv_cancel]

variable {r : ℕ} {U V W : Subgroup (I → G)} {e f : I → ℕ}

theorem models_step (h : ⁅U,V⁆ ≤ W) :
    ⁅Models 0 U e, Models r V f⁆ ≤ Models (r+1) W (e*f) := by
  apply Subgroup.commutator_le.mpr
  rintro x ⟨_,F,hF,hf⟩ y ⟨hy,K,hK,hk⟩
  refine ⟨bracket_deep _ hy, ⁅F,K⁆, h (Subgroup.commutator_mem_commutator hF hK),
    fun t => ?_⟩
  exact (leading_congr (Subgroup.pow_mem _ hy _) (hf t) (hk t)).trans
    (leading_powers x hy (e t) (f t))

/-- A version of coordinate access with an exponent depending on the
input. Its derived part follows from the cyclic extension argument. -/
def Reach (N : Subgroup G) (r : ℕ) (U : Subgroup (I → G)) (e : I → ℕ) :=
  let B := lowerCentralSeries G r ⊓ N
  B ≤ Models r U e ∧ B ⊓ ⁅N,N⁆ ≤ Models r ⁅U,U⁆ e

theorem reach_step {N : Subgroup G} [N.Normal] {a : G} (hc : CyclicData N a)
    (hn : N ≤ Models 0 U e)
    (ht : (⊤ : Subgroup G) ≤ Models 0 (Subgroup.normalizer (U : Set (I → G))) e)
    (ha : Reach N r U f) :
    Reach N (r+1) U (e*f) := by
  let B := lowerCentralSeries G r ⊓ N
  have hB : lowerCentralSeries G (r+1) ≤ ⁅(⊤ : Subgroup G),B⁆ := by
    cases r with
    | zero =>
      rw [hc.first]
      simpa only [B,show lowerCentralSeries G 0 = ⊤ from rfl,top_inf_eq] using
        (le_rfl : ⁅(⊤ : Subgroup G),N⁆ ≤ ⁅⊤,N⁆)
    | succ r =>
      have hl : lowerCentralSeries G (r+1) ≤ N := by
        apply (lowerCentralSeries_antitone (Nat.le_add_left 1 r)).trans
        rw [hc.first]
        exact Subgroup.commutator_le_right _ _
      rw [central_step (r+1),show B = lowerCentralSeries G (r+1) from inf_eq_left.mpr hl]
  constructor
  · exact inf_le_left.trans (hB.trans ((Subgroup.commutator_mono ht ha.1).trans
      (models_step (normalized_bracket U))))
  let Z := ⁅N,N⁆ ⊓ Models (r+1) ⁅U,U⁆ (e*f)
  have hm : ⁅N,B⁆ ≤ Z := le_inf (Subgroup.commutator_mono le_rfl inf_le_right)
    ((Subgroup.commutator_mono hn ha.1).trans (models_step le_rfl))
  have hl : ⁅(⊤ : Subgroup G),B ⊓ ⁅N,N⁆⁆ ≤ Z := le_inf
    ((Subgroup.commutator_mono le_rfl inf_le_right).trans (Subgroup.commutator_le_right _ _))
    ((Subgroup.commutator_mono ht ha.2).trans (models_step (normalized_derived U)))
  exact (inf_le_inf (inf_le_left.trans hB) le_rfl).trans
    ((hc.step (B := B) inf_le_right inf_le_left hm hl).trans inf_le_right)

end OrderedPhases.Calculus
