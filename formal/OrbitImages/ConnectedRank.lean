import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! The connected-group specialization of the flag criterion.
When the same family supplies the flags and kernels, the flag
inequalities are equivalent to maximal rank on every allowed subspace. -/

noncomputable section

namespace OrbitImages.ConnectedRank

def fraction (k a b : ℝ) : ℝ := if a=b then 0 else (k-a)/(b-a)

def interp (k a b ra rb : ℝ) : ℝ :=
  (1-fraction k a b)*ra+fraction k a b*rb

theorem interp_bound {k a b ra rb d : ℝ} (ha : a≤k) (hb : k≤b)
    (h₁ : ra≤a) (h₂ : rb≤b) (h₃ : ra≤d) (h₄ : rb≤d) :
    interp k a b ra rb≤min k d := by
  by_cases h : a=b
  · have hak : ra≤k := h₁.trans ha
    exact le_min (by simpa [interp,fraction,h] using hak)
      (by simpa [interp,fraction,h] using h₃)
  have hgap : 0<b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) h)
  let w := (k-a)/(b-a)
  have w0 : 0≤w := div_nonneg (sub_nonneg.mpr ha) hgap.le
  have w1 : w≤1 := (div_le_one hgap).mpr (by linarith)
  have one : 0≤1-w := sub_nonneg.mpr w1
  have wmul : w*(b-a)=k-a := div_mul_cancel₀ _ hgap.ne'
  unfold interp fraction
  rw [if_neg h]
  change (1-w)*ra+w*rb ≤ min k d
  apply le_min
  · have hsum := add_le_add (mul_le_mul_of_nonneg_left h₁ one) (mul_le_mul_of_nonneg_left h₂ w0)
    nlinarith
  · have hsum := add_le_add (mul_le_mul_of_nonneg_left h₃ one) (mul_le_mul_of_nonneg_left h₄ w0)
    nlinarith

open Module Submodule

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Reduce the complete connected-group flag test to the intrinsic
maximal-rank condition on each invariant subspace. -/
theorem flags_iff_rank (P : E→ₗ[ℝ]F) (allowed : Submodule ℝ E → Prop)
    (bot : allowed ⊥) (top : allowed ⊤) :
    (∀ V, allowed V → ∀ A B, allowed A → allowed B → A≤B →
      finrank ℝ A≤finrank ℝ P.range → finrank ℝ P.range≤finrank ℝ B →
      interp (finrank ℝ P.range) (finrank ℝ A) (finrank ℝ B)
        (finrank ℝ (V⊓A : Submodule ℝ E)) (finrank ℝ (V⊓B : Submodule ℝ E))
           ≤ finrank ℝ (V.map P)) ↔
    (∀ V, allowed V → finrank ℝ (V.map P)=min (finrank ℝ P.range) (finrank ℝ V)) := by
  constructor
  · intro flags V hV
    have ub₁ : finrank ℝ (V.map P)≤finrank ℝ P.range := by
      rw [←Submodule.map_top]
      exact finrank_mono (map_mono le_top)
    have ub₂ := Submodule.finrank_map_le P V
    apply le_antisymm (le_min ub₁ ub₂)
    have selfRank : finrank ℝ (V⊓V : Submodule ℝ E)=finrank ℝ V :=
      congrArg (fun S : Submodule ℝ E => finrank ℝ S) (inf_idem V)
    rcases le_total (finrank ℝ V) (finrank ℝ P.range) with h|h
    · rw [min_eq_right h]
      have topRank : finrank ℝ P.range≤finrank ℝ (⊤:Submodule ℝ E) := by
        rw [finrank_top]
        exact P.finrank_range_le
      have e := flags V hV V ⊤ hV top le_top h topRank
      have topMeet : finrank ℝ (V⊓⊤ : Submodule ℝ E)=finrank ℝ V :=
        congrArg (fun S : Submodule ℝ E => finrank ℝ S) (inf_top_eq V)
      rw [selfRank,topMeet,interp] at e
      have eid (w a : ℝ) : (1-w)*a+w*a=a := by ring
      rw [eid] at e
      exact_mod_cast e
    · rw [min_eq_left h]
      have e := flags V hV ⊥ V bot hV bot_le (by simp) h
      have botMeet : finrank ℝ (V⊓⊥ : Submodule ℝ E)=0 :=
        (congrArg (fun S : Submodule ℝ E => finrank ℝ S) (inf_bot_eq V)).trans (finrank_bot ℝ E)
      rw [botMeet,selfRank,finrank_bot] at e
      simp only [Nat.cast_zero,interp,mul_zero,zero_add] at e
      by_cases hz : finrank ℝ V=0
      · omega
      have hf : fraction (finrank ℝ P.range) 0 (finrank ℝ V)*(finrank ℝ V:ℝ) =
          (finrank ℝ P.range:ℝ) := by
        have hh : (finrank ℝ V:ℝ)≠0 := by exact_mod_cast hz
        simp only [fraction,if_neg hh.symm,sub_zero]
        exact div_mul_cancel₀ _ hh
      rw [hf] at e
      exact_mod_cast e
  · intro rank V hV A B _ _ _ hA hB
    rw [rank V hV,Nat.cast_min]
    apply interp_bound (by exact_mod_cast hA) (by exact_mod_cast hB)
    · exact_mod_cast (finrank_mono (inf_le_right : V⊓A≤A))
    · exact_mod_cast (finrank_mono (inf_le_right : V⊓B≤B))
    · exact_mod_cast (finrank_mono (inf_le_left : V⊓A≤V))
    · exact_mod_cast (finrank_mono (inf_le_left : V⊓B≤V))

end OrbitImages.ConnectedRank
