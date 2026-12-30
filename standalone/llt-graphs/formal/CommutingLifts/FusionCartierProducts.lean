module
public import CommutingLifts.FusionCartierExtraction

/-!
# A simultaneous basis from closure under coefficient extraction on products
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K ι I κ : Type*} [Field K] [Fintype I] [Fintype ι]
variable {H : ι → (I → ι) → Prop} {f g : ι → K} {w : ι → ℤ} {x : ι}

def mixed (t : I) (f g : ι → K) (j : I) := if j = t then g else f

/-- One exceptional factor can increase a bound by less than the arity,
or save a single unit. -/
theorem extract_mixed_bound (t : I) (hw : PreservesWeight H w)
    (hx : extract H (mixed t f g) x ≠ 0) {b c : ℤ}
    (hf : Below f w b) (hg : Below g w c) :
    (Fintype.card I : ℤ) * w x ≤ (Fintype.card I : ℤ) * b + (c - b) := by
  obtain ⟨u, hu, hv⟩ := support_extract hx
  calc
    _ = ∑ j, w (u j) := (hw x u hu).symm
    _ ≤ ∑ j, (b + if j = t then c - b else 0) := by
      apply sum_le_sum
      intro j _
      have h := hv j
      by_cases hj : j = t
      · subst j
        have e : g (u t) ≠ 0 := by simpa [mixed] using h
        have := hg _ e
        simp only [ite_true]
        omega
      · have e : f (u j) ≠ 0 := by simpa [mixed, hj] using h
        simpa [hj] using hf _ e
    _ = _ := by rw [sum_add_distrib]; simp

variable [LinearOrder ι]
variable {S : Submodule K (ι → K)} {W : κ → ι → ℤ}

/-- Closure is required only for the actual coefficient formula. -/
def Stable (S : Submodule K (ι → K)) (H : ι → (I → ι) → Prop) : Prop :=
  ∀ v : I → ι → K, (∀ j, v j ∈ S) → extract H v ∈ S

theorem contracts_of_stable (t : I) (hs : Stable S H)
    (hd : ∀ a, H a (fun _ => a)) (hw : StrictMono w) (hwH : PreservesWeight H w)
    (hW : ∀ k, PreservesWeight H (W k))
    (hdiam : ∀ k i j, W k i - W k j < (Fintype.card I : ℤ)) :
    Contracts S W := by
  let : Nonempty I := ⟨t⟩
  intro a f hf hfa g hg hga
  have hsub (j : I) : mixed t f g j ∈ S := by
    unfold mixed
    split <;> assumption
  have hp (j : I) : Pivot a (mixed t f g j) := by
    unfold mixed
    split <;> assumption
  refine ⟨_, hs _ hsub, pivot_extract hw hwH (hd a) hp, ?_⟩
  intro k b hb
  have hn : 0 < (Fintype.card I : ℤ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro i hi
    obtain ⟨j, _, hj⟩ := pivot_max hga (W k)
    have ha : W k a ≤ b := hb a (by simp [hfa.1])
    have h := extract_mixed_bound t (hW k) hi hb hj
    have h' := hdiam k j a
    by_contra he
    have hh := mul_le_mul_of_nonneg_left (show b + 1 ≤ W k i by omega) hn.le
    rw [mul_add, mul_one] at hh
    omega
  · intro hb' i hi
    have h := extract_mixed_bound t (hW k) hi hb hb'
    by_contra he
    have hh := mul_le_mul_of_nonneg_left (show b ≤ W k i by omega) hn.le
    omega

/-- The coefficient-level simultaneous basis theorem. -/
theorem basis_of_extraction (t : I) (hs : Stable S H)
    (hd : ∀ a, H a (fun _ => a)) (hw : StrictMono w) (hwH : PreservesWeight H w)
    (hW : ∀ k, PreservesWeight H (W k))
    (hdiam : ∀ k i j, W k i - W k j < (Fintype.card I : ℤ)) :
    ∃ v : Tags S → ι → K, LinearIndependent K v ∧ Submodule.span K (Set.range v) = S ∧
      (∀ a, Best S W a.val (v a)) ∧
      ∀ s b, Submodule.span K (v '' {a | v a ∈ cut S W s b}) = cut S W s b :=
  simultaneous_basis (contracts_of_stable t hs hd hw hwH hW hdiam)

end FusionCartier

end
end CommutingLifts
