module
public import CommutingLifts.FusionCartierLaurent

/-!
# A returning support removes all restrictions on weights and arity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K ι I κ : Type*} [Field K] [Fintype I] [Fintype ι]
variable {H : ι → (I → ι) → Prop} {f g : ι → K} {w : ι → ℤ}

theorem mixed_drop (t : I) (hp : 2 ≤ Fintype.card I) (hw : PreservesWeight H w)
    {c : ℤ} (hf : Below f w (c-1)) (hg : Below g w c) :
    Below (extract H (mixed t f g)) w (c-1) := by
  have hp' : 2 ≤ (Fintype.card I : ℤ) := by exact_mod_cast hp
  intro i hi
  have h := extract_mixed_bound t hw hi hf hg
  by_contra he
  have hh := mul_le_mul_of_nonneg_left (show c ≤ w i by omega)
    (show 0 ≤ (Fintype.card I : ℤ) by omega)
  rw [mul_sub, mul_one] at h
  omega

theorem mixed_keep (t : I) (hw : PreservesWeight H w)
    {b : ℤ} (hf : Below f w b) (hg : Below g w (b-1)) :
    Below (extract H (mixed t f g)) w (b-1) := by
  intro i hi
  have h := extract_mixed_bound t hw hi hf hg
  by_contra he
  have hh := mul_le_mul_of_nonneg_left (show b ≤ w i by omega)
    (show 0 ≤ (Fintype.card I : ℤ) by positivity)
  omega

theorem same_support (v : ℕ → ι → K) :
    ∃ i j, i < j ∧ ∀ a, v i a ≠ 0 ↔ v j a ≠ 0 := by
  let s := fun n => univ.filter (fun a => v n a ≠ 0)
  obtain ⟨i, _, j, _, hn, he⟩ :=
    Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := s) (Set.mapsTo_univ s Set.univ) (Set.finite_univ)
  have eq (a : ι) : v i a ≠ 0 ↔ v j a ≠ 0 := by
    have := Finset.ext_iff.mp he a
    simpa [s] using this
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨i,j,h,eq⟩
  exact ⟨j,i,h,fun a => (eq a).symm⟩

variable [LinearOrder ι]

/-- If the same support occurs twice, every support height has entered
the bound of f by the first occurrence. The argument uses the same two
indices for all heights, even an infinite family. -/
theorem return_bound (t : I) (hp : 2 ≤ Fintype.card I) (hw : PreservesWeight H w)
    (v : ℕ → ι → K) (he : ∀ n, v (n+1) = extract H (mixed t f (v n)))
    {i j : ℕ} (hij : i < j) (hs : ∀ a, v i a ≠ 0 ↔ v j a ≠ 0)
    {a : ι} (ha : Pivot a (v i)) {b : ℤ} (hb : Below f w b) :
    Below (v i) w b := by
  obtain ⟨z, hz, hmax⟩ := pivot_max ha w
  by_cases h : w z ≤ b
  · exact fun y hy => (hmax y hy).trans h
  have hf : Below f w (w z - 1) := fun y hy => by have := hb y hy; omega
  have hstep (k : ℕ) (hk : i + 1 ≤ k) : Below (v k) w (w z - 1) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [he]
      exact mixed_drop t hp hw hf hmax
    | succ k _ ih =>
      rw [he]
      exact mixed_drop t hp hw hf (fun y hy => by have := ih y hy; omega)
  have := hstep j hij z ((hs z).mp hz)
  omega

/-- Any arity at least two works, with the entire integral dual lattice of
weights as an admissible family. -/
theorem contracts_by_return (t : I) (hp : 2 ≤ Fintype.card I)
    {S : Submodule K (ι → K)} {W : κ → ι → ℤ} (hs : Stable S H)
    (hd : ∀ a, H a (fun _ => a)) (hw : StrictMono w) (hwH : PreservesWeight H w)
    (hW : ∀ k, PreservesWeight H (W k)) :
    Contracts S W := by
  let : Nonempty I := ⟨t⟩
  intro a f hf hfa g hg hga
  let v (n : ℕ) := (fun u => extract H (mixed t f u))^[n] g
  have he (n : ℕ) : v (n+1) = extract H (mixed t f (v n)) :=
    Function.iterate_succ_apply' _ _ _
  have hv (n : ℕ) : v n ∈ S ∧ Pivot a (v n) := by
    induction n with
    | zero => exact ⟨hg, hga⟩
    | succ n ih =>
      rw [he]
      have hsub (j : I) : mixed t f (v n) j ∈ S := by
        unfold mixed
        split
        · exact ih.1
        exact hf
      have hnorm (j : I) : Pivot a (mixed t f (v n) j) := by
        unfold mixed
        split
        · exact ih.2
        exact hfa
      exact ⟨hs _ hsub, pivot_extract hw hwH (hd a) hnorm⟩
  obtain ⟨i, j, hij, heq⟩ := same_support v
  refine ⟨v i, (hv i).1, (hv i).2, ?_⟩
  intro k b hb
  refine ⟨return_bound t hp (hW k) v he hij heq (hv i).2 hb, ?_⟩
  intro hg'
  have hkeep (n : ℕ) : Below (v n) (W k) (b-1) := by
    induction n with
    | zero => exact hg'
    | succ n ih =>
      rw [he]
      exact mixed_keep t (hW k) hb ih
  exact hkeep i

end FusionCartier

end
end CommutingLifts
