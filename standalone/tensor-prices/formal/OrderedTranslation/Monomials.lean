module

public import OrderedTranslation.Models
public import OrderedPhases.Iteration

@[expose] public section

/-!
# Realization of positive-degree monomials

An application of cyclic descent replaces a choice of basic brackets.
For each coefficient in the derived part of a layer we produce a single
universal derived word realizing its product with a given monomial.
-/

namespace OrderedPhases.Translation

open Calculus
open scoped commutatorElement

variable {X : Type*} [AddGroup X] {p : ℕ} [NeZero p]

def monomial (xs : List X) (ℓ : Dual X p) : ℕ :=
  (xs.map (fun x => (ℓ x).val)).prod

def coordinate (x : X) (ℓ : Dual X p) := (ℓ x).val

omit [NeZero p] in
theorem monomial_cons (x : X) (xs : List X) :
    monomial (p := p) (x :: xs) = coordinate x * monomial xs := by
  funext ℓ
  simp [monomial,coordinate]

omit [NeZero p] in
private theorem u_mul (s : ZMod p) (m : ℕ) :
    trunc _ 1 (u ((m : ZMod p)*s)) = trunc _ 1 ((u s)^m) := by
  have hp (n : ℕ) : A ((n : ZMod p)*s) = (A s)^n ∧ B ((n : ZMod p)*s) = (B s)^n := by
    induction n with
    | zero => simp [A_zero,B,u_zero]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,A_add,B_add,ih.1,ih.2,pow_succ,pow_succ]
      exact ⟨rfl,rfl⟩
  have h (t : ZMod p) : u t = B t * (A t)⁻¹ := by simp [B]
  rw [h ((m : ZMod p)*s),h s,(hp m).1,(hp m).2,← inv_pow,map_mul,map_pow,map_pow,map_pow,map_mul]
  exact ((trunc_commute 0 (Subgroup.mem_top _) _).mul_pow _).symm

theorem row_models (x : X) :
    N (ZMod p) ≤ Models 0 (universal X p) (coordinate x) := by
  apply kernel_le
  intro s
  refine ⟨Subgroup.mem_top _,_,row_mem id (s.val • x),fun ℓ => ?_⟩
  change trunc _ 1 (u (ℓ (s.val • x))) = _
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  simpa only [coordinate,ZMod.natCast_zmod_val] using u_mul s (ℓ x).val

theorem all_models (x : X) :
    (⊤ : Subgroup (Ambient (ZMod p))) ≤
      Models 0 (Subgroup.normalizer (universal X p : Set (Functions X p))) (coordinate x) := by
  intro g _
  obtain ⟨n,y,hy,rfl⟩ := (cyclic p).decompose g
  apply Subgroup.mul_mem
  · obtain ⟨hy',F,hF,hf⟩ := row_models x hy
    exact ⟨hy',F,Subgroup.le_normalizer hF,hf⟩
  apply Subgroup.pow_mem
  refine ⟨Subgroup.mem_top _,_,normalizes id x,fun ℓ => ?_⟩
  change trunc _ 1 (A (ℓ x)) = _
  rw [A_val]
  rfl

theorem reach_monomial {xs : List X} {r : ℕ} (h : xs.length = r+1) :
    Reach (N (ZMod p)) r (universal X p) (monomial xs) := by
  induction r generalizing xs with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
    constructor
    · rw [monomial_cons,show monomial (p := p) ([] : List X) = 1 by funext; simp [monomial],
        mul_one]
      exact inf_le_right.trans (row_models x)
    intro y hy
    refine ⟨Subgroup.mem_top _,1,Subgroup.one_mem _,fun ℓ => ?_⟩
    have h₁ : y ∈ lowerCentralSeries _ 1 :=
      lowerCentralSeries_antitone (by decide : 1 ≤ 2) (derived_third p hy.2)
    rw [Pi.one_apply,map_one]
    exact ((trunc_one _ _).mpr (Subgroup.pow_mem _ h₁ _)).symm
  | succ r ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [monomial_cons]
      exact reach_step (cyclic p) (row_models x) (all_models x)
        (ih (by simpa using h))

theorem realize {g : Ambient (ZMod p)} {r : ℕ}
    (hg : g ∈ lowerCentralSeries _ r) (hn : g ∈ ⁅N (ZMod p),N (ZMod p)⁆)
    {xs : List X} (h : xs.length = r+1) :
    ∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
      trunc _ (r+1) (C ℓ) = trunc _ (r+1) (g ^ monomial xs ℓ) :=
  ((reach_monomial (p := p) h).2 ⟨⟨hg, Subgroup.commutator_le_left _ _ hn⟩,hn⟩).2

end OrderedPhases.Translation
