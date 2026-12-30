module
public import PriceChain.Pencil

@[expose] public section

/-!
# The last nontrivial auxiliary pairing on each side

Equal ranks of the distinguished pairings imply equal ranks of the
auxiliary pairings, even when their trajectory spaces have different
presentations. In particular both have a nonzero penultimate pairing.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] {n : ℕ}

lemma block_ker (A : Form K X) (B : Form K Y) :
    LinearMap.ker (block A B) = (LinearMap.ker A).prod (LinearMap.ker B) := by
  ext x
  rw [LinearMap.mem_ker,mem_prod,LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨LinearMap.ext fun y => by simpa using LinearMap.congr_fun h (y,0),
      LinearMap.ext fun y => by simpa using LinearMap.congr_fun h (0,y)⟩
  rintro ⟨h₁,h₂⟩
  exact LinearMap.ext fun y => by simp [h₁,h₂]

lemma twist_ker (K : Type*) [Field K] (n j : ℕ) :
    LinearMap.ker (twist K n j) = LinearMap.ker (base K n j) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    have hz (i : ℕ) (hi : n ≤ i) (y : Vec K n) :
        base K n j x ((shift K n ^ i) y) = 0 := by
      rw [(base_regular K n).terminated _ _ hi,map_zero]
    apply LinearMap.ext
    intro y
    suffices ∀ i : ℕ, base K n j x ((shift K n ^ i) y) = 0 → base K n j x y = 0 from
      this n (hz n le_rfl y)
    intro i ht
    induction i with
    | zero => exact ht
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp] at ht
      have he := LinearMap.congr_fun h ((shift K n ^ i) y)
      rw [twist_eq,map_add,ht,add_zero] at he
      exact ih he
  intro h
  exact LinearMap.ext fun y => by rw [twist_eq,h]; rfl

lemma congruent_ker {A : Form K X} {B : Form K Y} (e : X ≃ₗ[K] Y)
    (he : ∀ x y, B (e x) (e y) = A x y) :
    finrank K (LinearMap.ker A) = finrank K (LinearMap.ker B) := by
  apply LinearEquiv.finrank_eq
  apply e.ofSubmodules
  ext y
  rw [Submodule.mem_map,LinearMap.mem_ker]
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply LinearMap.ext
    intro t
    obtain ⟨z,rfl⟩ := e.surjective t
    exact (he x z).trans (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) z)
  intro hy
  refine ⟨e.symm y,LinearMap.mem_ker.mpr ?_,e.apply_symm_apply _⟩
  exact LinearMap.ext fun x => by rw [← he,e.apply_symm_apply,hy]; rfl

variable [FiniteDimensional K X] [FiniteDimensional K Y]

lemma block_nullity (A : Form K X) (B : Form K Y) :
    finrank K (LinearMap.ker (block A B)) =
      finrank K (LinearMap.ker A) + finrank K (LinearMap.ker B) := by
  rw [block_ker, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]

theorem auxiliary_rank {U : Series K X} {V : Series K Y}
    (h : Equivalent (join (base K n) U) (join (twist K n) V)) (j : ℕ) :
    finrank K (LinearMap.range (U j)) = finrank K (LinearMap.range (V j)) := by
  obtain ⟨e,he⟩ := h
  have hd := e.finrank_eq
  rw [finrank_prod,finrank_prod] at hd
  have hk := congruent_ker e (he j)
  rw [join,join,block_nullity,block_nullity,twist_ker] at hk
  have h₁ := LinearMap.finrank_range_add_finrank_ker (U j)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (V j)
  omega

theorem both_nonzero [Finite K] [CharP K 2] {U : Series K X} {V : Series K Y}
    (hs : ∀ i, (U i).IsSymm) (h : Equivalent (join (base K n) U) (join (twist K n) V))
    {k : ℕ} (hk : k+2 ≤ n) : U k ≠ 0 ∧ V k ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_rep (base_symm (K := K) (n := n) (k+1))
  have hne := force_nonzero (hs (k+1)) h hx (fun _ hz => by
    rw [delta_base hk hx,delta_twist hk hz]
    exact one_ne_zero)
  have iff : U k = 0 ↔ V k = 0 := by
    rw [← LinearMap.range_eq_bot,← LinearMap.range_eq_bot,← Submodule.finrank_eq_zero,
      ← Submodule.finrank_eq_zero,auxiliary_rank h]
  rcases hne with ⟨u,hu⟩ | ⟨v,hv⟩
  · have hn : U k ≠ 0 := by intro h0; rw [h0] at hu; exact hu rfl
    exact ⟨hn,hn ∘ iff.mpr⟩
  have hn : V k ≠ 0 := by intro h0; rw [h0] at hv; exact hv rfl
  exact ⟨hn ∘ iff.mp,hn⟩

end
end PhasePrices.Chain
