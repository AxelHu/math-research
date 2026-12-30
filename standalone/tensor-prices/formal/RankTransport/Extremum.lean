module
public import RankTransport.Active
public import RankTransport.Dual

/-!
# Exact Hellinger maximum for the full triangular rank table
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An optimizer with binary inputs, one independent letter per coordinate
and best targets for ALL linear rows. The comparison may have a different
field and unrelated underlying sample and index types. -/
theorem profile_extremum (k : Type*) [Field k] [Fintype k]
    (b s : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hbs : ∀ i, b i < s i)
    (hh : ∀ i, s i ≤ 1 / 2) :
    ∃ (w : I → ℝ) (hn : ∀ x, 0 ≤ tilted b s w x)
      (h1 : ∑ x, tilted b s w x = 1) (hs : ∀ i, 0 ≤ s i),
      let B := cube k (tilted b s w) s hn h1 hs hh
      0 ≤ w ∧ B.atProfile b s ∧ B.q = objective b s w ∧
      IsGLB (dualValues b s) B.q ∧
      ∀ {K Ω R C J : Type*} [Field K] [Fintype K] [Fintype Ω]
        [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
        {Y : J → Type*} [∀ j, Fintype (Y j)] (L : Comparison K Ω R C Y),
          L.atProfile b s → L.q ≤ B.q := by
  obtain ⟨w,hw,hm,hn,h1,hb',hd,hq⟩ := optimal_binary b s hb hbs hh
  have hs (i) := (hb i).trans (hbs i).le
  have hs1 (i) : s i ≤ 1 := by linarith [hh i]
  refine ⟨w,hn,h1,hs,hw,?_,hq,?_,?_⟩
  · intro p t _ _ _
    rw [cube_matrix]
    exact full_rank_cube _ hn hd b s hb' p t
  · change IsGLB _ (affinity (tilted b s w) (binary s) ^ 2)
    rw [hq]
    exact dual_glb b s w hb hs hs1 hw hm
  intro K Ω R C J _ _ _ _ _ _ _ Y _ L hL
  exact (L.upper_at_profile b s hb hbs hh hL w hw).trans_eq hq.symm

namespace Comparison

variable {K Ω R C J : Type*} [Field K] [Fintype K] [Fintype Ω]
  [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
  {Y : J → Type*} [∀ j, Fintype (Y j)]

variable (L : Comparison K Ω R C Y)

/-- Every experiment has a canonical list of effective parameters and
can be improved without changing even one rank in the triangle. -/
theorem binary_replacement (k : Type*) [Field k] [Fintype k] :
    ∃ B : Comparison k (L.Active → Bool) (L.Active → k) L.Active (fun _ : L.Active => Bool),
      B.matrix = evaluations k L.Active ∧ B.ν = binary L.strengths ∧
      B.b = bestLoss B.μ ∧ B.obs = readWord ∧ L.q ≤ B.q ∧
      IsGLB (dualValues L.errors L.strengths) B.q ∧
      ∀ p t, 0 ≤ p → p < t → t ≤ 1 / 2 →
        rankAt B.matrix B.b B.s p t = rankAt L.matrix L.b L.s p t := by
  have hp : L.atProfile L.errors L.strengths := fun p t h0 h _ => L.active_profile p t h0 h
  obtain ⟨w,hn,h1,hs,_,hB,_,hD,hM⟩ := profile_extremum k L.errors L.strengths
    (fun i => L.b_nn i.val) (fun i => i.property) L.strengths_le
  exact ⟨cube k _ _ hn h1 hs L.strengths_le, cube_matrix _ _ _ _ _ _, rfl,rfl,rfl,
    hM L hp, hD, fun p t h0 h ht => (hB p t h0 h ht).trans (hp p t h0 h ht).symm⟩

end Comparison

end
end PhasePrices.RankTransport
