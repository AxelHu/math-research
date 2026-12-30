module

public import OrderedTranslation.Matrices
public import OrderedTranslation.Spike

@[expose] public section

/-!
# The derived part is nonzero in every degree d ≥ 3 at odd primes

The polynomial matrix representation sends the third commutator to
a unit with nonzero symmetric leading matrix. Bracketing successively
with the upper elementary matrix and with the normalized letter
alternates between diagonal and symmetric matrices. The only scalar
loss is a factor of -2 every other step.
-/

namespace OrderedPhases.PolynomialUnits

open Translation Calculus
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime]

theorem witnesses (hp : 2 < p) (n : ℕ) :
    ∃ g ∈ ⁅N (ZMod p),N (ZMod p)⁆, g ∈ level _ (n+3) ∧
      ∃ s : ZMod p, s ≠ 0 ∧
        (Term (n+3) (rho p g) (diag s) ∨ Term (n+3) (rho p g) (symm s)) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let b := A (1 : ZMod p)
  let z := u (1 : ZMod p)
  have hb : b ∈ level _ 1 := Subgroup.mem_top _
  have hz : z ∈ level _ 1 := Subgroup.mem_top _
  have hn : z ∈ N (ZMod p) := u_mem _
  induction n with
  | zero =>
    let c := ⁅b,z⁆
    have hc : c ∈ N (ZMod p) :=
      Subgroup.commutator_le_right _ _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hn)
    have ht : Term 2 (rho p c) (diag 1) := by
      rw [← first p,show c = ⁅b,z⁆ from rfl,map_commutatorElement]
      exact (rho_A p).bracket (rho_u p) (by omega) (by omega)
    refine ⟨⁅c,z⁆,Subgroup.commutator_mem_commutator hc hn,
      at_level (i := 2) (j := 1) (at_level (i := 1) (j := 1) hb hz) hz,-2*1,mul_ne_zero (neg_ne_zero.mpr htwo) one_ne_zero,
      Or.inr ?_⟩
    rw [← even_step,map_commutatorElement]
    exact ht.bracket (rho_u p) (by omega) (by omega)
  | succ n ih =>
    obtain ⟨g,hg,hl,s,hs,ht|ht⟩ := ih
    · refine ⟨⁅g,z⁆,?_,at_level (i := n+3) (j := 1) hl hz,-2*s,mul_ne_zero (neg_ne_zero.mpr htwo) hs,
        Or.inr ?_⟩
      · exact Subgroup.commutator_le_left _ _
          (Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _))
      rw [← even_step,map_commutatorElement]
      exact ht.bracket (rho_u p) (by omega) (by omega)
    refine ⟨⁅b,g⁆,?_,?_,s,hs,Or.inl ?_⟩
    · exact Subgroup.commutator_le_right _ _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hg)
    · simpa only [Nat.add_comm 1 (n+3)] using at_level hb hl
    rw [← odd_step,map_commutatorElement]
    simpa only [Nat.add_comm 1 (n+3)] using (rho_A p).bracket ht (by omega) (by omega)

end OrderedPhases.PolynomialUnits

namespace OrderedPhases.Translation

open PolynomialUnits

theorem derived_nonzero {p : ℕ} [Fact p.Prime] (hp : 2 < p) {r : ℕ} (hr : 2 ≤ r) :
    ∃ g ∈ ⁅N (ZMod p),N (ZMod p)⁆, g ∈ lowerCentralSeries _ r ∧
      trunc _ (r+1) g ≠ 1 := by
  obtain ⟨g,hn,hg,s,hs,ht⟩ := witnesses hp (r-2)
  rw [show r-2+3 = r+1 by omega] at hg ht
  refine ⟨g,hn,hg,fun h => ?_⟩
  obtain ⟨m,hm⟩ := lower_central _ rho_term (r+1) ((trunc_one _ _).mp h)
  exact ht.elim (fun hd => hd.nonzero (diag_ne hs) m hm)
    (fun hd => hd.nonzero (symm_ne hs) m hm)

/-- For every available frame, in every nontrivial degree at odd
characteristic, there is an actual coefficient exhibiting the sharp
threshold. The same coefficient works on any chosen frame. -/
theorem sharp_threshold {p : ℕ} [Fact p.Prime] (hp : 2 < p) {r : ℕ} (hr : 2 ≤ r)
    {X I : Type*} [AddGroup X] [Fintype I] {x₀ : X} {x : I → X}
    {a : Dual X p} {v : I → Dual X p} (fr : Frame x₀ x a v) :
    ∃ g ∈ ⁅N (ZMod p),N (ZMod p)⁆, g ∈ lowerCentralSeries _ r ∧
      trunc _ (r+1) g ≠ 1 ∧
      ((∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
        trunc _ (r+1) (spike r x₀ x g ℓ) = trunc _ (r+1) (C ℓ)) ↔
       Fintype.card I * (p-1) < r+1) := by
  obtain ⟨g,hn,hg,he⟩ := derived_nonzero hp hr
  exact ⟨g,hn,hg,he,spike_iff fr hg hn he⟩

end OrderedPhases.Translation
