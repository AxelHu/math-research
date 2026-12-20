import PriorityCosts

/-! The two finite counterexamples. Labels run from 1 to 8, with 0 used
for the ninth label. Permutations are listed from last to first. -/

open Finset PriorityCosts

example (a : ℕ → ℝ) (ha : 0 ≤ a 3) :
    ¬ ∀ i < 8, (∑ j ∈ range 8, (i.choose j : ℝ)*a (j+1)) = raw 8 i :=
  no_eight_load a ha

example : mass 3 (raw 8) < 0 ∧ mass 3 eight = 0 ∧
    distance eight (raw 8) / 8 = (rho 8 3)^2/48 :=
  ⟨negative_mass, projected_eight, projected_distance⟩

example : mass 3 nine = 0 ∧ mass 6 nine = 0 := projected_nine

variable {Ω : Type*} [Fintype Ω]
variable (σ : Ω → Equiv.Perm (Fin 9)) (p : Ω → ℝ)

private abbrev I : Finset (Fin 9) := {1,2,3}
private abbrev A : Finset (Fin 9) := {1,2,4}
private abbrev J : Finset (Fin 9) := {1,2,3,4,5,6}

example (hp : ∀ ω, 0 ≤ p ω) :
    ¬ ∀ S : Finset (Fin 9), S.Nonempty →
      ∑ ω, p ω * nine (S.sup fun x => ((σ ω).symm x).val) =
        Real.sqrt (S.card : ℝ) + (if I = S then m3 else 0) +
          (if J = S then m6 else 0) := by
  intro hd
  apply no_concentration (σ := σ) (I := I) (A := A) (J := J) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp
  intro S hs
  simpa only [first,target,atom,sub_zero,ite_self,add_zero] using hd S hs

example (hd : dual σ p I A J 0) :
    -1657202416/10^12 < probability p (fun ω => tail (σ ω)) I ∧
    probability p (fun ω => tail (σ ω)) I < -1657202415/10^12 :=
  signed_interval (by decide) (by decide) (by decide) (by decide)
    (by decide) hd (by decide)

example (t : ℝ) (hd : dual σ p I A J t) :
    (nine 3 - nine 2) * probability p (fun ω => tail (σ ω)) I =
      t - (83*m3 - 64*m6 - (nine 3 - nine 2))/84 :=
  forced (by decide) (by decide) (by decide) (by decide)
    (by decide) hd (by decide)

example (hp : ∀ ω, 0 ≤ p ω) (hd : dual σ p I A J eta)
    (ω : Ω) (hw : (univ.filter fun i : Fin 9 => i.val < 3).image (σ ω) = I) :
    p ω = 0 :=
  excluded_order (w := ω) (by decide) (by decide) (by decide) (by decide)
    (by decide) hd (by decide) hp hw

example : 141819521/10^12 < eta ∧ eta < 141819522/10^12 ∧ 2*eta < m3 :=
  ⟨eta_bounds.1,eta_bounds.2,small_transfer.2⟩
