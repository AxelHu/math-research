import PairedEntropy.Letters

/-! Finite two-tree estimate from Euclidean data in any positive dimension. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy

section

variable {X Θ I K F G : Type*} [Fintype X] [Fintype Θ] [Fintype I] [Fintype K]
  {l k m : ℕ}
  (T : Tilt (X × Θ) I (duration l m)) (Y : ℕ → ℕ → X × Θ → K)
  (source : X × Θ → F) (V : ℕ → Θ → G) (noise : X × Θ → Prop)
  (ρ : Law X) (κ : Law Θ)

structure EuclideanData (n d : ℕ) (s q η ε B R M a L P N : ℝ) : Prop where
  law : T.μ = ρ.pair κ
  terminal : ∀ x, T.A (duration l m) x ≤ B
  fanout : Fanout T.cell (duration l m) (exp (d*bits k))
  direction : Angular Y l m (d*bits k)
  source_ref : Refines source (T.cell 0)
  source_root : branching source (T.cell 0) (rootCost m (bits k) d R)
  pin_ref : ∀ i < l, Refines (pinPrior (V i)) (Y i 0)
  pin_root : ∀ i < l, branching (pinPrior (V i)) (Y i 0) R
  observation : Nonempty (Observation T.μ T.E source (T.cell (duration l m))
    l m (bits n) (bits k) s η R a M)
  shells : ∀ i < l, ShellInput ρ κ T.E (V i) (Y i m) (m*k) q η M
  tail : T.μ.mass noise ≤ allowance m (bits k) a M

  geometry : ∀ h : 0 < T.delta, Geometry T (Plan.reversed l m) Y h noise ε (bits k) d L P N

variable {n j : ℕ} {s q η ε B R M a L P N : ℝ}

theorem to_concrete (hk : 0 < k) (hL : 0 ≤ L) (hp : 0 ≤ P) (hn : 0 ≤ N)
    (W : EuclideanData (k:=k) T Y source V noise ρ κ n (j+1) s q η ε B R M a L P N) :
    Concrete (k:=k) T Y source V noise ρ κ n ↑(j+1:ℕ) s q η ε (packingLog j L P N) B R M a :=
  ⟨W.law,W.terminal,W.fanout,W.direction,W.source_ref,W.source_root,W.pin_ref,W.pin_root,
    W.observation,W.shells,W.tail, fun h => polar_from_geometry T _ Y hL hp hn (bits_pos hk)
      W.fanout (W.geometry h)⟩

end

open Filter

theorem eventual_euclidean {l k j : ℕ} {s q η ε L P N B R M a : ℝ}
    (U : Fixed l k ↑(j+1:ℕ) s q η (packingLog j L P N)) (he : 0 < ε)
    (hL : 0 ≤ L) (hp : 0 ≤ P) (hn : 0 ≤ N) (hB : 0 < B)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (ha : 0 < a) (ha' : a ≤ η/2) :
    0 < rate l ↑(j+1:ℕ) (bits k) ε η a ∧
      ∀ᶠ n : ℕ in atTop,
        let m := rounds l k n
        let b := bits k
        let c := rate l ↑(j+1:ℕ) b ε η a
        let H := B*(1+2*prefactor ↑(j+1:ℕ) M (threshold b ↑(j+1:ℕ))/η)
        ∀ (X Θ I K F G : Type*) [Fintype X] [Fintype Θ] [Fintype I] [Fintype K]
          [Fintype F] [Fintype G] (T : Tilt (X × Θ) I (duration l m))
          (Y : ℕ → ℕ → X × Θ → K) (source : X × Θ → F) (V : ℕ → Θ → G)
          (noise : X × Θ → Prop) (ρ : Law X) (κ : Law Θ),
          EuclideanData (k:=k) T Y source V noise ρ κ n (j+1) s q η ε B R M a L P N →
          T.delta ≤ H * two (-c*n) ∧
          ∀ (C : ℝ), 0 ≤ C → ∀ f : X × Θ → ℝ, (∀ x, T.E x → (f x)^2 ≤ C^2 * T.A 0 x) →
          T.μ.ev (fun x => if T.E x then |f x| else 0) ≤ C * √H * two (-(c/2)*n) := by
  obtain ⟨h₁,h₂⟩ := eventual_product U he (packingLog_nonneg j hL hp hn) hB hR hM ha ha'
  refine ⟨h₁,?_⟩
  filter_upwards [h₂] with n hFreq
  intro m b c H X Θ I K F G i₁ i₂ i₃ i₄ i₅ i₆ T Y source V noise ρ κ W
  exact hFreq _ _ _ _ _ _ T Y source V noise ρ κ
    (to_concrete T Y source V noise ρ κ U.positive hL hp hn W)

end PairedEntropy
