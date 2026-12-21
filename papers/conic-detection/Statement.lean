import ConicDetection

/-!
# Four-copy phase detection on a conic

The finite classification of balanced eight-element subsets of the
symmetric group on four letters is part of the proof.
-/

open ConicDetection ConicDetection.Four
open PhaseDetection PhaseDetection.Refinement

example : OrbitCount := Orbit.complete

section General

variable {K V J I : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
variable [Fintype J] [Fintype I] {L : J → V →ₗ[K] K} {Q : QuadraticForm K V}
variable {π τ : J → Equiv.Perm I} {r : ℕ} (hL : Agreement L r)

include hL in
example {X Y : I → V} (hm : Match L π τ X Y) (hd : defect Q X Y ≠ 0) :
    Fintype.card J ≤ Fintype.card I * r :=
  site_bound hL hm hd

include hL in
example (hn : 2 * r < Fintype.card J) (h2 : (2 : K) ≠ 0) {X Y : I → V}
    (hm : Match L π τ X Y) (hd : defect Q X Y ≠ 0) (σ : Equiv.Perm I)
    (s : Finset J) (hs : ∀ t ∈ s, π t = σ) : s.card < r :=
  permutation_frequency hL hn h2 hm hd σ s hs

include hL in
example (hr : 0 < r) (hm : 3 ≤ Fintype.card I)
    (tight : Fintype.card J = Fintype.card I * r)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (c : K) (e : (V × K) ≃ₗ[K] matchingSpace L π τ), c ≠ 0 ∧
      (∀ wt, defect Q (e wt).val.1 (e wt).val.2 = c * wt.2 ^ 2) ∧
      ∀ w i, (e (w,0)).val.1 i = w ∧ (e (w,0)).val.2 i = w :=
  saturated_rigidity hL hr hm tight hdet

include hL in
example (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + 2 < Fintype.card J)
    (hsep : 2 * r < Fintype.card J)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (c : K) (e : (V × K) ≃ₗ[K] matchingSpace L π τ), c ≠ 0 ∧
      (∀ wt, defect Q (e wt).val.1 (e wt).val.2 = c * wt.2 ^ 2) ∧
      ∀ w i, (e (w,0)).val.1 i = w ∧ (e (w,0)).val.2 i = w :=
  near_parametrization hL hn ht hsep hdet

include hL in
example [DecidableEq I] {z w : Tables I V}
    (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + 1 < Fintype.card J)
    (hsep : r < Fintype.card J)
    (hm : z ∈ matchingSpace L π τ) (hd : defectForm I Q z ≠ 0)
    (hw : w ∈ matchingSpace L π τ) (hfree : ∀ (t : K) (v : V), w - t • z ≠ Near.flat v) :
    (Fintype.card J = Fintype.card I * (r - 1) + 2 ∧ τ = π ∧
      ∀ j, (Near.full π r j).card = 2 ∧ ∀ i,
        (Finset.univ.filter (fun t => π t j = i)).card = r ∨
        (Finset.univ.filter (fun t => π t j = i)).card = r - 1) ∧
    ∃ (c : K) (e : (V × K × K) ≃ₗ[K] matchingSpace L π τ), c ≠ 0 ∧
      (∀ uv, defect Q (e uv).val.1 (e uv).val.2 = c * uv.2.1 * uv.2.2) ∧
      ∀ v i, (e (v,0,0)).val.1 i = v ∧ (e (v,0,0)).val.2 i = v :=
  ⟨Near.boundary_wiring hL hn ht hsep hm hd hw hfree,
    Near.boundary_plane hL hn ht hsep hm hd hw hfree⟩

end General

section Conic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ψ : AddChar F ℂ} (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)

example {I J : Type*} [Fintype I] [Fintype J]
    {p : J → Option F} (hp : Function.Injective p) (π τ : J → Equiv.Perm I)
    (h : Effective p π τ ψ) : Fintype.card J ≤ Fintype.card I * 2 :=
  conic_lower hp h

include hF hψ

example {p : Fin 5 → Option F} (hp : Function.Injective p) :
    ∃ π : Fin 5 → Equiv.Perm (Fin 3), Effective p π π ψ :=
  Three.five_sites hF hψ hp

example {p : Fin 5 → Option F} (hp : Function.Injective p) :
    Nat.card {z : (Fin 5 → Equiv.Perm (Fin 3)) × (Fin 5 → Equiv.Perm (Fin 3)) //
      Effective p z.1 z.2 ψ} = 2880 ∧
    Nat.card {z : (Fin 5 → Equiv.Perm (Fin 3)) × (Fin 5 → Equiv.Perm (Fin 3)) //
      Effective p z.1 z.2 ψ ∧ z.2 = z.1} = 720 ∧
    Nat.card {z : (Fin 5 → Equiv.Perm (Fin 3)) × (Fin 5 → Equiv.Perm (Fin 3)) //
      Effective p z.1 z.2 ψ ∧ z.2 ≠ z.1} = 2160 :=
  ⟨Three.five_sites_count hF hψ (by decide) hp,
    Three.five_sites_count_equal hF hψ (by decide) hp,
    Three.five_sites_count_different hF hψ (by decide) hp⟩

example {p : Fin 5 → Option F} (hp : Function.Injective p)
    {π : Fin 5 → Equiv.Perm (Fin 3)} (hπ : Function.Injective π) :
    ∀ a : F, a ≠ 0 → moment (read p) (phase F) π π ψ a /
      moment (read p) (phase F) π π ψ 0 = (Fintype.card F : ℂ)⁻¹ :=
  (Three.five_equal_moments hF hψ (by decide) hp hπ).2

example {p : Fin 5 → Option F} (hp : Function.Injective p)
    {π τ : Fin 5 → Equiv.Perm (Fin 3)} (h : Effective p π τ ψ) (hne : τ ≠ π) :
    ∀ a : F, a ≠ 0 →
      ‖moment (read p) (phase F) π τ ψ a / moment (read p) (phase F) π τ ψ 0‖ ^ 2 =
        (Fintype.card F : ℝ)⁻¹ :=
  (Three.five_different_moments hF hψ (by decide) hp h hne).2

example {p : Fin 6 → Option F} (hp : Function.Injective p) :
    Nat.card {z : (Fin 6 → Equiv.Perm (Fin 3)) × (Fin 6 → Equiv.Perm (Fin 3)) //
      Effective p z.1 z.2 ψ} = 720 :=
  Three.six_sites_count hF hψ (by decide) hp

example {p : Fin 7 → Option F} (hp : Function.Injective p)
    (π τ : Fin 7 → Equiv.Perm (Fin 4)) (h : Effective p π τ ψ) :
    ∀ a : F, a ≠ 0 →
      ‖moment (read p) (phase F) π τ ψ a / moment (read p) (phase F) π τ ψ 0‖ ^ 2 =
        (Fintype.card F : ℝ)⁻¹ :=
  (near_conic_values hF hψ hp (by decide) (by decide) h).2

example {p : Fin 8 → Option F} (hp : Function.Injective p)
    (π τ : Fin 8 → Equiv.Perm (Fin 4)) (h : Effective p π τ ψ) :
    moment (read p) (phase F) π τ ψ 0 = (Fintype.card F : ℂ)^4 / (Fintype.card F : ℂ)^12 ∧
    ∀ a : F, a ≠ 0 →
      ‖moment (read p) (phase F) π τ ψ a / moment (read p) (phase F) π τ ψ 0‖ ^ 2 =
        (Fintype.card F : ℝ)⁻¹ :=
  conic_values hF hψ hp (by decide) (by decide) h

example {p : Fin 8 → Option F} (hp : Function.Injective p) (l : Layout) :
    Effective p (wire l) (wire l) ψ ↔ Chart l (cross p) :=
  cross_ratio_iff l hF hψ hp

example {p : Fin 8 → Option F} (hp : Function.Injective p) :
    (∃ π τ : Fin 8 → Equiv.Perm (Fin 4), Effective p π τ ψ) ↔
    ∃ (l : Layout) (σ : Equiv.Perm (Fin 8)), Chart l (cross (p ∘ σ)) :=
  eight_site_criterion hF hψ hp

example {p : Fin 7 → Option F} (hp : Function.Injective p) (q : Sites F)
    (g : Frame F) (hg : g.det ≠ 0) (he : g.act ∘ p = front q)
    (hd : q.e = q.d) (hc : Chart .I q ∨ Chart .J q) :
    ∃ π : Fin 7 → Equiv.Perm (Fin 4), Effective p π π ψ :=
  tangent_effective hF hψ hp hg he hd hc

example {u : Fin 8 → Option F} (hu : Function.Injective u)
    (f : Fin 7 → Fin 8) (l : Layout) (hc : Chart l (cross u)) :
    Effective (u ∘ f) (wire l ∘ f) (wire l ∘ f) ψ :=
  extension_effective hF hψ hu f hc

example :
    Nat.card (DetectedSets ψ) * 128 ≤ (Fintype.card F + 1).descFactorial 3 *
      (Fintype.card F^3 + 384 * Fintype.card F^2) :=
  weighted_eight_set_bound hF hψ

end Conic
