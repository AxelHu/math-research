module

public import PriceDescent.Detection

/-! A homogeneous family of certificates works for every nontrivial
additive character. Descend once, imposing the simultaneous constraints
for every pullback of the original list. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

variable {R K G H : Type*} [CommRing R] [Field K] [AddCommGroup G] [AddCommGroup H]

theorem push_power (u : G →+ H) {n : ℕ} {x : Table R G} (hx : x ∈ aug R G ^ n) :
    push R u x ∈ aug R H ^ n := by
  have ha : Ideal.map (push R u) (aug R G) ≤ aug R H :=
    Ideal.map_le_iff_le_comap.mpr fun _ h => push_aug u h
  have hx' := Ideal.mem_map_of_mem (push R u) hx
  rw [Ideal.map_pow] at hx'
  exact Ideal.pow_right_mono ha n hx'

theorem eval_homogeneous (f : G → K) (u : G →+ G) (a : K)
    (hu : ∀ v, f (u v) = a * f v) (x : Table ℤ G) :
    eval f (push ℤ u x) = a * eval f x := by
  induction x using table_ind with
  | point v => rw [push_pt,eval_pt,eval_pt,hu]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,mul_add]
  | smul c x hx => rw [push_scale,map_smul,hx,map_smul,mul_smul_comm]

/-- Rescaling the target polynomial before evaluating an integral relation
allows us to prescribe its value in K, even though the integral coefficients
extracted from a Witt certificate are not known explicitly. -/
theorem detection_surjective [Fintype G] [Module.IsTorsionFree ℤ R] {ι : Type*}
    (e : R →+* K) (L : ι → G →+ H) (f : G → K)
    {n : ℕ} (hn : 0 < n) {x : Table R G} (hx : x ∈ aug R G ^ n)
    (hw : ∀ a : K, ∃ u : G →+ G, (∀ v, f (u v) = a * f v) ∧
      ∀ i, push R ((L i).comp u) x = 0)
    (h : pairing e f x ≠ 0) (z : K) :
    ∃ w ∈ aug ℤ G ^ n, (∀ i, push ℤ (L i) w = 0) ∧ eval f w = z := by
  choose u hu hb using hw
  obtain ⟨w,hw',hbal,hval⟩ := integral_detection e
    (fun j : K × ι => (L j.2).comp (u j.1)) f hn hx (fun j => hb j.1 j.2) h
  let a := z / eval f w
  refine ⟨push ℤ (u a) w,push_power _ hw',fun i => ?_,?_⟩
  · rw [push_push]
    exact hbal (a,i)
  · rw [eval_homogeneous f _ a (hu a),div_mul_cancel₀ _ hval]

/-- The character is now arbitrary and fixed *before* descent. -/
theorem witt_no_lower_degree_of_homogeneous {p : ℕ} [Fact p.Prime] [CharP K p]
    [Fintype G] {ι : Type*} [Fintype ι] (L : ι → G →+ H) (f : G → K)
    {n : ℕ} (hn : 0 < n) {x : Table (WittVector p K) G}
    (hx : x ∈ aug (WittVector p K) G ^ n)
    (hw : ∀ a : K, ∃ u : G →+ G, (∀ v, f (u v) = a * f v) ∧
      ∀ i, push (WittVector p K) ((L i).comp u) x = 0)
    (h : pairing WittVector.constantCoeff f x ≠ 0)
    (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    ¬ ∃ g, Local L g ∧ DegreeLT n ((ψ ∘ f)-g) := by
  let : CharZero (WittVector p K) := charZero_of_injective_ringHom (witt_int_injective K)
  intro hrep
  apply hψ
  ext z
  obtain ⟨w,hw',hbal,hval⟩ := detection_surjective _ L f hn hx hw h z
  have h0 := (representative_iff L (ψ ∘ f)).mp hrep w hw' hbal
  rw [eval_character,hval] at h0
  exact h0

end PhasePrices.Polar
