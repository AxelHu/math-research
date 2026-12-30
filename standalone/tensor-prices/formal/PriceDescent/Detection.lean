module

public import PriceDescent.Columns
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.WittVector.Domain

/-! A lower degree obstruction in the residue field. A witness over the
Witt ring yields an exact integral relation before a circle character
is selected, so no choice of local phases can reduce the indicated degree. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {R K : Type*} [CommRing R] [Field K] {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Apply the residue map to every coefficient and evaluate against a function. -/
def pairing (e : R →+* K) (f : G → K) : Table R G →+ K :=
  (Finsupp.linearCombination K f).toAddMonoidHom.comp
    (coeffAddEquiv.toAddMonoidHom.comp (mapRingHom G e).toAddMonoidHom)

theorem pairing_pt (e : R →+* K) (f : G → K) (v : G) :
    pairing e f (pt R v) = f v := by
  change Finsupp.linearCombination K f (mapRingHom G e (pt R v)).coeff = _
  rw [pt,mapRingHom_single,map_one,coeff_single,Finsupp.linearCombination_single,one_smul]

theorem pairing_scale (e : R →+* K) (f : G → K) (c : R) (x : Table R G) :
    pairing e f (c • x) = e c * pairing e f x := by
  change Finsupp.linearCombination K f (mapRingHom G e (c • x)).coeff =
    e c * Finsupp.linearCombination K f (mapRingHom G e x).coeff
  rw [scalar_change,coeff_smul,map_smul,smul_eq_mul]

theorem pairing_int (e : R →+* K) (f : G → K) (x : Table ℤ G) :
    pairing e f (mapRingHom G (Int.castRingHom R) x) = eval f x := by
  induction x using table_ind with
  | point v =>
    rw [eval_pt,pt,mapRingHom_single,map_one]
    exact pairing_pt e f v
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul a x hx =>
    rw [scalar_change,pairing_scale,hx,Int.coe_castRingHom,map_intCast,map_smul,
      zsmul_eq_mul]

theorem integral_detection [Fintype G] [Module.IsTorsionFree ℤ R] {ι : Type*}
    (e : R →+* K) (L : ι → G →+ H) (f : G → K)
    {n : ℕ} (hn : 0 < n) {x : Table R G} (hx : x ∈ aug R G ^ n)
    (hb : ∀ i, push R (L i) x = 0) (h : pairing e f x ≠ 0) :
    ∃ w ∈ aug ℤ G ^ n, (∀ i, push ℤ (L i) w = 0) ∧ eval f w ≠ 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m,c,w,hpow,hbal,rfl⟩ := balanced_power_columns L hx hb
  by_contra! hnone
  apply h
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pairing_scale,pairing_int,hnone _ (hpow i) (hbal i),mul_zero]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Choose an additive phase which is nontrivial on one prescribed nonzero value. -/
theorem separating_character (y : K) (hy : y ≠ 0) :
    ∃ ψ : K →+ UnitAddCircle, ψ y = ZMod.toAddCircle (1 : ZMod p) := by
  let e := ZMod.castHom (dvd_refl p) K
  let j := (AddMonoidHom.mulLeft y).comp e.toAddMonoidHom
  let t : ZMod p →+ UnitAddCircle := ZMod.toAddCircle
  have hk : j.toIntLinearMap.ker ≤ t.toIntLinearMap.ker := by
    intro x hx
    have h : y * e x = 0 := LinearMap.mem_ker.mp hx
    have h0 : x = 0 :=
      ZMod.castHom_injective K ((mul_eq_zero.mp h).resolve_left hy |>.trans (map_zero e).symm)
    rw [h0]
    exact Submodule.zero_mem _
  obtain ⟨u,hu⟩ := OrderedPhases.extend _ _ hk
  refine ⟨u.toAddMonoidHom,?_⟩
  have h := hu 1
  change u (y * e 1) = t 1 at h
  rw [map_one,mul_one] at h
  exact h

theorem eval_character (ψ : K →+ UnitAddCircle) (f : G → K) (x : Table ℤ G) :
    eval (ψ ∘ f) x = ψ (eval f x) := by
  have he : eval (ψ ∘ f) = ψ.toIntLinearMap.comp (eval f) := by
    apply eval_ext
    intro v
    rw [LinearMap.comp_apply,eval_pt]
    rfl
  rw [he]
  rfl

/-- Nonvanishing of the residue test obstructs every lower degree representative
of some p-th-root phase. The local corrections may be arbitrary circle phases. -/
theorem witt_no_lower_degree [Fintype G] {ι : Type*} [Fintype ι]
    (L : ι → G →+ H) (f : G → K) {n : ℕ} (hn : 0 < n)
    {x : Table (WittVector p K) G} (hx : x ∈ aug (WittVector p K) G ^ n)
    (hb : ∀ i, push (WittVector p K) (L i) x = 0)
    (h : pairing WittVector.constantCoeff f x ≠ 0) :
    ∃ ψ : K →+ UnitAddCircle, (∀ v, p • ψ v = 0) ∧
      ¬ ∃ g, Local L g ∧ DegreeLT n ((ψ ∘ f)-g) := by
  let : CharZero (WittVector p K) := charZero_of_injective_ringHom (witt_int_injective K)
  obtain ⟨w,hw,hbal,hval⟩ := integral_detection _ L f hn hx hb h
  obtain ⟨ψ,hψ⟩ := separating_character (eval f w) hval
  refine ⟨ψ,fun v => ?_,fun hrep => ?_⟩
  · rw [← map_nsmul,nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul,map_zero]
  · have h0 := (representative_iff L (ψ ∘ f)).mp hrep w hw hbal
    rw [eval_character,hψ,ZMod.toAddCircle_eq_zero] at h0
    exact one_ne_zero h0

end PhasePrices.Polar
