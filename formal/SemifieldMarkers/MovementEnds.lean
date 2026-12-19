import SemifieldMarkers.CorrelationTools
import SemifieldMarkers.CorrelationTools
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

namespace SemifieldMarkers.MovementEnds

open Module
open scoped Classical

variable {k U V Z W : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [AddCommGroup W] [Module k W]

theorem row_nonsingular (B : V →ₗ[k] V →ₗ[k] W)
    (hB : ∀ v x, v ≠ 0 → x ≠ 0 → B v x ≠ 0)
    (v : V) (hv : v ≠ 0) : Function.Injective (B v) := by
  rw [← LinearMap.ker_eq_bot]
  ext x
  simp only [LinearMap.mem_ker,Submodule.mem_bot]
  exact ⟨fun hx => by_contra fun hn => hB v x hv hn hx,fun hx => by rw [hx,map_zero]⟩

theorem through_range [FiniteDimensional k U] [FiniteDimensional k W]
    (J : U →ₗ[k] V) (B : V →ₗ[k] V →ₗ[k] W)
    (H : Submodule k U) (R : Submodule k W)
    (hd : finrank k W < finrank k H + finrank k R) (x : V) :
    ∃ h : H, h ≠ 0 ∧ B (J h.val) x ∈ R := by
  let C := R.mkQ.comp ((B.flip x).comp (J.comp H.subtype))
  have hdim := R.finrank_quotient_add_finrank
  have hC : LinearMap.ker C ≠ ⊥ := by
    intro hk
    have hi := LinearMap.ker_eq_bot.mp hk
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    omega
  obtain ⟨h,hh,h0⟩ := (LinearMap.ker C).ne_bot_iff.mp hC
  have he : R.mkQ (B (J h.val) x) = 0 := hh
  exact ⟨h,h0,by simpa only [← Submodule.ker_mkQ R,LinearMap.mem_ker] using he⟩

theorem vanishes_on_inverse_ranges [Fintype k] [FiniteDimensional k U] [FiniteDimensional k W]
    (J : U →ₗ[k] V) (B : V →ₗ[k] V →ₗ[k] W)
    (H : Submodule k U) (R : Submodule k W)
    (hd : finrank k W < finrank k H + finrank k R) {n : ℕ} (hn : 0 < n)
    (e : V ≃ₗ[k] (Fin n → k)) (P : MvPolynomial (Fin n) k)
    (hdeg : P.totalDegree < Fintype.card k)
    (hv : ∀ (h : H) (x : V), h ≠ 0 → B (J h.val) x ∈ R → MvPolynomial.eval (e x) P = 0) :
    P = 0 := by
  classical
  by_contra hnP
  have ho (v : Fin n → k) : MvPolynomial.eval v P = 0 := by
    obtain ⟨h,hh,hr⟩ := through_range J B H R hd (e.symm v)
    simpa only [LinearEquiv.apply_symm_apply] using hv h (e.symm v) hh hr
  have hRoot := SemifieldMarkers.CorrelationTools.roots_count hn P hnP
  simp only [ho,Finset.filter_true,Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at hRoot
  have hpow : Fintype.card k ^ n = Fintype.card k ^ (n-1) * Fintype.card k := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n from hn),pow_succ]
  rw [hpow,mul_comm P.totalDegree] at hRoot
  have hpos : 0 < Fintype.card k ^ (n-1) := pow_pos Fintype.card_pos _
  exact (not_le_of_gt hdeg) (Nat.le_of_mul_le_mul_left hRoot hpos)

theorem rectangle_obstruction [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
    (J : U →ₗ[k] V) (T : U →ₗ[k] V) (B : V →ₗ[k] V →ₗ[k] W)
    (H : Submodule k U) (R : Submodule k W)
    (hJ : Function.Injective J) (hT : Function.Injective T)
    (hB : ∀ v x, v ≠ 0 → x ≠ 0 → B v x ≠ 0)
    (hd : finrank k V = finrank k W) (hR : R < ⊤)
    (hProd : ∀ h : H, ∀ y : U, B (J h.val) (T y) ∈ R) :
    finrank k H + finrank k U ≤ finrank k V := by
  obtain ⟨φ,hφ,hφR⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hR inferInstance
  let A : H →ₗ[k] Dual k V :=
    { toFun := fun h => φ.comp (B (J h.val))
      map_add' := by
        intro h j
        ext v
        simp [map_add]
      map_smul' := by
        intro r h
        ext v
        simp [map_smul] }
  have hnA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    ext h
    simp only [LinearMap.mem_ker,Submodule.mem_bot]
    constructor
    · intro hz
      by_contra hh
      have hJ' : J h.val ≠ 0 := by
        intro he
        exact hh (Subtype.ext (hJ (he.trans J.map_zero.symm)))
      have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
        (row_nonsingular B hB _ hJ')
      apply hφ
      ext w
      obtain ⟨v,rfl⟩ := hs w
      exact congrArg (fun f : Dual k V => f v) hz
    · intro e
      simp [e]
  let K := LinearMap.range T
  have hA (h : H) : A h ∈ K.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    obtain ⟨y,rfl⟩ := hv
    have hh : B (J h.val) (T y) ∈ R := hProd h y
    have hm : φ (B (J h.val) (T y)) ∈ R.map φ := Submodule.mem_map_of_mem hh
    simpa [hφR] using hm
  have hle := LinearMap.finrank_le_finrank_of_injective (f := A.codRestrict K.dualAnnihilator hA)
    (fun _ _ e => hnA (congrArg Subtype.val e))
  have hDimensions := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  have hK : finrank k K = finrank k U := (LinearEquiv.ofInjective T hT).finrank_eq.symm
  omega


section BadPairs

variable [Fintype k] {Y I : Type*} [Fintype I]

/-- Two evaluations of the moving filter suffice to witness a
nonconstant coefficient: any exceptional partner has the same
difference of these evaluations. The coefficient or witness
construction itself is a separate premise. -/
theorem bad_pair_bound_from_two_centres {r : ℕ} (hr : 0 < r)
    (c : I → Fin r → k) (hc : Function.Injective c)
    (f : I → Y → k) (y₀ y₁ : Y) (j : I)
    (N D : MvPolynomial (Fin r) k) (d : ℕ)
    (hN : N.totalDegree ≤ d) (hD : D.totalDegree ≤ d)
    (hne : ∀ i, MvPolynomial.eval (c i) D ≠ 0)
    (hF : ∀ i, f i y₁-f i y₀ = MvPolynomial.eval (c i) N / MvPolynomial.eval (c i) D)
    (hVar : ∀ w : k, N-MvPolynomial.C w*D ≠ 0) :
    ((Finset.univ : Finset I).filter (fun i => ∃ v : k, ∀ y, f i y-f j y=v)).card ≤
      d * (Fintype.card k)^(r-1) := by
  let B := (Finset.univ : Finset I).filter (fun i => ∃ v : k, ∀ y, f i y-f j y=v)
  refine CorrelationTools.rational_bad_count hr c hc B N D (f j y₁-f j y₀) d hN hD
      (hVar _) (fun i _ => hne i) ?_
  intro i hi
  obtain ⟨v,hv⟩ := Finset.mem_filter_univ i |>.mp hi
  rw [← hF]
  calc
    f i y₁ - f i y₀ = (f i y₁-f j y₁) - (f i y₀-f j y₀) + (f j y₁-f j y₀) := by ring
    _ = _ := by rw [hv y₁,hv y₀,sub_self,zero_add]

end BadPairs

end SemifieldMarkers.MovementEnds
