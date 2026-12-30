module

public import PhaseRigidity.Decode

@[expose] public section

/-!
# Recovering the scalar column alignment on one component

The selected output map is not assumed linear. Its measured coordinates
are linear and it vanishes under every functional that vanishes on all
outputs of the component. This suffices for assembly on the full code.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type*}
variable [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]

def Extracted (L : J → X →ₗ[ZMod p] ZMod p) (M : J → Y →ₗ[ZMod p] ZMod p)
    (S : (I → X) → I → Y) : Prop :=
  ∃ (D : X → Y) (c : J → ZMod p), (∀ k, c k ≠ 0) ∧
    (∀ k x, M k (D x) = c k * L k x) ∧
    ∀ ℓ : Y →ₗ[ZMod p] ZMod p, (∀ u i, ℓ (S u i) = 0) → ∀ x, ℓ (D x) = 0

namespace Decode

variable {L : J → X →ₗ[ZMod p] ZMod p} {M : J → Y →ₗ[ZMod p] ZMod p}
  {S : (I → X) → I → Y} {e : J → (I → ZMod p) → I → ZMod p} [Nonempty I]

omit [Nonempty I] in
theorem at_scalar (h : Decode L M S e) (k : J) (a : I → ZMod p) (i : I) (x : X) :
    M k (S (fun t => a t • x) i) = e k (L k x • a) i := by
  have he : project L k (fun t => a t • x) = L k x • a := by ext t; simp [project,mul_comm]
  exact congrFun ((h.law k _).trans (congrArg _ he)) i

theorem extract_wired [Nonempty J] (h : Decode L M S e) (hw : Wiring L) :
    Extracted L M S := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨i,a,ha⟩ := h.select j
  refine ⟨fun x => S (fun t => a t • x) i,fun k => e k a i,h.nonzero hw ha,?_,?_⟩
  · intro k x
    rw [h.at_scalar,Relabel.alphabet_smul (h.add_of_circuit (hw.1 k)),Pi.smul_apply,
      smul_eq_mul,mul_comm]
  exact fun _ hz _ => hz _ _

/-- In rank one the input permutations can be genuinely nonlinear.
A single point on the component suffices to recover all ratios. -/
theorem extract_thin [Finite J] (h : Decode L M S e) (hc : Connected L)
    {j : J} (hj : Function.Injective (L j)) (hn : L j ≠ 0) : Extracted L M S := by
  obtain ⟨i,a,ha⟩ := h.select j
  obtain ⟨u,hu⟩ := (LinearMap.surjective_iff_ne_zero.mpr hn) 1
  let y := S (fun t => a t • u) i
  have hy : M j y ≠ 0 := by
    unfold y
    rwa [h.at_scalar,hu,one_smul]
  have hym (k : J) : M k y ≠ 0 := by
    by_cases he : j = k
    · subst k
      exact hy
    obtain ⟨C,hC,hjC,hkC⟩ := hc j k he
    intro hz
    apply hy
    apply h.force j _ (hC.forces hjC)
    intro l hl
    by_cases he' : l = k
    · subst l
      exact hz
    have heq : L l u = 0 := by
      obtain ⟨z,hz',hz0⟩ := hC.essential hjC hkC he
      have ht : L j z • u = z := hj (by simp [hu])
      have hv := hz0 l hl he'
      rw [← ht,map_smul,smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left hz'
    unfold y
    rw [h.at_scalar,heq,zero_smul,h.zero]
    rfl
  have hlu (k : J) : L k u ≠ 0 := by
    intro hz
    apply hym k
    unfold y
    rw [h.at_scalar,hz,zero_smul,h.zero]
    rfl
  refine ⟨fun x => L j x • y,fun k => M k y / L k u,
    fun k => div_ne_zero (hym k) (hlu k),?_,?_⟩
  · intro k x
    have he : L k x = L j x * L k u := by
      have hh : L j x • u = x := hj (by simp [hu])
      exact (congrArg (L k) hh).symm.trans (map_smul _ _ _)
    rw [map_smul,smul_eq_mul,he]
    field_simp [hlu k]
  intro ℓ hz x
  rw [map_smul,show ℓ y = 0 from hz _ _,smul_zero]

end Decode

end PhaseRigidity
