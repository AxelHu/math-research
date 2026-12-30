module

public import PhaseRigidity.Relabel

@[expose] public section

/-!
# Column permutations between different linear supports

Forcing relations transport separately from the readout coefficients.
Circuit addition only uses the forcing implication on the target and
the two deletion witnesses on the source.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type*}
variable [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]

structure Decode (L : J → X →ₗ[ZMod p] ZMod p) (M : J → Y →ₗ[ZMod p] ZMod p)
    (S : (I → X) → I → Y) (e : J → (I → ZMod p) → I → ZMod p) : Prop where
  zero : ∀ j, e j 0 = 0
  inj : ∀ j, Function.Injective (e j)
  law : ∀ j x, project M j (S x) = e j (project L j x)
  force : ∀ j C, Forces L j C → Forces M j C

namespace Decode

variable {L : J → X →ₗ[ZMod p] ZMod p} {M : J → Y →ₗ[ZMod p] ZMod p}
  {S : (I → X) → I → Y} {e : J → (I → ZMod p) → I → ZMod p}

theorem add_of_circuit (h : Decode L M S e) {j : J} (ha : AddColumn L j)
    (a b : I → ZMod p) : e j (a+b) = e j a + e j b := by
  obtain ⟨T,hf,k,l,hkl,hk,hl⟩ := ha
  obtain ⟨x,hx,hx0⟩ := hk.unit
  obtain ⟨y,hy,hy0⟩ := hl.unit
  let u (i : I) := a i • x
  let v (i : I) := b i • y
  have hu : project L j u = a := by ext i; simp [project,u,hx]
  have hv : project L j v = b := by ext i; simp [project,v,hy]
  have he (m : J) (hm : m ∈ T) :
      project M m (S (u+v)) = project M m (S u) + project M m (S v) := by
    rw [h.law,h.law,h.law,project_add]
    by_cases he : m = k
    · have hz : project L m v = 0 := by
        ext i
        simp [project,v,hy0 m hm (he ▸ hkl)]
      rw [hz,add_zero,h.zero,add_zero]
    have hz : project L m u = 0 := by
      ext i
      simp [project,u,hx0 m hm he]
    rw [hz,zero_add,h.zero,zero_add]
  have heq : project M j (S (u+v)) = project M j (S u) + project M j (S v) := by
    funext i
    have hz : M j (S (u+v) i - (S u i + S v i)) = 0 := by
      apply h.force j T hf
      intro m hm
      rw [map_sub,map_add,sub_eq_zero]
      exact congrFun (he m hm) i
    rw [map_sub,map_add,sub_eq_zero] at hz
    exact hz
  rwa [h.law,h.law,h.law,project_add,hu,hv] at heq


/-- A nonzero slice at a chosen input column remains nonzero at every
linked output column, with a possible change in the scalar argument. -/
theorem propagate (h : Decode L M S e) {j k : J} (hl : Link L j k)
    {a : I → ZMod p} {i : I} (ha : e j a i ≠ 0) :
    ∃ c : ZMod p, e k (c • a) i ≠ 0 := by
  obtain ⟨C,hf,he⟩ := hl
  obtain ⟨x,hx,hx0⟩ := he.unit
  let u (t : I) := a t • x
  have hp (l : J) : M l (S u i) = e l (L l x • a) i := by
    have he : project L l u = L l x • a := by ext t; simp [project,u,mul_comm]
    exact congrFun ((h.law l u).trans (congrArg _ he)) i
  refine ⟨L k x, fun hn => ha ?_⟩
  have hz : M j (S u i) = 0 := by
    apply h.force j C hf
    intro l hl
    rw [hp]
    by_cases he : l = k
    · subst l
      exact hn
    rw [hx0 l hl he,zero_smul,h.zero]
    rfl
  rwa [hp,hx,one_smul] at hz

theorem nonzero (h : Decode L M S e)
    (hw : Wiring L) {j : J} {a : I → ZMod p} {i : I} (ha : e j a i ≠ 0) (k : J) :
    e k a i ≠ 0 := by
  by_cases he : j = k
  · subst k
    exact ha
  obtain ⟨c,hc⟩ := h.propagate (hw.2 j k he) ha
  rw [Relabel.alphabet_smul (h.add_of_circuit (hw.1 k)),Pi.smul_apply] at hc
  intro he
  rw [he,smul_zero] at hc
  exact hc rfl

theorem select [Nonempty I] (h : Decode L M S e) (j : J) :
    ∃ (i : I) (a : I → ZMod p), e j a i ≠ 0 := by
  have hn : e j 1 ≠ 0 := fun hz => one_ne_zero (h.inj j (hz.trans (h.zero j).symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact ⟨i,1,hi⟩

end Decode

end PhaseRigidity
