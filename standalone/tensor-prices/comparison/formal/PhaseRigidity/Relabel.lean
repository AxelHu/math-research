module

public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import PhaseRigidity.Circle
public import PhaseDetection.Circuits

@[expose] public section

/-!
# Exact alphabet relabelings of one connected component

On a circuit of length at least three, an arbitrary centered alphabet
permutation must preserve addition. Pairwise circuit propagation then
identifies the matrices, including on parallel columns.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime] {I J Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]

def project (L : J → Y →ₗ[ZMod p] ZMod p) (j : J) (x : I → Y) : I → ZMod p :=
  fun i => L j (x i)

theorem project_add (L : J → Y →ₗ[ZMod p] ZMod p) (j : J) (x y : I → Y) :
    project L j (x+y) = project L j x + project L j y := by
  ext i
  simp [project]

structure Relabel (L : J → Y →ₗ[ZMod p] ZMod p) (S : (I → Y) → I → Y)
    (e : J → (I → ZMod p) → I → ZMod p) : Prop where
  zero : ∀ j, e j 0 = 0
  inj : ∀ j, Function.Injective (e j)
  law : ∀ j x, project L j (S x) = e j (project L j x)

namespace Relabel

variable {L : J → Y →ₗ[ZMod p] ZMod p} {S : (I → Y) → I → Y}
variable {e : J → (I → ZMod p) → I → ZMod p}

theorem add_of_circuit (h : Relabel L S e) {j : J} (ha : AddColumn L j)
    (a b : I → ZMod p) : e j (a+b) = e j a + e j b := by
  obtain ⟨T,hf,k,l,hkl,hk,hl⟩ := ha
  obtain ⟨x,hx,hx0⟩ := hk.unit
  obtain ⟨y,hy,hy0⟩ := hl.unit
  let u (i : I) := a i • x
  let v (i : I) := b i • y
  have hu : project L j u = a := by ext i; simp [project,u,hx]
  have hv : project L j v = b := by ext i; simp [project,v,hy]
  have he (m : J) (hm : m ∈ T) :
      project L m (S (u+v)) = project L m (S u) + project L m (S v) := by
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
  have heq : project L j (S (u+v)) = project L j (S u) + project L j (S v) := by
    funext i
    have hz : L j (S (u+v) i - (S u i + S v i)) = 0 := by
      apply hf
      intro m hm
      rw [map_sub,map_add,sub_eq_zero]
      exact congrFun (he m hm) i
    rw [map_sub,map_add,sub_eq_zero] at hz
    exact hz
  rwa [h.law,h.law,h.law,project_add,hu,hv] at heq

theorem add_of_map (h : Relabel L S e) (ha : ∀ x y, S (x+y) = S x + S y)
    (hn : ∀ j, L j ≠ 0) (j : J) (a b : I → ZMod p) : e j (a+b) = e j a + e j b := by
  obtain ⟨u,hu⟩ := (LinearMap.surjective_iff_ne_zero.mpr (hn j)) 1
  have hv (x : I → ZMod p) : project L j (fun i => x i • u) = x := by
    ext i
    simp [project,hu]
  have hx := h.law j ((fun i => a i • u) + (fun i => b i • u))
  rw [ha,project_add,h.law,h.law,project_add,hv,hv] at hx
  exact hx.symm

theorem alphabet_smul {u : (I → ZMod p) → I → ZMod p}
    (ha : ∀ x y, u (x+y) = u x + u y) (c : ZMod p) (x : I → ZMod p) :
    u (c • x) = c • u x := by
  funext i
  exact prime_smul (fun t => u t i) (fun v w => congrFun (ha v w) i) c x

theorem equal [Finite J] (h : Relabel L S e) (hc : Connected L)
    (ha : ∀ j a b, e j (a+b) = e j a + e j b) (j k : J) : e j = e k := by
  by_cases he : j = k
  · rw [he]
  obtain ⟨C,hc,hj,hk⟩ := hc j k he
  obtain ⟨u,hu,hu0⟩ := (hc.essential hj hk he).unit
  funext a
  let x (i : I) := a i • u
  have hp (l : J) : project L l x = L l u • a := by
    ext i
    simp [project,x,mul_comm]
  have ht (l : J) (hl : l ∈ C \ {j}) :
      project L l (S x) = L l u • e k a := by
    rw [h.law,hp]
    by_cases hle : l = k
    · subst l
      exact alphabet_smul (ha k) _ _
    rw [hu0 l hl hle,zero_smul,zero_smul,h.zero]
  have h0 : project L j (S x) = e k a := by
    funext i
    have hz : L j (S x i - e k a i • u) = 0 := by
      apply hc.forces hj
      intro l hl
      rw [map_sub,map_smul,smul_eq_mul,mul_comm,sub_eq_zero]
      exact congrFun (ht l hl) i
    rw [map_sub,map_smul,smul_eq_mul,hu,mul_one,sub_eq_zero] at hz
    exact hz
  rwa [h.law,hp,hu,one_smul] at h0

theorem matrix [Finite J] [Nonempty J] [Fintype I] [DecidableEq I]
    (h : Relabel L S e) (hc : Connected L)
    (ha : ∀ j a b, e j (a+b) = e j a + e j b) :
    ∃ U : Matrix I I (ZMod p), IsUnit U ∧ ∀ j, e j = U.mulVec := by
  obtain ⟨j⟩ := ‹Nonempty J›
  let m : (I → ZMod p) →ₗ[ZMod p] I → ZMod p :=
    { toFun := e j
      map_add' := ha j
      map_smul' := alphabet_smul (ha j) }
  have he : m.toMatrix'.mulVec = e j := funext fun x => LinearMap.toMatrix'_mulVec m x
  exact ⟨m.toMatrix', Matrix.mulVec_injective_iff_isUnit.mp (he.symm ▸ h.inj j),
    fun k => (h.equal hc ha k j).trans he.symm⟩

end Relabel

end PhaseRigidity
