import PeakFlat.Bridge.ScaledAction
import PeakFlat.DiscreteLogarithmicClock

/-! A finite-dimensional similarity semigroup with relatively separated
positive maps embeds as a group of right quotients. The whole group has
only finitely many elements in each compact interval of log scales. -/

noncomputable section
namespace PeakBridge.ScaledAction
open Set PeakFlat.DiscreteLogarithmicClock

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (A : ScaledAction G V)

theorem common_right_multiple (S : Submonoid G) {B : ℝ} (hB : 0 < B)
    (hsep : ∀ g ∈ S, ∀ h ∈ S, A.Near B g h → g=h)
    (g h : G) (hg : g ∈ S) (hh : h ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S, g*x=h*y := by
  obtain ⟨k,hk,he⟩ := A.powers_meet S hB hsep _ _ (S.mul_mem hg hh) (S.mul_mem hh hg)
    (by rw [map_mul,map_mul,mul_comm])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc h] at he
  exact ⟨_, S.mul_mem hh (S.pow_mem (S.mul_mem hg hh) j), _,
    S.mul_mem hg (S.pow_mem (S.mul_mem hh hg) j), he⟩

theorem clear_denominator (S : Submonoid G)
    (hgen : Subgroup.closure (S:Set G)=⊤)
    {B : ℝ} (hB : 0 < B) (hsep : ∀ g ∈ S, ∀ h ∈ S, A.Near B g h → g=h)
    (g : G) : ∃ d ∈ S, g*d ∈ S := by
  have hg : g ∈ Subgroup.closure (S:Set G) := hgen.symm ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1,S.one_mem,by rw [mul_one]; exact hx⟩
  | one => exact ⟨1,S.one_mem,S.mul_mem S.one_mem S.one_mem⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,hxa⟩ := hx
    obtain ⟨b,hb,hyb⟩ := hy
    obtain ⟨u,hu,v,hv,he⟩ := A.common_right_multiple S hB hsep _ _ hyb ha
    refine ⟨_,S.mul_mem hb hu,?_⟩
    rw [mul_assoc,← mul_assoc y,he,← mul_assoc]
    exact S.mul_mem hxa hv
  | inv x _ hx =>
    obtain ⟨a,ha,hxa⟩ := hx
    exact ⟨_,hxa,by rw [inv_mul_cancel_left]; exact ha⟩

theorem group_separated (S : Submonoid G) (hgen : Subgroup.closure (S:Set G)=⊤)
    {B : ℝ} (hB : 0 < B) (hsep : ∀ g ∈ S, ∀ h ∈ S, A.Near B g h → g=h)
    (g h : G) (hn : A.Near B g h) : g=h := by
  obtain ⟨d,hd,hgd⟩ := A.clear_denominator S hgen hB hsep (g*h⁻¹)
  have hn' := A.near_right hB (A.near_right hB hn h⁻¹) d
  rw [mul_inv_cancel,one_mul] at hn'
  have he := hsep _ hgd d hd hn'
  apply mul_inv_eq_one.mp
  exact mul_right_cancel (he.trans (one_mul d).symm)

theorem finite_interval {B : ℝ} (hB : 0 < B)
    (hsep : ∀ g h, A.Near B g h → g=h) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    {g | a ≤ A.scale g ∧ A.scale g ≤ b}.Finite := by
  rw [← Set.finite_coe_iff]
  by_contra! h
  let P := {g | a ≤ A.scale g ∧ A.scale g ≤ b}
  haveI : Infinite P := h
  obtain ⟨i,j,hij,hn⟩ := A.near_of_infinite hB ha (b:=b) (fun i : P => i.val)
    (fun i => i.property)
  exact hij (Subtype.ext (hsep _ _ hn))

def logScale : G →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (-Real.log (A.scale g))
  map_one' := by
    change Multiplicative.ofAdd (-Real.log (A.scale 1)) = Multiplicative.ofAdd 0
    rw [map_one,Real.log_one,neg_zero]
  map_mul' := by
    intro g h
    change Multiplicative.ofAdd (-Real.log (A.scale (g*h))) =
      Multiplicative.ofAdd (-Real.log (A.scale g) + -Real.log (A.scale h))
    rw [map_mul,Real.log_mul (A.pos g).ne' (A.pos h).ne']
    congr 1
    ring

omit [FiniteDimensional ℝ V] in
theorem recover_scale (g : G) : Real.exp (-(Multiplicative.toAdd (A.logScale g))) = A.scale g := by
  change Real.exp (- -Real.log (A.scale g))=_
  rw [neg_neg,Real.exp_log (A.pos _)]

theorem discrete_log {B : ℝ} (hB : 0 < B) (hsep : ∀ g h, A.Near B g h → g=h) :
    DiscreteTopology (logRange A.logScale) := by
  let R := logRange A.logScale
  let u : G → R := fun g => ⟨Multiplicative.toAdd (A.logScale g),⟨g,rfl⟩⟩
  let H := {g | Real.exp (-1) ≤ A.scale g ∧ A.scale g ≤ Real.exp 1}
  have hH : H.Finite := A.finite_interval hB hsep (Real.exp_pos (-1)) (Real.exp 1)
  let U : Set R := {r | (r:ℝ) ∈ Ioo (-1) 1}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hsub : U ⊆ u '' H := by
    rintro ⟨r,g,rfl⟩ h
    change -1 < Multiplicative.toAdd (A.logScale g) ∧
      Multiplicative.toAdd (A.logScale g) < 1 at h
    refine ⟨g,?_,rfl⟩
    change Real.exp (-1) ≤ A.scale g ∧ A.scale g ≤ Real.exp 1
    rw [← A.recover_scale]
    exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩
  have hu := (hH.image u).subset hsub
  have h₀ : (0:R) ∈ U := by
    change (-1:ℝ) < 0 ∧ (0:ℝ)<1
    norm_num
  have he : U \ (U \ {0}) = ({0}:Set R) := by
    ext r
    by_cases hr : r=0
    · simp [hr,h₀]
    · simp [hr]
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have hv : (U \ {0}).Finite := hu.subset (fun _ h => h.1)
  rw [← he]
  exact hU.sdiff hv.isClosed

end PeakBridge.ScaledAction
