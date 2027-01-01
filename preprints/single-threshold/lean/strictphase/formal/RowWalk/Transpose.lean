import RowWalk.Heights
import RowWalk.Directions

/-! # Strong irreducibility for transposes and probability rescalings -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Cover

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*}
    {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
open Irreducible
variable {F : Set (Submodule ℝ V)}
open scoped InnerProductSpace

omit [FiniteDimensional ℝ V] in
theorem covered_by_one (hf : F.Finite) {W : Submodule ℝ V} (h : (W : Set V) ⊆ covered F) :
    ∃ U ∈ F, W ≤ U := by
  induction F,hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨_,hm,_⟩ := h W.zero_mem
    exact False.elim hm
  | @insert U F _ hf ih =>
    by_cases hh : (W : Set V) ⊆ covered F
    · obtain ⟨Z,hz,hw⟩ := ih hh
      exact ⟨Z,Set.mem_insert_of_mem U hz,hw⟩
    obtain ⟨x,hx,hout⟩ := Set.not_subset.mp hh
    refine ⟨U,Set.mem_insert U F,fun y hy ↦ ?_⟩
    have hu : x ∈ U := by
      obtain ⟨Z,hz,hm⟩ := h hx
      rcases Set.mem_insert_iff.mp hz with rfl | h'
      · exact hm
      · exact False.elim (hout ⟨Z,h',hm⟩)
    let J := fun Z : Submodule ℝ V ↦ {t : ℝ | y + t • x ∈ Z}
    have hj (Z : Submodule ℝ V) (hz : Z ∈ F) : (J Z).Finite := by
      apply Set.Subsingleton.finite
      intro r hr s hs
      by_contra ne
      have hab : (r-s) • x ∈ Z := by
        rw [sub_smul]
        simpa only [add_sub_add_left_eq_sub] using Z.sub_mem
          (show y + r • x ∈ Z from hr) (show y + s • x ∈ Z from hs)
      exact hout ⟨Z,hz,(Z.smul_mem_iff (sub_ne_zero.mpr ne)).mp hab⟩
    obtain ⟨t,ht⟩ := (hf.biUnion hj).exists_notMem
    obtain ⟨Z,hz,hm⟩ := h (W.add_mem hy (W.smul_mem t hx))
    rcases Set.mem_insert_iff.mp hz with rfl | hh'
    · simpa only [add_sub_cancel_right] using Z.sub_mem hm (Z.smul_mem t hu)
    · exact False.elim (ht (Set.mem_iUnion₂.mpr ⟨Z,hh',hm⟩))

def dimensionOf (W : Submodule ℝ V) := Module.finrank ℝ W

omit [FiniteDimensional ℝ V] in
theorem move_rank (B : Action V) (W : Submodule ℝ V) :
    dimensionOf (W.map B.toLinearMap) = dimensionOf W :=
  (W.equivMapOfInjective B.toLinearMap B.injective).finrank_eq.symm

theorem top_members (hf : F.Finite) {U : Submodule ℝ V} (hu : U ∈ F)
    (h₀ : U ≠ ⊥) :
    ∃ (G : Set (Submodule ℝ V)), G ⊆ F ∧ G.Nonempty ∧
      (∀ W ∈ G, W ≠ ⊥) ∧
      ∀ B : Action V, MapsTo B (covered F) (covered F) →
      ∀ Z ∈ G, ∃ Y ∈ G, Y.map B.toLinearMap = Z := by
  obtain ⟨D,hD,hd⟩ := hf.toFinset.exists_max_image dimensionOf ⟨U,hf.mem_toFinset.mpr hu⟩
  let G := {W ∈ F | dimensionOf W = dimensionOf D}
  have hs : G ⊆ F := fun _ hw ↦ hw.1
  have hi : G.Finite := hf.subset hs
  have hi' : D ∈ G := ⟨hf.mem_toFinset.mp hD,rfl⟩
  have hm (W) (hw : W ∈ F) := hd W (hf.mem_toFinset.mpr hw)
  refine ⟨G,hs,⟨D,hi'⟩,?_,?_⟩
  · intro W hw hW
    have he := (hm U hu).trans_eq hw.2.symm
    rw [hW] at he
    exact h₀ (Submodule.eq_of_le_of_finrank_eq bot_le
      (le_antisymm (Submodule.finrank_mono bot_le) he)).symm
  intro B hb
  have step (Y : G) : Y.val.map B.toLinearMap ∈ G := by
    obtain ⟨Z,hz,hy⟩ := covered_by_one hf (W := Y.val.map B.toLinearMap) (by
      rintro _ ⟨y,hy,rfl⟩
      exact hb ⟨Y.val,Y.property.1,hy⟩)
    have eq : dimensionOf (Y.val.map B.toLinearMap) = dimensionOf D := (move_rank _ _).trans Y.property.2
    have hEq := Submodule.eq_of_le_of_finrank_eq hy
      (le_antisymm (Submodule.finrank_mono hy) ((hm _ hz).trans_eq eq.symm))
    exact ⟨hEq.symm ▸ hz,eq⟩
  let g : G → G := fun Y ↦ ⟨_,step Y⟩
  have hinj : Function.Injective g := fun _ _ he ↦ Subtype.ext
    (Submodule.map_injective_of_injective B.injective (congrArg Subtype.val he))
  letI : Finite G := hi
  intro Z hz
  obtain ⟨Y,hY⟩ := Finite.surjective_of_injective hinj ⟨Z,hz⟩
  exact ⟨Y.val,Y.property,congrArg Subtype.val hY⟩

end Cover

section Dual

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*}
    {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
open Irreducible
open scoped InnerProductSpace

theorem transpose_strong {D : L → Module.End ℝ V}
    (hd : Strong D) (h : ∀ i y x, inner ℝ (T i y) x = inner ℝ y (D i x)) :
    Strong (plain T) := by
  intro F hf hp hi v hv
  by_contra hn
  obtain ⟨U,hu,hv⟩ := hv
  obtain ⟨G,sub,⟨W,hw⟩,hb,pre⟩ := top_members hf hu (U.ne_bot_iff.mpr ⟨_,hv,hn⟩)
  let H := (fun Z : Submodule ℝ V ↦ Zᗮ) '' G
  have hfin : H.Finite := (hf.subset sub).image _
  have htop : ∀ Z ∈ H, Z ≠ ⊤ := by
    rintro _ ⟨Y,hy,rfl⟩ he
    exact hb _ hy ((Y.orthogonal_eq_top_iff).mp he)
  have hm : ∀ i, MapsTo (D i) (covered H) (covered H) := by
    rintro i x ⟨_,⟨Z,hz,rfl⟩,hx⟩
    obtain ⟨Y,hy,hY⟩ := pre (T i) (hi i) _ hz
    refine ⟨Yᗮ,⟨Y,hy,rfl⟩,(Y.mem_orthogonal _).mpr ?_⟩
    intro y hyp
    rw [← h]
    apply (Z.mem_orthogonal _).mp hx
    rw [← hY]
    exact Submodule.mem_map.mpr ⟨y,hyp,rfl⟩
  have hw' : Wᗮ ≠ ⊥ := fun he ↦ hp W (sub hw) (Submodule.orthogonal_eq_bot_iff.mp he)
  obtain ⟨x,hx,hne⟩ := Wᗮ.ne_bot_iff.mp hw'
  exact hne (hd H hfin htop hm x ⟨Wᗮ,⟨W,hw,rfl⟩,hx⟩)

variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}

/-- The column action in the hypotheses. -/
def forward (r : ℕ) (B : InvertibleMatrix I) : Module.End ℝ (Exterior I r) :=
  (compound r B.val).toEuclideanLin

theorem row_strong (A : L → InvertibleMatrix I)
    (h : Strong (fun i ↦ forward r (A i))) :
    Strong (plain (rowAction r A)) := by
  apply transpose_strong h
  intro i y x
  change inner ℝ ((compound r (A i).valᵀ).toEuclideanLin y) x = _
  rw [realize_inner,← compound_transpose,transpose_transpose]
  rfl

lemma op_dual (B : Module.End ℝ V) : op (LinearMap.adjoint B) = op B :=
  (congrArg (fun C : V →L[ℝ] V ↦ ‖C‖) (LinearMap.adjoint_toContinuousLinearMap B)).trans
    (ContinuousLinearMap.adjoint.norm_map _)

theorem op_pull (r : ℕ) (B : InvertibleMatrix I) : op (pull r B) = op (forward r B) := by
  rw [pull,compound_transpose,← star_eq,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact op_dual _

theorem log_forward (r : ℕ) (A : L → InvertibleMatrix I) (w : Word L n) :
    logOp (rowAction r A) w = log (op (forward r (matrices A w))) := by
  rw [logOp,walk_matrix,op_pull]

omit [LinearOrder I] in
theorem proper_dim (hr : 0 < r) (hu : r < Fintype.card I) :
    1 < Module.finrank ℝ (Exterior I r) := by
  change 1 < Module.finrank ℝ (EuclideanSpace ℝ (Sets I r))
  rw [finrank_euclideanSpace,← Nat.card_eq_fintype_card]
  change 1 < Nat.card (powersetCard I r)
  rw [Set.powersetCard.card,Nat.card_eq_fintype_card]
  exact (Nat.lt_of_lt_of_le (by omega : 1 < r + 1) (by
      rw [← Nat.choose_succ_self_right r]
      exact Nat.choose_le_choose r hu))

end Dual

section Rescale

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}
open Irreducible

def paid (p : Measure L) (T : L → Action V) (i : L) :=
  (p.real {i})⁻¹ • plain T i

omit [FiniteDimensional ℝ V] in
lemma paid_strong (hp : ∀ i, 0 < p.real {i}) (h : Strong (plain T)) :
    Strong (paid p T) := by
  intro F hf hu hi
  apply h F hf hu
  intro i v hv
  obtain ⟨W,hw,hm⟩ := hi i hv
  refine ⟨W,hw,?_⟩
  have hx := W.smul_mem (p.real {i}) hm
  rw [paid,LinearMap.smul_apply,smul_smul,mul_inv_cancel₀ (hp i).ne',one_smul] at hx
  exact hx

omit [FiniteDimensional ℝ V] in
lemma paid_scale (hp : ∀ i, 0 < p.real {i}) (T : L → Action V) (w : List L) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, product (paid p T) w x = a • product (plain T) w x := by
  induction w with
  | nil => exact ⟨1,zero_lt_one,fun x ↦ (one_smul ℝ x).symm⟩
  | cons i w ih =>
    obtain ⟨a,ha,h⟩ := ih
    refine ⟨(p.real {i})⁻¹ * a,mul_pos (inv_pos.mpr (hp i)) ha,fun x ↦ ?_⟩
    rw [Irreducible.product,Irreducible.product,LinearMap.comp_apply,LinearMap.comp_apply,
      h,map_smul,paid,LinearMap.smul_apply,smul_smul,mul_comm a]

omit [FiniteDimensional ℝ V] in
theorem paid_limit (hp : ∀ i, 0 < p.real {i}) (h : RankOneLimit (plain T)) :
    RankOneLimit (paid p T) := by
  obtain ⟨w,c,f,z,hc,hf,hz,hr⟩ := h
  choose a ha ht using fun n ↦ paid_scale hp T (w n)
  refine ⟨w,fun k ↦ c k / a k,f,z,fun k ↦ div_pos (hc k) (ha k),hf,hz,fun x ↦ ?_⟩
  refine (hr x).congr' ?_
  filter_upwards with k
  rw [ht,smul_smul,div_mul_cancel₀ _ (ha k).ne']

theorem Motion.paid_act (h : Motion T u step) (hp : ∀ i, 0 < p.real {i}) (s : S) (i : L) :
    paid p T i (u s) = Real.exp (increment p T u s i) • u (step s i) := by
  rw [increment,Real.exp_sub,Real.exp_log (norm_pos _ (h.unit s)),Real.exp_log (hp i)]
  change (p.real {i})⁻¹ • T i (u s) = _
  conv_lhs => rw [h.act,smul_smul]
  rw [div_eq_inv_mul]

end Rescale

end RowWalk
end
