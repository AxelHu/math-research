import CutOverlaps.ConformalFlags
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.SimpleModule.Basic

/-! A short form of Burnside's theorem over the complex numbers, using the finite Jacobson density theorem. -/

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

namespace Blocks
variable [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem full [Nontrivial E] (A : Subalgebra ℂ (End ℂ E))
    (moves : ∀ x : E, x ≠ 0 → ∀ y : E, ∃ a ∈ A, a x = y)
    (M : End ℂ E) : M ∈ A := by
  haveI : IsSimpleModule A E := by
    apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
    refine ⟨inferInstance, fun x hx y => ?_⟩
    obtain ⟨a,ha,e⟩ := moves x hx y
    exact ⟨⟨a,ha⟩,e⟩
  have schur (T : End A E) : ∃ c : ℂ, ∀ x : E, T x = c • x := by
    let D : End ℂ E := T.restrictScalars ℂ
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue D
    obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
    have ex : T x = c • x := hx.apply_eq_smul
    refine ⟨c,fun y => ?_⟩
    obtain ⟨a,ha,ey⟩ := moves x hx.2 y
    change (⟨a,ha⟩ : A) • x = y at ey
    rw [←ey,map_smul,ex,smul_comm]
  let N : End (End A E) E := {
    toFun := M
    map_add' := map_add M
    map_smul' := by
      intro T x
      obtain ⟨c,hc⟩ := schur T
      change M (T x) = T (M x)
      rw [hc,hc,map_smul] }
  let b := Module.finBasis ℂ E
  obtain ⟨a,ha⟩ := jacobson_density N (Finset.univ.image b)
  have eq : M = a.val := b.ext fun i =>
    ha _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  exact eq.symm ▸ a.property

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

namespace Blocks

variable [AddCommGroup E] [Module ℂ E]
    {S : Set (End ℂ E)} {V W : Submodule ℂ E} {e A B : End ℂ E}

def Closed (S : Set (End ℂ E)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S

def Stable (S : Set (End ℂ E)) (V : Submodule ℂ E) : Prop :=
  ∀ A ∈ S, ∀ x ∈ V, A x ∈ V

def Fixes (S : Set (End ℂ E)) (V : Submodule ℂ E) : Prop :=
  ∃ e ∈ S, ∀ x ∈ V, e x = x

def Simple (S : Set (End ℂ E)) (V : Submodule ℂ E) : Prop :=
  ∀ W : Submodule ℂ E, W ≤ V → Stable S W → W = ⊥ ∨ W = V

theorem Fixes.sub (h : Fixes S V) (le : W ≤ V) : Fixes S W := by
  obtain ⟨u,hu,id⟩ := h
  exact ⟨u,hu,fun x hx => id x (le hx)⟩

theorem Closed.mul (h : Closed S) (a : A ∈ Submodule.span ℂ S)
    (b : B ∈ Submodule.span ℂ S) : A * B ∈ Submodule.span ℂ S := by
  have ab := Submodule.mul_mem_mul a b
  rw [Submodule.span_mul_span] at ab
  apply Submodule.span_mono _ ab
  rintro _ ⟨u,hu,w,hw,rfl⟩
  exact h u hu w hw

theorem Stable.action (h : Stable S V) (a : A ∈ Submodule.span ℂ S)
    {x : E} (hx : x ∈ V) : A x ∈ V := by
  induction a using Submodule.span_induction with
  | mem u hu => exact h u hu x hx
  | zero => exact V.zero_mem
  | add u v _ _ hu hv => exact V.add_mem hu hv
  | smul c u _ hu => exact V.smul_mem _ hu

def restricted (h : Closed S) (fix : Fixes S V) : Subalgebra ℂ (End ℂ V) where
  carrier := {t | ∃ A ∈ Submodule.span ℂ S, ∀ x : V, (t x : E) = A x}
  add_mem' := by
    rintro a b ⟨A,ha,ea⟩ ⟨B,hb,eb⟩
    refine ⟨A+B,Submodule.add_mem _ ha hb,fun x => ?_⟩
    change (a x:E) + (b x:E) = A x + B x
    rw [ea,eb]
  mul_mem' := by
    rintro a b ⟨A,ha,ea⟩ ⟨B,hb,eb⟩
    refine ⟨A*B,h.mul ha hb,fun x => ?_⟩
    change (a (b x) : E) = A (B x)
    rw [ea,eb]
  algebraMap_mem' := by
    intro c
    obtain ⟨e,he,ee⟩ := fix
    refine ⟨c • e,Submodule.smul_mem _ _ (Submodule.subset_span he),fun x => ?_⟩
    change c • (x:E) = c • e x
    rw [ee x x.property]

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

namespace Blocks

variable [AddCommGroup E] [Module ℂ E]
    {S : Set (End ℂ E)} {V W : Submodule ℂ E} {e A B : End ℂ E}

theorem moves (closed : Closed S) (unit : Fixes S V)
    (stable : Stable S V) (simple : Simple S V)
    (x : V) (ne : x ≠ 0) (y : V) : ∃ a ∈ restricted closed unit, a x = y := by
  let f : End ℂ E →ₗ[ℂ] E := {
    toFun := fun a => a x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let W := (Submodule.span ℂ S).map f
  have le : W ≤ V := by
    rintro _ ⟨a,ha,rfl⟩
    exact stable.action ha x.property
  have invariant : Stable S W := by
    rintro a ha _ ⟨b,hb,rfl⟩
    exact ⟨a*b,closed.mul (Submodule.subset_span ha) hb,rfl⟩
  have mem : (x:E) ∈ W := by
    obtain ⟨e,he,h⟩ := unit
    exact ⟨e,Submodule.subset_span he,h _ x.property⟩
  have same : W = V := (simple W le invariant).resolve_left (fun h => by
    rw [h,Submodule.mem_bot] at mem
    exact ne (Subtype.ext mem))
  have yh : (y:E) ∈ W := same.symm ▸ y.property
  obtain ⟨a,ha,eq⟩ := yh
  exact ⟨a.restrict (fun _ hu => stable.action ha hu),⟨a,ha,fun _ => rfl⟩,Subtype.ext eq⟩

theorem realize [FiniteDimensional ℂ E] (closed : Closed S) (unit : Fixes S V)
    (stable : Stable S V) (simple : Simple S V) (ne : V ≠ ⊥) (M : End ℂ V) :
    ∃ a ∈ Submodule.span ℂ S, ∀ x : V, (M x : E) = a x := by
  haveI : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr ne
  exact full (restricted closed unit) (moves closed unit stable simple) M

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

namespace Blocks
open scoped InnerProductSpace ComplexInnerProductSpace
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set (End ℂ E)} {V W : Submodule ℂ E} {A B : End ℂ E}

def SelfAdjoint (S : Set (End ℂ E)) : Prop :=
  ∀ A ∈ S, LinearMap.adjoint A ∈ S

def project (V : Submodule ℂ E) : End ℂ E := V.starProjection.toLinearMap

theorem project_mem (V : Submodule ℂ E) (x : E) : project V x ∈ V :=
  V.starProjection_apply_mem x

theorem project_fix {x : E} (hx : x ∈ V) : project V x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem project_sq (V : Submodule ℂ E) : project V * project V = project V :=
  LinearMap.ext fun x => project_fix (project_mem _ x)

theorem Stable.complement (stable : Stable S V) (self : SelfAdjoint S) :
    Stable S Vᗮ := by
  intro A ha x hx
  refine (V.mem_orthogonal _).mpr fun y hy => ?_
  rw [←LinearMap.adjoint_inner_left]
  exact (V.mem_orthogonal x).mp hx _ (stable _ (self A ha) y hy)

omit [FiniteDimensional ℂ E] in
theorem Stable.inf (left : Stable S V) (right : Stable S W) : Stable S (V ⊓ W) :=
  fun A ha x hx => ⟨left A ha x hx.1,right A ha x hx.2⟩

theorem project_comm (stable : Stable S V) (self : SelfAdjoint S) (a : A ∈ S) :
    project V * A = A * project V := by
  apply LinearMap.ext
  intro x
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (stable _ a _ (project_mem V x)) ?_
  change A x - A (project V x) ∈ Vᗮ
  rw [←map_sub]
  exact stable.complement self _ a _ (Submodule.sub_starProjection_mem_orthogonal _)

theorem project_sum (le : W ≤ V) :
    project W + project (V ⊓ Wᗮ) = project V := by
  apply LinearMap.ext
  intro x
  have p := Submodule.sub_starProjection_mem_orthogonal (K := V) x
  have q := Submodule.sub_starProjection_mem_orthogonal (K := W) x
  have inW : project V x - project W x ∈ Wᗮ := by
    have h := Wᗮ.sub_mem q (Submodule.orthogonal_le le p)
    change x - project W x - (x - project V x) ∈ Wᗮ at h
    rwa [show x - project W x - (x - project V x) = project V x - project W x by abel] at h
  have eq : project (V ⊓ Wᗮ) x = project V x - project W x := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (show project V x - project W x ∈ V ⊓ Wᗮ from
        ⟨V.sub_mem (project_mem V x) (le (project_mem W x)),inW⟩) ?_
    rw [show x - (project V x - project W x) = (x-project V x)+project W x by abel]
    refine (V ⊓ Wᗮ).orthogonal.add_mem (Submodule.orthogonal_le inf_le_left p) ?_
    apply Submodule.orthogonal_le inf_le_right
    rw [Submodule.orthogonal_orthogonal]
    exact project_mem _ _
  change project W x + project (V ⊓ Wᗮ) x = project V x
  rw [eq]
  abel

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

namespace Blocks
open scoped InnerProductSpace ComplexInnerProductSpace
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set (End ℂ E)} {V W : Submodule ℂ E} {A B : End ℂ E}

structure Slice (S : Set (End ℂ E)) (e P : End ℂ E) : Prop where
  nonzero : P ≠ 0
  square : P * P = P
  support : e * P = P
  commute : ∀ T ∈ S, P * T = T * P
  basis : ∀ T, ∃ a ∈ Submodule.span ℂ S, P * T * P = a * P

variable (closed : Closed S) (self : SelfAdjoint S) {e : End ℂ E} (unit : e ∈ S)

include closed self unit in
theorem single (stable : Stable S V) (simple : Simple S V)
    (ne : V ≠ ⊥) (fix : ∀ x ∈ V, e x = x) : Slice S e (project V) := by
  refine ⟨?_,project_sq V,LinearMap.ext (fun x => fix _ (project_mem V x)),
    fun _ h => project_comm stable self h,?_⟩
  · intro zero
    apply ne
    exact le_bot_iff.mp fun x hx =>
      (project_fix hx).symm.trans (LinearMap.congr_fun zero x)
  intro T
  let M : End ℂ V := V.orthogonalProjection.toLinearMap.comp (T.comp V.subtype)
  obtain ⟨a,ha,eq⟩ := realize closed ⟨e,unit,fix⟩ stable simple ne M
  exact ⟨a,ha,LinearMap.ext fun x => eq ⟨_,project_mem V x⟩⟩

include closed self unit in
theorem decompose (stable : Stable S V) (fix : ∀ x ∈ V, e x = x) :
    ∃ L : List (End ℂ E), L.sum = project V ∧ ∀ P ∈ L, Slice S e P := by
  induction V using WellFounded.induction (measure (fun V : Submodule ℂ E => finrank ℂ V)).wf with
  | h V ih =>
    by_cases bot : V = ⊥
    · subst V
      refine ⟨[],?_,by simp⟩
      ext x
      change 0 = project (⊥ : Submodule ℂ E) x
      symm
      simpa only [Submodule.mem_bot] using project_mem (⊥ : Submodule ℂ E) x
    by_cases simple : Simple S V
    · exact ⟨[project V],by simp,by
        simpa only [List.mem_singleton,forall_eq] using single closed self unit stable simple bot fix⟩
    unfold Simple at simple
    push Not at simple
    obtain ⟨W,le,stable',nonzero,wrong⟩ := simple
    have l : W < V := lt_of_le_of_ne le wrong
    have r : V ⊓ Wᗮ < V := by
      refine lt_of_le_of_ne inf_le_left fun eq => nonzero ?_
      have sub : W ≤ Wᗮ := le_trans le (eq ▸ inf_le_right)
      exact le_bot_iff.mp ((le_inf le_rfl sub).trans W.orthogonal_disjoint.le_bot)
    obtain ⟨A,left,good⟩ := ih W (Submodule.finrank_lt_finrank_of_lt l)
      stable' (fun _ hx => fix _ (le hx))
    obtain ⟨B,right,ok⟩ := ih _ (Submodule.finrank_lt_finrank_of_lt r)
      (stable.inf (stable'.complement self)) (fun _ hx => fix _ hx.1)
    refine ⟨A++B,by rw [List.sum_append,left,right,project_sum le],fun P hm => ?_⟩
    exact (List.mem_append.mp hm).elim (good P) (ok P)

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

namespace Blocks
open scoped InnerProductSpace ComplexInnerProductSpace
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set (End ℂ E)} {V W : Submodule ℂ E} {A B : End ℂ E}

variable {e : End ℂ E}

theorem projector (square : e * e = e) (adj : LinearMap.adjoint e = e) :
    project (LinearMap.range e) = e := by
  apply LinearMap.ext
  intro x
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨x,rfl⟩ ?_
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨y,rfl⟩
  have h : e (e x) = e x := LinearMap.congr_fun square x
  rw [←LinearMap.adjoint_inner_right,adj,map_sub,h,sub_self,inner_zero_right]

theorem split (closed : Closed S) (self : SelfAdjoint S) (unit : e ∈ S)
    (left : ∀ a ∈ S, e * a = a) (adj : LinearMap.adjoint e = e) :
    ∃ L : List (End ℂ E), L.sum = e ∧ ∀ P ∈ L, Slice S e P := by
  have eq (x : E) : e (e x) = e x := LinearMap.congr_fun (left e unit) x
  have stable : Stable S (LinearMap.range e) :=
    fun a ha x _ => ⟨a x,LinearMap.congr_fun (left a ha) x⟩
  obtain ⟨L,h,t⟩ := decompose closed self unit stable (by rintro _ ⟨x,rfl⟩; exact eq x)
  exact ⟨L,h.trans (projector (left e unit) adj),t⟩

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

namespace Blocks
open scoped Matrix
variable [Fintype ι] {S : Set (Op ι)} {e P : Op ι}

abbrev model (ι : Type*) [Fintype ι] :
    Op ι ≃ₗ[ℂ] End ℂ (EuclideanSpace ℂ ι) :=
  Matrix.toEuclideanLin

theorem model_mul (B C : Op ι) :
    model ι (B*C) = model ι B * model ι C := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply]
  simp only [model,Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec_mulVec]

theorem model_adj (B : Op ι) :
    model ι Bᴴ = LinearMap.adjoint (model ι B) :=
  Matrix.toEuclideanLin_conjTranspose_eq_adjoint B

structure Part (S : Set (Op ι)) (e P : Op ι) : Prop where
  nonzero : P ≠ 0
  square : P * P = P
  support : e * P = P
  commute : ∀ T ∈ S, P * T = T * P
  basis : ∀ T, ∃ a ∈ Submodule.span ℂ S, P * T * P = a * P

theorem Part.of_slice (h : Slice (model ι '' S) (model ι e) (model ι P)) : Part S e P := by
  refine ⟨?_,(model ι).injective ?_,(model ι).injective ?_,
    fun T ht => (model ι).injective ?_,?_⟩
  · exact fun zero => h.nonzero (by rw [zero,map_zero])
  · rw [model_mul,h.square]
  · rw [model_mul,h.support]
  · rw [model_mul,model_mul,h.commute _ (mem_image_of_mem _ ht)]
  intro T
  obtain ⟨a,ha,e⟩ := h.basis (model ι T)
  change a ∈ Submodule.span ℂ ((model ι).toLinearMap '' S) at ha
  rw [←Submodule.map_span] at ha
  obtain ⟨b,hb,rfl⟩ := ha
  exact ⟨b,hb,(model ι).injective (by rw [model_mul,model_mul,model_mul]; exact e)⟩

theorem matrix_split (closed : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (self : ∀ A ∈ S, Aᴴ ∈ S) (unit : e ∈ S)
    (left : ∀ A ∈ S, e*A = A) (adj : eᴴ = e) :
    ∃ L : List (Op ι), L.sum = e ∧ ∀ P ∈ L, Part S e P := by
  have hs : Closed (model ι '' S) := by
    rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    exact ⟨A*B,closed A hA B hB,model_mul _ _⟩
  have sy : SelfAdjoint (model ι '' S) := by
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨Aᴴ,self A hA,model_adj A⟩
  obtain ⟨L,hL,all⟩ := split hs sy (mem_image_of_mem _ unit)
    (by rintro _ ⟨A,hA,rfl⟩; rw [←model_mul,left _ hA])
    (by rw [←model_adj,adj])
  refine ⟨L.map (model ι).symm,?_,?_⟩
  · rw [←map_list_sum,hL,LinearEquiv.symm_apply_apply]
  intro X h
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
  apply Part.of_slice
  rw [LinearEquiv.apply_symm_apply]
  exact all _ hP

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

open Matrix
variable [Fintype ι] {k : ℕ} {B C : Op ι} {P : Op (Row ι k)}

theorem SO.right (h : SO B) : B * Bᵀ = 1 := mul_eq_one_comm.mp h.1

theorem SO.tr (h : SO B) : SO Bᵀ := by
  exact ⟨by rw [transpose_transpose,h.right],by rw [det_transpose,h.2]⟩

theorem SO.adj (h : SO B) : SO Bᴴ := by
  refine ⟨?_,by rw [det_conjTranspose,h.2,star_one]⟩
  rw [conjTranspose_transpose,←transpose_conjTranspose,←conjTranspose_mul,h.right,
    conjTranspose_one]

omit [Fintype ι] in
theorem wedge_adj (B : Op ι) (k : ℕ) :
    (wedge B k)ᴴ = wedge Bᴴ k := by
  rw [wedge,wedge,conjTranspose_smul,star_inv₀,star_natCast]
  congr 1
  ext I J
  rw [conjTranspose_apply,table_apply,table_apply,minor,minor,
    ←det_conjTranspose,conjTranspose_submatrix]

namespace Blocks

def system (ι : Type*) [Fintype ι] (k : ℕ) : Set (Op (Row ι k)) :=
  {T | ∃ B : Op ι, SO B ∧ wedge B k = T}

abbrev Piece (P : Op (Row ι k)) : Prop := Part (system ι k) (wedge 1 k) P

theorem splitting (ι : Type*) [Fintype ι] (k : ℕ) :
    ∃ L : List (Op (Row ι k)), L.sum = wedge (1 : Op ι) k ∧ ∀ P ∈ L, Piece P := by
  refine matrix_split ?_ ?_ ⟨1,SO.one,rfl⟩ ?_ ?_
  · rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    exact ⟨A*B,hA.mul hB,wedge_mul _ _ _⟩
  · rintro _ ⟨A,hA,rfl⟩
    exact ⟨Aᴴ,hA.adj,(wedge_adj _ _).symm⟩
  · rintro _ ⟨A,hA,rfl⟩
    rw [←wedge_mul,one_mul]
  · rw [wedge_adj,conjTranspose_one]

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

open Matrix
variable [Fintype ι] {k : ℕ} {B C : Op ι} {P : Op (Row ι k)}

namespace Blocks

def rep (P : Op (Row ι k)) (B : Op ι) := wedge B k * P

theorem Piece.swap (h : Piece P) (b : SO B) :
    P * wedge B k = rep P B :=
  h.commute _ ⟨B,b,rfl⟩

theorem Piece.fix (h : Piece P) : rep P 1 = P := h.support

theorem Piece.after (h : Piece P) (B : Op ι) : rep P B * P = rep P B := by
  rw [rep,mul_assoc,h.square]

theorem Piece.before (h : Piece P) (b : SO B) : P * rep P B = rep P B := by
  change P * (wedge B k * P) = _
  rw [←mul_assoc,h.swap b,h.after]

theorem Piece.product (h : Piece P) (b : SO C) :
    rep P (B*C) = rep P B * rep P C := by
  change wedge (B*C) k * P = wedge B k * P * rep P C
  rw [wedge_mul,mul_assoc,mul_assoc,h.before b]
  rfl

theorem Piece.left (h : Piece P) (b : SO B) :
    rep P Bᵀ * rep P B = P := by
  rw [←h.product b,b.1,h.fix]

theorem Piece.right (h : Piece P) (b : SO B) :
    rep P B * rep P Bᵀ = P := by
  rw [←h.product b.tr,b.right,h.fix]

theorem Piece.nontrivial (h : Piece P) (b : SO B) : rep P B ≠ 0 := by
  intro z
  exact h.nonzero (by rw [←h.left b,z,mul_zero])

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

open Matrix
variable [Fintype ι] {k : ℕ} {B C : Op ι} {P : Op (Row ι k)}

namespace Blocks

variable [Nonempty ι] {v : Place} {H δ : ℝ}

theorem control (v : Place) (B : Op ι) (L : List (Op (Row ι k)))
    (h : ∀ P ∈ L, peak v (rep P B) ≤ H) :
    peak v (wedge B k * L.sum) ≤ L.length * H := by
  induction L with
  | nil => simp only [List.sum_nil,mul_zero,List.length_nil,Nat.cast_zero,zero_mul]
           exact (peak_eq_zero.mpr rfl).le
  | cons P L ih =>
    rw [List.sum_cons,mul_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ H]
    exact (peak_add _ _ _).trans (add_le_add (h P (List.mem_cons_self ..))
      (ih (fun X hX => h X (List.mem_cons_of_mem _ hX))))

def Wins (v : Place) (P : Op (Row ι k)) (B : Op ι) (H : ℝ) : Prop :=
  peak v (wedge B k) ≤ H * peak v (rep P B)

theorem contest (v : Place) (hk : k ≤ Fintype.card ι) :
    ∃ (L : Finset (Op (Row ι k))) (H : ℝ), 0 < H ∧
      (∀ P ∈ L, Piece P) ∧ ∀ B : Op ι, SO B → ∃ P ∈ L, Wins v P B H := by
  obtain ⟨L,hL,all⟩ := splitting ι k
  have live : L ≠ [] := by
    intro nil
    have e : wedge (1 : Op ι) k = 0 := by rw [←hL,nil,List.sum_nil]
    have a : 0 < v (k.factorial:ℂ) := (map_pos_of_ne_zero v (by exact_mod_cast k.factorial_ne_zero))
    have b : 0 < peak v (wedge (1 : Op ι) k) := by
      rw [wedge_size]
      exact mul_pos (inv_pos.mpr a) (width_pos v (one_mul _) hk)
    exact (peak_pos.mp b) e
  refine ⟨L.toFinset,L.length,by exact_mod_cast List.length_pos_iff.mpr live,
    fun P hP => all P (List.mem_toFinset.mp hP),?_⟩
  intro B hB
  obtain ⟨P,hP,best⟩ := Finset.exists_max_image L.toFinset (fun X => peak v (rep X B))
    (by obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ live
        exact ⟨x,List.mem_toFinset.mpr hx⟩)
  refine ⟨P,hP,?_⟩
  have h := control v B L (fun Q hQ => best Q (List.mem_toFinset.mpr hQ))
  rw [hL,←wedge_mul,mul_one] at h
  exact h

end Blocks

end CutOverlaps.PlaceSelect.Flags
end

/-! Each active gap admits a nearly rank-one compression. The orthogonal splitting here uses only the ordinary complex adjoint. The estimates work for every absolute value. -/

noncomputable section
open Set Module
open scoped Classical ComplexConjugate
namespace CutOverlaps.PlaceSelect.Flags

variable {ι E : Type*}

open Matrix
variable [Fintype ι] {k : ℕ} {B C : Op ι} {P : Op (Row ι k)}

namespace Blocks

variable [Nonempty ι] {v : Place} {H δ : ℝ}

theorem Piece.pivots {P : Op (Row ι (k+1))} (h : Piece P) (v : Place)
    (hk : k < Fintype.card ι) (ph : 0 < H) (pd : 0 < δ) :
    ∃ J : ℝ, ∀ B : Op ι, SO B → Wins v P B H → Strong v B k J →
      Thin v δ (rep P B) := by
  let d : ℝ := Fintype.card (Row ι (k+1))
  have dpos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have ppos : 0 < peak v P := peak_pos.mpr h.nonzero
  let ε := δ / (d * peak v P * H)
  have pe : 0 < ε := div_pos pd (by positivity)
  refine ⟨errors k (k+1)/ε,?_⟩
  intro B hb win gap
  have thin := gap.thin (width_pos v hb.right hk) pe
    (by rw [mul_div_cancel₀ _ pe.ne'])
  apply (thin.right P pe.le win).mono
  change d * peak v P * ε * H ≤ δ
  rw [mul_right_comm,show ε = _ from rfl,mul_div_cancel₀ _ (by positivity)]

end Blocks

end CutOverlaps.PlaceSelect.Flags
end
