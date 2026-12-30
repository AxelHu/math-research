module
public import CommutingLifts.BicumulantsAction

/-!
# The apolar representation and its projected multiplicities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix
namespace Packed

variable {B G : Type*} [Fintype B] (D : Packed B G) (d : Bi)
  (K : Type*) [Field K]

def column (v : Word.Piece B G d) (u : D.Rows d) : K :=
  D.blank.top u.val v.val

def space : Submodule K (D.Rows d → K) :=
  Submodule.span K (Set.range (D.column d K))

variable {K}

theorem permutes (g : Perm B) (v : Word.Piece B G d) :
    Word.rho B G K (D.bidegree - d) g (D.column d K v) =
      D.column d K (Word.turn g⁻¹ v) := by
  funext u
  change ((Perm.sign g : ℤ) : K) * D.blank.top (u.val.act g) v.val =
    (D.blank.top u.val (v.val.act g⁻¹) : K)
  rw [D.covariance,Int.cast_mul]

theorem stable (g : Perm B) (x : D.Rows d → K) (h : x ∈ D.space d K) :
    Word.rho B G K (D.bidegree - d) g x ∈ D.space d K := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    rw [D.permutes]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ a ha

def action (K : Type*) [Field K] : Perm B →* Module.End K (D.space d K) :=
  Virtual.restrict (Word.rho B G K (D.bidegree - d)) _ (D.stable d)

def generator (v : Word.Piece B G d) : D.space d K :=
  ⟨D.column d K v, Submodule.subset_span (Set.mem_range_self v)⟩

theorem spans :
    Submodule.span K (Set.range (D.generator d (K := K))) = ⊤ := by
  let f := (D.space d K).subtype
  apply Submodule.map_injective_of_injective (f := f) (D.space d K).subtype_injective
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,Submodule.range_subtype]
  rfl

theorem move (g : Perm B) (v : Word.Piece B G d) :
    D.action d K g (D.generator d v) = D.generator d (Word.turn g⁻¹ v) :=
  Subtype.ext (D.permutes d g v)

theorem filtered_column (c : Perm B → K) (v : Word.Piece B G d) :
    (D.space d K).subtype (Fourier.op (D.action d K) c (D.generator d v)) =
      (D.table c d).col v := by
  funext u
  rw [Fourier.op,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  change _ = ∑ g, c g * (D.blank.top u.val (v.val.act g) : K)
  apply sum_congr rfl
  intro g _
  rw [LinearMap.smul_apply,map_smul,D.move,inv_inv]
  rfl

theorem filtered_rank [Fintype G] (c : Perm B → K) :
    finrank K (Fourier.op (D.action d K) c).range = D.mult c d := by
  let V := D.space d K
  let f := Fourier.op (D.action d K) c
  have he : (V.subtype.comp f).range = Submodule.span K (Set.range (D.table c d).col) := by
    rw [← Submodule.map_top,← D.spans d,Submodule.map_span,← Set.range_comp]
    exact congrArg (fun e => Submodule.span K (Set.range e)) (funext (D.filtered_column d c))
  rw [D.table_rank,← Matrix.finrank_span_range_col,← he,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective V.subtype V.subtype_injective f.range).finrank_eq

end Packed

end Bicumulants

end
end CommutingLifts
