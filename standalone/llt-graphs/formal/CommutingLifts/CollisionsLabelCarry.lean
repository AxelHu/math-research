module
public import CommutingLifts.CollisionsLabelFlag

/-!
# Simultaneous pair inclusions for the very same labelled identification
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


omit [Fintype I]
namespace Identification
open Filtered

variable {A B D} [CharZero K] (F : A.Identification B K)
    (d : Edge I) (hm : B.Simple d) (hp : A.Later B d)


include hm hp in
theorem carry_words (n : ℕ) :
    Carries (F.iso.forward.onWords A.V)
      (flag A.fresh (Stock.all A.V A.V) K (A.edge d) n)
      (flag B.fresh (Stock.all B.V A.V) K (B.edge d) n) := by
  have ha := separate_inj A.base
  have hb := separate_inj B.base
  have hMv := promote ha hb F.iso.fwd A.V
  let p := A.region d
  let π := onePair A.fresh.c (A.edge d)
  let x := A.sample K
  have hs := support_pair A.fresh ha (A.edge d)
  have hu := generic_point A.fresh (A.injective_sample K) π
  rw [flag_at A.fresh _ ha A.onto (A.edge d) hu]
  change Carries _ (atMost A.fresh π x A.V n) _
  rw [blocks p A.fresh π ha A.onto (preserved p A.fresh π hs) hu,Carries.from_low]
  rintro ⟨i,j⟩ hij
  have hf : (Split.mat (restrict p A.fresh) π (x ∘ Subtype.val) A.V).col i ∈
      two A.fresh x (A.edge d) A.V n := by
    apply low_mono _ _ _ (low_col _ _ i)
    exact le_trans (Nat.le_add_right _ (weight (restrict (Outside p) A.fresh) π j)) hij
  have hk : (Split.mat (restrict (Outside p) A.fresh) π (x ∘ Subtype.val) A.V).col j ∈
      fixedSpace (restrict (Outside p) A.fresh) (x ∘ Subtype.val) A.V :=
    levels_bot _ _ (inj _ A.fresh ha) _ π (weight (restrict (Outside p) A.fresh) π j)
      (low_col _ _ j)
  rw [together_col,flag_iff B.fresh hb B.onto (B.injective_sample K)]
  exact ⟨hMv (times_fixed p A.fresh ha A.onto (levels_bot _ _ (inj _ A.fresh ha) _ π n hf) hk),
    F.pair_section d hm hp n hMv hf hk⟩

include hm hp in
theorem carry (n : ℕ) : Carries F.mat (A.filtration K d n) (B.filtration K d n) :=
  reduce (separate_inj A.base) (separate_inj B.base) Function.injective_id
    (F.carry_words d hm hp n) F.e

theorem move (he : SameSingles A B) (hs : ∀ d, B.Simple d) (ho : ∀ d, A.Order B d) :
    Flow A B F.mat :=
  ⟨F.iso.fwd,fun d => F.carry d (hs d) (A.ordered B he d (hs d) (ho d))⟩

theorem unchanged (he : SameSingles A B) (hs : ∀ d, B.Simple d)
    (c : I → Clr s) (π : Part s)
    (ho : ∀ d, joins c π d → B.Order A d) :
    CarriesAt B A F.reverse.mat c π :=
  ⟨F.iso.inv,fun d hj =>
    have ht := transfer he d (hs d)
    F.reverse.carry d ht (B.ordered A he.flip d ht (ho d hj))⟩

end Identification
end Labelled

end Collisions

end
end CommutingLifts
