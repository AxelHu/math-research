module
public import CommutingLifts.CollisionsChain

/-!
# The color-top map is equivariant and surjective from a discrete inverse alone
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


open Bridge
variable {s : ℕ} (D : g.Setting s) (E : h.Setting s)


open Coordinate
variable {D E}

namespace Arrow

variable (F : Arrow D E K)



theorem starts_bottom (c : Chains.Cell (Part s) (s+1)) : c.val.headD ⊤ = ⊥ := by
  by_contra h
  have hh := bot_lt_iff_ne_bot.mpr h
  have h' : Chains.Good (s+2) (⊥ :: c.val) :=
    ⟨by rw [List.length_cons,c.property.1],
      List.pairwise_cons.mpr ⟨fun i hi => hh.trans_le (c.property.start_le i hi),
        c.property.2.1⟩, List.mem_cons_of_mem _ c.property.2.2⟩
  exact Nat.not_succ_le_self _ (chains_end h')

variable {Q : Matrix (Std V) (Std W) K}

/-- It is enough to invert the map at the discrete color partition.
No inverse is assumed for higher blocks. -/
theorem cochain_surj (hq : Moves E D Q ⊥) (he : F.matrix * Q = 1) :
    Function.Surjective (F.cochain (s+1)) := by
  intro v
  let w : (complex D K).diagram.Vec (s+1) :=
    fun e => (hq.specialized *ᵥ (fun i => v ⟨e.1,i⟩)) e.2
  refine ⟨w,?_⟩
  funext e
  change ((F.sends (e.1.val.headD ⊤)).specialized *ᵥ
    (hq.specialized *ᵥ (fun i => v ⟨e.1,i⟩))) e.2 = v e
  rw [starts_bottom,Matrix.mulVec_mulVec,(F.sends ⊥).colored_undo hq he F.colors,
    Matrix.one_mulVec]

theorem graded_surj (d n : ℕ) (h : Function.Surjective (F.cochain n)) :
    Function.Surjective (F.grade d n) := by
  intro y
  obtain ⟨x,hx⟩ := h ((complex E K).push (deg E) d n y)
  refine ⟨(complex D K).pull (deg D) d n x,?_⟩
  apply (complex E K).push_inj (deg E) d _
  rw [F.realizes,System.pushed,← F.commute,hx,← System.pushed,System.recover]

theorem surjective (hq : Moves E D Q ⊥) (he : F.matrix * Q = 1) (d : ℕ) :
    Function.Surjective (F.top d) := by
  intro y
  obtain ⟨z,rfl⟩ := E.surj d (standard W) K y
  obtain ⟨x,rfl⟩ := F.graded_surj d _ (F.cochain_surj hq he) z
  exact ⟨_,F.on_class d x⟩

theorem equivariant (e : V ≃ W)
    (he : F.matrix.mulVecLin ∈ Virtual.hom (representation V K)
      (Types.change e (representation W K))) (d : ℕ) :
    F.top d ∈ Virtual.hom (D.rep d K) (Types.change e (E.rep d K)) := by
  intro τ x
  obtain ⟨v,rfl⟩ := D.surj d (standard V) K x
  change F.top d (D.onTop d (act_nat K τ) _) = E.onTop d (act_nat K (e.permCongr τ)) _
  rw [D.on_class,F.on_class,F.on_class,E.on_class]
  apply congrArg
  apply (complex E K).push_inj (deg E) d _
  rw [F.realizes,E.realizes,D.realizes,F.realizes]
  generalize (complex D K).push (deg D) d (s+1) v = u
  funext z
  let π := z.1.val.headD ⊤
  let t : Tab g → Pol K s := fun i => u ⟨z.1,i⟩
  change ((F.sends π).specialized *ᵥ (D.choose (act_nat K τ) π *ᵥ t)) z.2 =
    (E.choose (act_nat K (e.permCongr τ)) π *ᵥ ((F.sends π).specialized *ᵥ t)) z.2
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(F.sends π).colored_action e F.colors he]

end Arrow
end Motion

end Collisions

end
end CommutingLifts
