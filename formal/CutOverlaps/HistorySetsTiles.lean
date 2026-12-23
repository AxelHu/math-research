import CutOverlaps.HistorySetsCore
import CutOverlaps.WordDistortion

/-! One finite alphabet covers every sufficiently long length.
Remainders are incorporated in the final block, so the same
distortion proof works for all residues. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] (F : OpenFamily Ω f) {L : ℕ}

def tiles (L : ℕ) := (Finset.Ico L (2*L)).biUnion (level F)

theorem at_tile (h : L ≤ n) (hi : n < 2*L) (ha : a ∈ level F n) : a ∈ tiles F L :=
  Finset.mem_biUnion.mpr ⟨n,Finset.mem_Ico.mpr ⟨h,hi⟩,ha⟩

theorem tile_level (u : ↥(tiles F L)) : ∃ n, L ≤ n ∧ u.val ∈ level F n := by
  obtain ⟨n,hn,hu⟩ := Finset.mem_biUnion.mp u.property
  exact ⟨n,(Finset.mem_Ico.mp hn).1,hu⟩

theorem tiles_live [Nonempty A] (hL : 0 < L) : Nonempty ↥(tiles F L) := by
  obtain ⟨a,ha⟩ := level_nonempty F L
  exact ⟨⟨a,at_tile F le_rfl (by omega) ha⟩⟩

theorem decompose (hL : 0 < L) (h : L ≤ n) (ha : a ∈ level F n) :
    ∃ w : List ↥(tiles F L), (w.map Subtype.val).prod = a := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases short : n < 2*L
    · exact ⟨[⟨a,at_tile F h short ha⟩],by simp⟩
    rw [show n = L+(n-L) by omega,level_add] at ha
    obtain ⟨b,hb,z,hz,rfl⟩ := Finset.mem_mul.mp ha
    obtain ⟨w,rfl⟩ := ih (n-L) (by omega) (by omega) hz
    exact ⟨⟨b,at_tile F le_rfl (by omega) hb⟩::w,by simp⟩

def family (E : Finset (Function.End Ω)) (i : ↥E) := act i.val

theorem family_word {E : Finset (Function.End Ω)} (w : List ↥E) :
    EqOn (act (w.map Subtype.val).prod) (RealMultipliers.word (family E) w) Ω := by
  induction w with
  | nil => exact act_one
  | cons i w ih =>
    intro z hz
    rw [List.map_cons,List.prod_cons,act_mul _ _ hz,Function.comp_apply,ih hz]
    rfl

theorem representation [Nonempty A] (hL : 0 < L) (h : L ≤ n) (ha : a ∈ level F n) :
    ∃ m, ∃ w : Path ↥(tiles F L), EqOn (act a) (composeMaps (family (tiles F L)) m w) Ω := by
  letI := tiles_live F hL
  obtain ⟨w,rfl⟩ := decompose F hL h ha
  obtain ⟨u,eq⟩ := one_block (family (tiles F L)) (w := w) rfl
  exact ⟨w.length,extend u,by change EqOn _ (product _ u) _; rw [eq]; exact family_word w⟩

end CutOverlaps.History.Sets
