import HolomorphicOverlaps.PlanePrescribed
import AnalyticOverlaps.GuardLayer

/-!
# Actual comparison packets and the support graph of a revealed letter

The output-to-predecessor map for a symbol U is f U. Consequently
the packet U⁻¹ V acts on output labels by first f V, then (f U)⁻¹.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

structure Coding (ι U : Type*) (m : ℕ) where
  decode : U → List ι
  encode : List ι → U
  length : ∀ u, (decode u).length = m
  recover : ∀ w, w.length = m → decode (encode w) = w

variable {ι U Y X : Type*} {m : ℕ}

def Coding.blocks (i : ι) (m : ℕ) : Coding ι (Fin m → ι) m where
  decode := List.ofFn
  encode w j := w[j.val]?.getD i
  length _ := List.length_ofFn
  recover w hw := by
    apply List.ext_getElem
    · simp [hw]
    intro j hj hk
    simp [List.getElem?_eq_getElem hk]

namespace Packet

def report (c : Coding ι U m) (a : Packet ι) : U × U := (c.encode a.den, c.encode a.num)

def reports (c : Coding ι U m) (w : List (Packet ι)) := w.map (report c)

lemma travel_append (f : U → PartialEquiv Y X) (u v : List (U × U)) :
    travel f (u ++ v) = (travel f u).trans (travel f v) := by
  induction u with
  | nil => simp only [List.nil_append, travel_nil, PartialEquiv.refl_trans]
  | cons a u ih =>
    rw [List.cons_append, travel_cons, travel_cons, ih, PartialEquiv.trans_assoc]

theorem travel_turn (f : U → PartialEquiv Y X) (c : Coding ι U m) (w : List (Packet ι)) :
    travel f (reports c (turn w)) = (travel f (reports c w)).symm := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [turn_cons, reports, List.map_append, travel_append]
    change (travel f (reports c (turn w))).trans (travel f [report c a.flip]) =
      (travel f (report c a :: reports c w)).symm
    rw [ih, travel_cons, travel_nil, PartialEquiv.trans_refl, travel_cons,
      PartialEquiv.trans_symm_eq_symm_trans_symm]
    rfl

end Packet
end HolomorphicOverlaps
