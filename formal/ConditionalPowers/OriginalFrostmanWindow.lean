import ConditionalPowers.OriginalFrostmanFront
import ConditionalPowers.OriginalFrostmanDyadic
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalFrostmanWindow
open OriginalFrostmanDyadic OriginalFrostmanFront TubeGridLabels LabelNetGeometry
theorem length {A:Type*} (k:ℕ) (j:Words A k) (w:List A):(label k j w).length=w.length+k:=by
  induction k generalizing w with
  | zero=>rfl
  | succ n ih=>change (label n j.2 (j.1::w)).length=_;rw [ih];simp;omega
theorem injective' {b:ℕ} (i:Index b) (k:ℕ) (x y:Words (Bits b) k) (u v:List (Bits b))
    (eq:key i (label k x u)=key i (label k y v)):x=y ∧ key i u=key i v:=by
  induction k generalizing u v with
  | zero=>exact ⟨Subsingleton.elim (α:=PUnit) _ _,eq⟩
  | succ n ih=>
    obtain ⟨a,x⟩:=x;obtain ⟨d,y⟩:=y
    obtain ⟨xy,pr⟩:=ih x y (a::u) (d::v) eq
    obtain ⟨uv,ad⟩:=next_inj pr
    exact ⟨Prod.ext ad xy,uv⟩
/-- At the true ball scale, at most 3^b depth-k binary prefixes can contribute, independent of k or of the occupancy of boundary cells. -/
theorem windows {b:ℕ} (K:Set (E b)) {R:ℝ} (pos:0<R) (i:Index b) (k:ℕ) (z:E b) {r:ℝ} (small:r≤side R k):
    ∃ J:Finset (Words (Bits b) k), J.card≤3^b ∧ ∀ j,j∉J → Disjoint (ball z r) (cell K R i (label k j [])):=by
  classical
  let key':=fun j:Words (Bits b) k=>key i (label k j [])
  let T:=labelWindow (fun l=>z l /side R k) 1
  let J:=Finset.univ.filter (fun j=>key' j∈T)
  have card:J.card≤T.card:=Finset.card_le_card_of_injOn key' (fun _ h=>(Finset.mem_filter.mp h).2) (fun x _ y _ eq=>(injective' i k x y [] [] eq).1)
  refine ⟨J,by simpa [T,label_window_card] using card,?_⟩
  intro j miss;apply Set.disjoint_left.mpr;intro x hx hcell;apply miss
  rw [Finset.mem_filter];refine ⟨Finset.mem_univ _,?_⟩
  have htag:tag (side R k) x=key' j:=by simpa only [length,List.length_nil,zero_add] using hcell.2
  rw [←htag];exact tag_mem _ (side_pos pos _) x z 1 (by simpa using (mem_ball.mp hx).le.trans small)
#print axioms windows
end ConditionalPowers.OriginalFrostmanWindow
