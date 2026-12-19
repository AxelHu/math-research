import ConditionalPowers.OriginalDyadicDecode
import ConditionalPowers.OriginalFrostmanWindow
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology Metric
namespace ConditionalPowers.OriginalDecodedWindow
open OriginalFrostmanDyadic OriginalSymbolicCylinders OriginalFrostmanFront OriginalDyadicDecode TubeGridLabels LabelNetGeometry
theorem key_mem {b:ℕ} (i:Index b) {R:ℝ} (pos:0<R) (z:E b) (x:ℕ→Bits b) (w:List (Bits b)) (belongs:x∈cyl w)
    (close:decode i R x∈ball z (side R w.length)):
    key i w∈labelWindow (fun j=>z j/side R w.length) 2:=by
  apply Fintype.mem_piFinset.mpr;intro j;apply Finset.mem_Icc.mpr
  let s:=side R w.length;have sp:0<s:=side_pos pos _
  obtain ⟨lo,hi⟩:=between i pos x j w belongs
  have dist:|decode i R x j-z j|≤s:=(PiLp.dist_apply_le (decode i R x) z j).trans (mem_ball.mp close).le
  obtain ⟨l,u⟩:=abs_le.mp dist
  have diff:|(key i w j:ℝ)-z j/s|≤(2:ℕ):=by
    apply abs_le.mpr;constructor
    · rw [le_sub_iff_add_le,←le_sub_iff_add_le',div_le_iff₀ sp]
      dsimp [s] at *;nlinarith
    · rw [sub_le_comm,le_div_iff₀ sp]
      dsimp [s] at *;nlinarith
  simpa [s] using bounded_floor diff
/-- Closed binary cells are used here: a point represented by a dyadic endpoint may lie in both neighboring cylinders. The 5^b bound includes both. -/
theorem grid {b:ℕ} (i:Index b) {R:ℝ} (pos:0<R) (z:E b) (k:ℕ):
    ∃ J:Finset (Words (Bits b) k),J.card≤5^b ∧ ∀ j,j∉J → Disjoint (decode i R ⁻¹' ball z (side R k)) (cyl (label k j [])):=by
  classical
  let code:=fun j:Words (Bits b) k=>key i (label k j [])
  let T:=labelWindow (fun l=>z l/side R k) 2
  let J:=Finset.univ.filter (fun j=>code j∈T)
  have card:J.card≤T.card:=Finset.card_le_card_of_injOn code (fun _ h=>(Finset.mem_filter.mp h).2) (fun x _ y _ eq=>(OriginalFrostmanWindow.injective' i k x y [] [] eq).1)
  refine ⟨J,by simpa [T,label_window_card] using card,?_⟩
  intro j miss;apply Set.disjoint_left.mpr;intro x hx h;apply miss
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [code,T,len] using key_mem i pos z x (label k j []) h (by simpa [len] using hx)⟩
#print axioms grid
end ConditionalPowers.OriginalDecodedWindow
