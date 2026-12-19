import ConditionalPowers.OriginalFrostmanFlow
import ConditionalPowers.TubeGridLabels
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalFrostmanDyadic
open TubeGridLabels LabelNetGeometry
abbrev Bits (b:ℕ):=Fin b→Fin 2
abbrev Index (b:ℕ):=Fin b→ℤ
def side (R:ℝ) (n:ℕ):ℝ:=R*(1/2:ℝ)^n
def next {b:ℕ} (i:Index b) (a:Bits b):Index b:=fun j=>2*i j+(a j).val
def key {b:ℕ} (i:Index b):List (Bits b)→Index b
  | []=>i
  | a::w=>next (key i w) a
theorem side_pos {R:ℝ} (hp:0<R) (n:ℕ):0<side R n:=by unfold side;positivity
theorem side_le {R:ℝ} (hp:0≤R) (n:ℕ):side R n≤R:=by
  apply mul_le_of_le_one_right hp;exact pow_le_one₀ (by norm_num) (by norm_num)
theorem next_inj {b:ℕ} {i j:Index b} {a d:Bits b} (eq:next i a=next j d):i=j ∧ a=d:=by
  constructor
  · ext h;have e:=congrFun eq h;change 2*i h+((a h).val:ℤ)=2*j h+((d h).val:ℤ) at e
    have ha: (a h).val<2:=(a h).isLt;have hd:(d h).val<2:=(d h).isLt;omega
  · funext h;apply Fin.ext;have e:=congrFun eq h;change 2*i h+((a h).val:ℤ)=2*j h+((d h).val:ℤ) at e
    have ha:(a h).val<2:=(a h).isLt;have hd:(d h).val<2:=(d h).isLt;omega
theorem grid_step {b:ℕ} (x:E b) (R:ℝ) (n:ℕ):
    ∃ a:Bits b,tag (side R (n+1)) x=next (tag (side R n) x) a:=by
  have eq:side R (n+1)=side R n/2:=by simp only [side,pow_succ];ring
  have one (y:ℝ):∃ j:Fin 2,⌊2*y⌋=2*⌊y⌋+(j.val:ℤ):=by
    have h₁:2*⌊y⌋≤⌊2*y⌋:=Int.le_floor.mpr (by push_cast;linarith [Int.floor_le y])
    have h₂:⌊2*y⌋<2*⌊y⌋+2:=Int.floor_lt.mpr (by push_cast;linarith [Int.lt_floor_add_one y])
    rcases eq_or_lt_of_le h₁ with h|h
    · exact ⟨0,by simp [←h]⟩
    · exact ⟨1,by change ⌊2*y⌋=2*⌊y⌋+1;omega⟩
  choose a ha using fun j:Fin b=>one (x j/side R n)
  refine ⟨a,?_⟩;funext j;change ⌊x j/side R (n+1)⌋=2*⌊x j/side R n⌋+((a j).val:ℤ)
  rw [eq,show x j/(side R n/2)=2*(x j/side R n) by ring];exact ha j
def cell {b:ℕ} (K:Set (E b)) (R:ℝ) (i:Index b) (w:List (Bits b)):Set (E b):=
  {x | x∈K ∧ tag (side R w.length) x=key i w}
theorem children {b:ℕ} (K:Set (E b)) (R:ℝ) (i:Index b) (w:List (Bits b)):
    cell K R i w=⋃ a:Bits b,cell K R i (a::w):=by
  ext x;constructor
  · intro h;obtain ⟨a,eq⟩:=grid_step x R w.length
    exact mem_iUnion.mpr ⟨a,h.1,eq.trans (congrArg (fun j=>next j a) h.2)⟩
  · intro h;obtain ⟨a,h⟩:=mem_iUnion.mp h;obtain ⟨d,eq⟩:=grid_step x R w.length
    exact ⟨h.1,(next_inj (eq.symm.trans h.2)).1⟩
theorem diameter {b:ℕ} (K:Set (E b)) {R:ℝ} (pos:0<R) (i:Index b) (w:List (Bits b)):
    ediam (cell K R i w)≤ENNReal.ofReal (((b:ℝ)+1)*side R w.length):=by
  apply ediam_le_of_forall_dist_le;intro x hx y hy
  exact cell_diameter _ (side_pos pos _) _ _ (hx.2.trans hy.2.symm)
#print axioms children
#print axioms diameter
end ConditionalPowers.OriginalFrostmanDyadic
