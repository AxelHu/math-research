import CutOverlaps.ClockPacketRight
import CutOverlaps.PacketGainRowInfo

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} (q : Source K) {V E : Type} {l : ℕ}

def listing (L : q.A → V) (l : ℕ) :=
  (label (fun w : Word q.A l => L ∘ w)).read (measurable_block 0 l)

theorem listing_known (L : q.A → V) (l : ℕ) : (words q.A l).refines (listing q L l) :=
  fun _ _ h => congrArg (fun w => L ∘ w) h

theorem listing_id (l : ℕ) : listing q id l = words q.A l := by
  apply Cells.ext
  intro x
  ext y
  exact Iff.rfl

theorem listing_zero (L : q.A → V) : listing q L 0 = blank _ := by
  apply Cells.ext
  intro x
  rw [blank_at]
  exact eq_univ_of_forall fun _ => funext fun i : Fin 0 => Fin.elim0 i

theorem listing_add (L : q.A → V) (k : ℕ) :
    listing q L (k+1) = (listing q L k).pair (Grid.moved (symbol L) k) := by
  apply Cells.ext
  intro x
  ext y
  change L ∘ block 0 (k+1) y = L ∘ block 0 (k+1) x ↔
    L ∘ block 0 k y = L ∘ block 0 k x ∧ L (shift k y 0) = L (shift k x 0)
  simp only [funext_iff,Function.comp_apply,shift,block,Nat.cast_zero,zero_add]
  constructor
  · intro h
    exact ⟨fun i => h i.castSucc,h (Fin.last k)⟩
  rintro ⟨a,b⟩
  exact Fin.lastCases b a

theorem moved_price (F : Cells (Path q.A)) (i : ℕ) :
    entropy q.paths univ (Grid.moved F i) (blank _) = entropy q.paths univ F (blank _) := by
  have e : Grid.moved (blank (Path q.A)) i = blank _ := by
    apply Cells.ext
    intro x
    ext y
    change shift i y ∈ (blank _).atPoint (shift i x) ↔ _
    rw [blank_at,blank_at]
    exact Iff.rfl
  rw [←e]
  exact pull_entropy (shift_preserving (Line.bernoulli q.ν) i) _ _

theorem symbol_ahead (L : q.A → V) : Ahead (symbol L) :=
  fun _ _ eq => congrArg L (eq 0 le_rfl).symm

theorem listing_price (L : q.A → V) (k : ℕ) :
    entropy q.paths univ (listing q L k) (blank _) = k * price q.ν L := by
  induction k with
  | zero =>
    rw [listing_zero,Nat.cast_zero,zero_mul]
    simp [entropy,score,pair_unit]
  | succ k ih =>
    rw [listing_add,paid_label q.paths (listing_known q L k) (fresh q.ν (symbol_ahead q L) k),
      moved_price,ih,symbol_price,Nat.cast_succ,add_mul,one_mul]

scoped instance probability (k : ℕ) : IsProbabilityMeasure (row q k) :=
  Measure.isProbabilityMeasure_map (measurable_block 0 k).aemeasurable

theorem row_price (k : ℕ) : price (row q k) id = k * price q.ν id := by
  have eq := read_entropy (measurable_block 0 k) q.paths
    (label (id : Word q.A k → Word q.A k)) (blank _)
  refine eq.symm.trans ?_
  exact listing_price q id k

theorem right_cost {L : q.A → V} {R : Word q.A l → E} {budget : ℝ}
    (account : FromRight q L R budget) :
    l * price q.ν L - budget ≤ price (row q l) R := by
  unfold FromRight loss at account
  have h : price (row q l) id - price (row q l) R ≤
      l * (price q.ν id - price q.ν L) + budget := (right_chain R (row q l)).symm.le.trans account
  rw [row_price] at h
  linarith

end DistinctPressure.PacketGain.Clock
