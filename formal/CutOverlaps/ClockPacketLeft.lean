import CutOverlaps.ClockPacketRows
import CutOverlaps.PacketGainRowMaps

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} (q : Source K) {V E : Type}


theorem fresh_price {X Y : Cells (Path q.A)} (fx : Ahead X) (fy : Ahead Y) (n : ℕ) :
    entropy q.paths univ (Grid.moved X n)
      ((words q.A n).pair (Grid.moved Y n)) = entropy q.paths univ X Y := by
  have e := fresh_info q.ν fx fy n
  have z := (cmi_symm q.paths _ _ _).trans (fresh q.ν fx n).zero
  change cmi q.paths (Grid.moved X n) (Grid.moved Y n) (words q.A n) =
    cmi q.paths X Y (blank _) at e
  rw [cmi,cmi,pair_unit] at e
  rw [cmi,pair_unit,moved_price] at z
  linarith only [e,z]

theorem predict_point (n v : ℕ) :
    entropy q.paths univ (location q.model v)
      ((words q.A n).pair (Grid.moved (location q.model v) n)) ≤ three := by
  refine fixed_bill q.paths (location_at q.model v) ?_
  intro x y h
  exact (q.forward_prefix h.1).trans
    (Phase.close ((location_at q.model v (shift n x) (shift n y)).mp h.2).symm)

theorem letter_floor (L : q.A → V) (n v : ℕ) :
    FromLeft q L v - three ≤ entropy q.paths univ (Grid.moved (symbol L) n)
      ((location q.model v).pair (listing q L n)) := by
  let U := Grid.moved (symbol L) n
  let Y := location q.model v
  let T := (words q.A n).pair (Grid.moved Y n)
  have high := Shared.signal q.paths U T Y
  have pre : (T.pair Y).refines (Y.pair (listing q L n)) :=
    (snd _ _).pair (((fst _ _).trans (fst _ _)).trans (listing_known q L n))
  have low := entropy_mono q.paths MeasurableSet.univ U pre
  have eq : entropy q.paths univ U T = FromLeft q L v :=
    fresh_price q (symbol_ahead q L) (ahead_location q.model v) n
  have cost : entropy q.paths univ Y T ≤ three := predict_point q n v
  change _ ≤ entropy q.paths univ U (Y.pair _)
  linarith only [high,low,eq,cost]

theorem left_cost (L : q.A → V) (v l : ℕ) :
    l * (FromLeft q L v - three) ≤
      entropy q.paths univ (listing q L l) (location q.model v) := by
  induction l with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact entropy_nonneg q.paths MeasurableSet.univ _ _
  | succ l ih =>
    rw [Nat.cast_succ,add_mul,one_mul,listing_add,Shared.chain]
    exact add_le_add ih (letter_floor q L l v)

theorem listing_pair (L : q.A → V) (D : q.A → E) (l : ℕ) :
    listing q (fun a => (L a,D a)) l = (listing q L l).pair (listing q D l) := by
  apply Cells.ext
  intro x
  ext y
  change (fun i => (L (block 0 l y i),D (block 0 l y i))) =
    (fun i => (L (block 0 l x i),D (block 0 l x i))) ↔
    L ∘ block 0 l y = L ∘ block 0 l x ∧ D ∘ block 0 l y = D ∘ block 0 l x
  simp only [funext_iff,Function.comp_apply,Prod.mk.injEq,forall_and]

theorem listing_conditional (D : q.A → E) (L : q.A → V) (l : ℕ) :
    entropy q.paths univ (listing q D l) (listing q L l) =
      l * entropy q.paths univ (symbol D) (symbol L) := by
  have one : symbol (fun a => (L a,D a)) = (symbol L).pair (symbol D) := by
    apply Cells.ext
    intro x
    ext y
    change (L (y 0),D (y 0)) = (L (x 0),D (x 0)) ↔ _
    rw [Prod.mk.injEq]
    exact Iff.rfl
  have t := symbol_price q.ν (fun a => (L a,D a))
  have h := listing_price q (fun a => (L a,D a)) l
  rw [one,Shared.chain,pair_unit] at t
  rw [listing_pair,Shared.chain,pair_unit,listing_price,←t,mul_add] at h
  have p : entropy q.paths univ (symbol L) (blank _) = price q.ν L := symbol_price q.ν L
  rw [p] at h
  exact add_left_cancel h

end DistinctPressure.PacketGain.Clock
