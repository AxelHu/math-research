import CutOverlaps.JunctionErgodicity

/-! Track coordinates and separation. Distinct left legs have no common edge, as do distinct right legs. At most two legs of opposite types can straddle a cut. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

abbrev Spot := ℤ × ℕ
def leftSite (p : Spot) (k : ℕ) := p.1 - k - 1
def rightSite (p : Spot) (k : ℕ) := p.1 + k

def crosses (r : ℕ → ℕ) (p : Spot) :=
  p.1 - r p.2 < 0 ∧ 0 < p.1 + r p.2

def wholeLeft (r : ℕ → ℕ) (p : Spot) := p.1 + r p.2 ≤ 0
def wholeRight (r : ℕ → ℕ) (p : Spot) := 0 ≤ p.1 - r p.2

theorem internal_iff {r : ℕ → ℕ} {p : Spot} :
    ¬crosses r p ↔ wholeLeft r p ∨ wholeRight r p := by
  unfold crosses wholeLeft wholeRight
  omega

def Clear (r : ℕ → ℕ) (W : Set Spot) := ∀ p ∈ W, ∀ q ∈ W, p.1 < q.1 →
  p.1 + r p.2 ≤ q.1 ∧ p.1 ≤ q.1 - r q.2

def ExactTimes (W : Set Spot) := ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1 → p = q

structure Separated (r : ℕ → ℕ) (W : Set Spot) : Prop where
  gap : Clear r W
  unique : ExactTimes W

namespace Separated
variable {r : ℕ → ℕ} {W : Set Spot} (h : Separated r W)
include h

theorem mono {U : Set Spot} (sub : U ⊆ W) : Separated r U where
  gap p hp q hq := h.gap p (sub hp) q (sub hq)
  unique p hp q hq := h.unique p (sub hp) q (sub hq)

theorem left {p q : Spot} (hp : p ∈ W) (hq : q ∈ W) {k l : ℕ}
    (hk : k < r p.2) (hl : l < r q.2) (e : leftSite p k = leftSite q l) : p = q := by
  unfold leftSite at e
  apply h.unique p hp q hq
  rcases lt_trichotomy p.1 q.1 with lt | eq | gt
  · have a := (h.gap _ hp _ hq lt).2
    omega
  · exact eq
  have a := (h.gap _ hq _ hp gt).2
  omega

theorem right {p q : Spot} (hp : p ∈ W) (hq : q ∈ W) {k l : ℕ}
    (hk : k < r p.2) (hl : l < r q.2) (e : rightSite p k = rightSite q l) : p = q := by
  unfold rightSite at e
  apply h.unique p hp q hq
  rcases lt_trichotomy p.1 q.1 with lt | eq | gt
  · have a := (h.gap _ hp _ hq lt).1
    omega
  · exact eq
  have a := (h.gap _ hq _ hp gt).1
  omega

theorem apart {p q : Spot} (hp : p ∈ W) (hq : q ∈ W)
    (cp : crosses r p) (cq : crosses r q) (lt : p.1 < q.1) : p.1 < 0 ∧ 0 < q.1 := by
  have a := h.gap _ hp _ hq lt
  exact ⟨a.2.trans_lt cq.1,cp.2.trans_le a.1⟩

theorem at_most_two : (W ∩ {p | crosses r p}).Finite := by
  let a := W ∩ {p | crosses r p ∧ p.1 ≤ 0}
  let b := W ∩ {p | crosses r p ∧ 0 < p.1}
  have ha : a.Subsingleton := by
    intro p hp q hq
    apply h.unique _ hp.1 _ hq.1
    exact le_antisymm (le_of_not_gt (fun lt =>
      hp.2.2.not_gt (h.apart hq.1 hp.1 hq.2.1 hp.2.1 lt).2))
      (le_of_not_gt (fun lt => hq.2.2.not_gt (h.apart hp.1 hq.1 hp.2.1 hq.2.1 lt).2))
  have hb : b.Subsingleton := by
    intro p hp q hq
    apply h.unique _ hp.1 _ hq.1
    exact le_antisymm (le_of_not_gt (fun lt =>
      hq.2.2.asymm (h.apart hq.1 hp.1 hq.2.1 hp.2.1 lt).1))
      (le_of_not_gt (fun lt => hp.2.2.asymm (h.apart hp.1 hq.1 hp.2.1 hq.2.1 lt).1))
  refine (ha.finite.union hb.finite).subset ?_
  intro p hp
  rcases le_or_gt p.1 0 with lo | hi
  · exact Or.inl ⟨hp.1,hp.2,lo⟩
  exact Or.inr ⟨hp.1,hp.2,hi⟩

theorem card_le (F : Finset Spot) (sub : (F : Set Spot) ⊆ W ∩ {p | crosses r p}) :
    F.card ≤ 2 := by
  let f : Spot → Bool := fun p => decide (0 < p.1)
  have inj : Set.InjOn f (F : Set Spot) := by
    intro p hp q hq eq
    obtain ⟨a,b⟩ := sub hp
    obtain ⟨c,d⟩ := sub hq
    have pos : (0 < p.1) ↔ (0 < q.1) := by simpa [f] using eq
    rcases lt_trichotomy p.1 q.1 with l | e | g
    · have v := h.apart a c b d l
      omega
    · exact h.unique _ a _ c e
    have v := h.apart c a d b g
    omega
  simpa using Finset.card_le_card_of_injOn (t := Finset.univ) f
    (fun _ _ => Finset.mem_univ _) inj

end Separated

end CutOverlaps.History.Tail
end

/-! An ascending approach and a descending departure exclude overlapping legs on a given track, including at the root boundary. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

namespace Tree
variable (t : Tree) (n : ℕ) (x : Path ℕ)

def peaks : Set Spot := {p |
  x p.1 = p.2+1 ∧ ∀ k < t.radius n p.2,
    x (leftSite p k) = t.up^[k+1] (p.2+1) ∧ x (rightSite p k + 1) = t.up^[k+1] (p.2+1)}

theorem peaks_m (p : Spot) : MeasurableSet {x | p ∈ t.peaks n x} := by
  simp only [peaks,mem_setOf_eq]
  simp only [setOf_and,setOf_forall]
  exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply _) measurable_const))

variable {t n x} {p q : Spot}
theorem ascend (h : p ∈ t.peaks n x) {k : ℕ} (hk : k ≤ t.radius n p.2) :
    x (p.1-k) = t.up^[k] (p.2+1) := by
  cases k with
  | zero => simpa using h.1
  | succ k =>
    have eq := (h.2 k (by omega)).1
    rw [show p.1 - (↑(k+1):ℤ) = leftSite p k by unfold leftSite; omega]
    exact eq

theorem descend (h : p ∈ t.peaks n x) {k : ℕ} (hk : k ≤ t.radius n p.2) :
    x (p.1+k) = t.up^[k] (p.2+1) := by
  cases k with
  | zero => simpa using h.1
  | succ k =>
    rw [show p.1 + (↑(k+1):ℤ) = rightSite p k + 1 by unfold rightSite; omega]
    exact (h.2 k (by omega)).2

theorem rising (h : p ∈ t.peaks n x) {i : ℤ} (lo : p.1 - t.radius n p.2 ≤ i)
    (hi : i < p.1) : x i = t.up (x (i+1)) := by
  let k := (p.1-i-1).toNat
  have a : k < t.radius n p.2 := by unfold k; omega
  have b : i = leftSite p k := by unfold k leftSite; omega
  have c : i+1 = p.1-k := by unfold k; omega
  rw [c,ascend h a.le,b,(h.2 k a).1,Function.iterate_succ_apply']

theorem falling (h : p ∈ t.peaks n x) {i : ℤ} (lo : p.1 ≤ i)
    (hi : i < p.1 + t.radius n p.2) : x (i+1) = t.up (x i) := by
  let k := (i-p.1).toNat
  have a : k < t.radius n p.2 := by unfold k; omega
  have b : i = p.1+k := by unfold k; omega
  rw [b,descend h a.le]
  exact ((h.2 k a).2).trans (Function.iterate_succ_apply' _ _ _)

theorem strict_left (h : p ∈ t.peaks n x) : x (p.1-1) < x p.1 := by
  have eq : x (p.1-1) = t.up (p.2+1) := by
    have v := (h.2 0 (t.radius_pos _ _)).1
    simpa [leftSite] using v
  rw [eq,h.1]
  exact Nat.lt_succ_of_le (t.shorter _)

theorem strict_right (h : p ∈ t.peaks n x) : x (p.1+1) < x p.1 := by
  have eq : x (p.1+1) = t.up (p.2+1) := by
    have v := (h.2 0 (t.radius_pos _ _)).2
    simpa [rightSite] using v
  rw [eq,h.1]
  exact Nat.lt_succ_of_le (t.shorter _)

theorem separated (t : Tree) (n : ℕ) (x : Path ℕ) : Separated (t.radius n) (t.peaks n x) := by
  constructor
  · intro p hp q hq lt
    constructor
    · by_contra! fail
      have e := falling hp (i := q.1-1) (by omega) (by omega)
      rw [sub_add_cancel] at e
      exact (strict_left hq).not_ge (e.trans_le (t.down _))
    by_contra! fail
    have e := rising hq fail.le lt
    exact (strict_right hp).not_ge (e.trans_le (t.down _))
  intro p hp q hq eq
  exact Prod.ext eq (Nat.succ.inj (hp.1.symm.trans ((congrArg x eq).trans hq.1)))

end Tree

end CutOverlaps.History.Tail
end

/-! Off-centre peaks are strictly higher. At a nonroot cut there is at most one crossing, and an ascending or descending boundary removes the wrong orientation. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

namespace Tree
variable {t : Tree} {n : ℕ} {x : Path ℕ} {p q : Spot}

def atCut (t : Tree) (n : ℕ) (x : Path ℕ) :=
  t.peaks n x ∩ {p | crosses (t.radius n) p}

def inside (t : Tree) (n : ℕ) (x : Path ℕ) :=
  t.peaks n x ∩ {p | ¬crosses (t.radius n) p}

theorem cut_depth (h : p ∈ t.atCut n x) :
    p.1.natAbs < t.radius n p.2 ∧ x 0 = t.up^[p.1.natAbs] (p.2+1) := by
  have a : crosses (t.radius n) p := h.2
  unfold crosses at a
  have lt : p.1.natAbs < t.radius n p.2 := by omega
  refine ⟨lt,?_⟩
  rcases le_total 0 p.1 with pos | neg
  · have e := ascend h.1 lt.le
    rwa [show p.1 - (p.1.natAbs : ℤ) = 0 by omega] at e
  have e := descend h.1 lt.le
  rwa [show p.1 + (p.1.natAbs : ℤ) = 0 by omega] at e

theorem root_size (h : p ∈ t.atCut n x) (atRoot : x 0 = 0) : t.radius n p.2 = n+1 :=
  t.root_radius (cut_depth h).1 ((cut_depth h).2.symm.trans atRoot)

theorem higher (h : p ∈ t.atCut n x) (away : p.1 ≠ 0) : x 0 ≤ p.2 :=
  (cut_depth h).2.trans_le (t.lower p.2 (by omega : 0 < p.1.natAbs))

theorem on_left (h : p ∈ t.atCut n x) (ascending : x (-1) < x 0) : 0 ≤ p.1 := by
  by_contra! lt
  have e := falling h.1 (i := -1) (by omega) (lt_trans (by norm_num) h.2.2)
  rw [neg_add_cancel] at e
  exact ascending.not_ge (e.trans_le (t.down _))

theorem on_right (h : p ∈ t.atCut n x) (descending : x 1 < x 0) : p.1 ≤ 0 := by
  by_contra! lt
  have e := rising h.1 h.2.1.le lt
  exact descending.not_ge (e.trans_le (t.down _))

theorem single {j : ℕ} (ne : x 0 = j+1) : (t.atCut n x).Subsingleton := by
  have bad (p q : Spot) (hp : p ∈ t.atCut n x) (hq : q ∈ t.atCut n x)
      (lt : p.1 < q.1) : False := by
    obtain ⟨a,b⟩ := (t.separated n x).apart hp.1 hq.1 hp.2 hq.2 lt
    have h := falling hp.1 a.le hp.2.2
    rw [ne] at h
    have down : x 1 < x 0 := by
      rw [ne]
      exact h.trans_lt (Nat.lt_succ_of_le (t.shorter j))
    exact b.not_ge (on_right hq down)
  intro p hp q hq
  apply (t.separated n x).unique _ hp.1 _ hq.1
  exact le_antisymm (le_of_not_gt (bad q p hq hp)) (le_of_not_gt (bad p q hp hq))

theorem centered {j : ℕ} {z : Stream ℕ × Stream ℕ} :
    (0,j) ∈ t.atCut n (stitch (j+1) z) ↔ z ∈ t.middle n j := by
  have cross : crosses (t.radius n) (0,j) := by
    have v := t.radius_pos n j
    simp [crosses,v]
  constructor
  · intro h
    constructor
    · intro k hk
      have l := (h.1.2 k hk).1
      simpa only [leftSite,zero_sub,stitch_minus] using l
    · intro k hk
      have r := (h.1.2 k hk).2
      simpa only [rightSite,zero_add,stitch_plus] using r
  intro h
  refine ⟨⟨rfl,fun k hk => ?_⟩,cross⟩
  simp only [leftSite,rightSite,zero_sub,zero_add,stitch_minus,stitch_plus]
  exact ⟨h.1 k hk,h.2 k hk⟩

theorem outside {j : ℕ} {z : Stream ℕ × Stream ℕ}
    (h : p ∈ t.atCut n (stitch (j+1) z)) (off : z ∉ t.middle n j) : j < p.2 := by
  have away : p.1 ≠ 0 := by
    intro eq
    have id : p = (0,j) := Prod.ext eq (Nat.succ.inj (by
      have e := h.1.1
      rw [eq,stitch_at] at e
      exact e.symm))
    exact off (centered.mp (id ▸ h))
  exact higher h away

end Tree

end CutOverlaps.History.Tail
end

/-! Leg readouts and their joint law. Either leg can be resampled in full, holding the other track and all auxiliary packets fixed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
attribute [local instance] Digit.flat_prob
namespace Ink
variable {r : ℕ → ℕ} {b : ℕ} [NeZero b]

def sitesA (r : ℕ → ℕ) (p : Spot) (a : Fin (r p.2)) := leftSite p a.val
def sitesB (r : ℕ → ℕ) (p : Spot) (a : Fin (r p.2)) := rightSite p a.val

theorem injA (r : ℕ → ℕ) (p : Spot) : Function.Injective (sitesA r p) := by
  intro a b e
  unfold sitesA leftSite at e
  ext
  omega

theorem injB (r : ℕ → ℕ) (p : Spot) : Function.Injective (sitesB r p) := by
  intro a b e
  unfold sitesB rightSite at e
  ext
  omega

abbrev readA (r : ℕ → ℕ) (p : Spot) (x : Path (Fin b)) := Ribbon.read (sitesA r p) x
abbrev readB (r : ℕ → ℕ) (p : Spot) (x : Path (Fin b)) := Ribbon.read (sitesB r p) x

def pair (r : ℕ → ℕ) (p : Spot) (z : Tracks b) := (readA r p z.1,readB r p z.2)

def price (r : ℕ → ℕ) (p : Spot) (z : Tracks b) := Digit.entry _ (pair r p z)

theorem uniform (r : ℕ → ℕ) (p : Spot) :
    MeasurePreserving (pair (b := b) r p) (raw b) (Digit.pair (b^(r p.2))).base :=
  (Ribbon.flat _ (injA r p)).prod (Ribbon.flat _ (injB r p))

theorem price_m (r : ℕ → ℕ) (p : Spot) : Measurable (price (b := b) r p) :=
  (Digit.pair _).known.comp (uniform r p).measurable

def resetA (p : Spot) (z : Noise r b) (a : Fin (b^(r p.2))) : Noise r b :=
  ((Ribbon.write (sitesA r p) z.1.1 a,z.1.2),z.2)

def resetB (p : Spot) (z : Noise r b) (a : Fin (b^(r p.2))) : Noise r b :=
  ((z.1.1,Ribbon.write (sitesB r p) z.1.2 a),z.2)

theorem refreshA (p : Spot) :
    MeasurePreserving (fun u : Noise r b × Fin (b^(r p.2)) => resetA p u.1 u.2)
      ((law r b).prod (Digit.flat (b^(r p.2)))) (law r b) :=
  Refresh.left (Refresh.left (Ribbon.refresh _ (injA r p)) (Ribbon.iid b))
    (Line.independent (seed r b))

theorem refreshB (p : Spot) :
    MeasurePreserving (fun u : Noise r b × Fin (b^(r p.2)) => resetB p u.1 u.2)
      ((law r b).prod (Digit.flat (b^(r p.2)))) (law r b) :=
  Refresh.left (Refresh.right (Ribbon.refresh _ (injB r p)) (Ribbon.iid b))
    (Line.independent (seed r b))

theorem price_resetA (p : Spot) (z : Noise r b) (a : Fin (b^(r p.2))) :
    price r p (resetA p z a).1 = Digit.entry _ (a,readB r p z.1.2) := by
  simp only [price,pair,resetA,readA,Ribbon.read_write _ (injA r p)]

theorem price_resetB (p : Spot) (z : Noise r b) (a : Fin (b^(r p.2))) :
    price r p (resetB p z a).1 = Digit.entry _ (readA r p z.1.1,a) := by
  simp only [price,pair,resetB,readB,Ribbon.read_write _ (injB r p)]

end Ink

end CutOverlaps.History.Tail
end

/-! For an arbitrary separated family, retain the first track and replace the second leg at each centre by the cyclic shift dictated by the packet. The family itself may be a measurable function of the path. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
attribute [local instance] Digit.flat_prob
namespace Ink
variable {r : ℕ → ℕ} {b : ℕ}

abbrev Index (r : ℕ → ℕ) := Σ p : Spot, Fin (r p.2)

def active (r : ℕ → ℕ) (W : Set Spot) (k : ℤ) (u : Index r) :=
  u.1 ∈ W ∧ sitesB r u.1 u.2 = k

def color (p : Spot) (z : Noise r b) :=
  readA r p z.1.1 - z.2 p.1 p.2

def atIndex (u : Index r) (z : Noise r b) :=
  (Ribbon.code b (r u.1.2)).symm (color u.1 z) u.2

def paint (W : Set Spot) (z : Noise r b) : Tracks b :=
  (z.1.1,fun k => if h : ∃ u, active r W k u then atIndex h.choose z else z.1.2 k)

theorem one {W : Set Spot} (h : Separated r W) {k : ℤ} {u v : Index r}
    (hu : active r W k u) (hv : active r W k v) : u = v := by
  obtain ⟨p,i⟩ := u
  obtain ⟨q,j⟩ := v
  obtain rfl := h.right hu.1 hv.1 i.isLt j.isLt (hu.2.trans hv.2.symm)
  exact congrArg (Sigma.mk p) (injB r p (hu.2.trans hv.2.symm))

theorem value {W : Set Spot} (h : Separated r W) {k : ℤ} {u : Index r}
    (hu : active r W k u) (z : Noise r b) : (paint W z).2 k = atIndex u z := by
  have e : ∃ u, active r W k u := ⟨u,hu⟩
  simp only [paint,dif_pos e,one h e.choose_spec hu]

theorem colored {W : Set Spot} (h : Separated r W) {p : Spot} (hp : p ∈ W)
    (z : Noise r b) (i : Fin (r p.2)) :
    (paint W z).2 (sitesB r p i) = (Ribbon.code b (r p.2)).symm (color p z) i :=
  value h (u := ⟨p,i⟩) ⟨hp,rfl⟩ z

theorem idle {W : Set Spot} {k : ℤ} (h : ¬∃ u, active r W k u) (z : Noise r b) :
    (paint W z).2 k = z.1.2 k := by simp only [paint,dif_neg h]

theorem color_m (p : Spot) : Measurable (color (b := b) (r := r) p) := by
  have a : Measurable (fun z : Noise r b => readA r p z.1.1) :=
    (Ribbon.read_m _).comp (measurable_fst.comp measurable_fst)
  have c : Measurable (fun z : Noise r b => z.2 p.1 p.2) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  exact (measurable_of_countable (fun y : Fin (b^(r p.2)) × Fin (b^(r p.2)) =>
    y.1-y.2)).comp (a.prodMk c)

theorem index_m (u : Index r) : Measurable (atIndex (b := b) u) :=
  (measurable_of_countable (fun a => (Ribbon.code b (r u.1.2)).symm a u.2)).comp (color_m _)

theorem fixed (P : Prop) : MeasurableSet { _x : X | P } := by
  by_cases h : P <;> simp [h]

theorem variable_m {W : X → Set Spot} {f : X → Noise r b}
    (sep : ∀ x, Separated r (W x)) (mw : ∀ p, MeasurableSet {x | p ∈ W x})
    (hf : Measurable f) : Measurable (fun x => paint (W x) (f x)) := by
  refine (measurable_fst.comp (measurable_fst.comp hf)).prodMk (measurable_pi_iff.mpr ?_)
  intro k U hU
  let E := fun u : Index r => {x | active r (W x) k u}
  have me (u : Index r) : MeasurableSet (E u) :=
    (mw u.1).inter (fixed _)
  let D := {x | (f x).1.2 k ∈ U}
  have md : MeasurableSet D :=
    ((measurable_pi_apply _).comp (measurable_snd.comp (measurable_fst.comp hf))) hU
  have e : (fun x => (paint (W x) (f x)).2 k) ⁻¹' U =
      ((⋃ u, E u)ᶜ ∩ D) ∪ ⋃ u, E u ∩ {x | atIndex u (f x) ∈ U} := by
    ext x
    simp only [E,D,mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_setOf_eq]
    constructor
    · intro hx
      by_cases a : ∃ u, active r (W x) k u
      · obtain ⟨u,hu⟩ := a
        exact Or.inr ⟨u,hu,value (sep x) hu (f x) ▸ hx⟩
      exact Or.inl ⟨a,idle a (f x) ▸ hx⟩
    rintro (⟨a,hx⟩ | ⟨u,hu,hx⟩)
    · rwa [idle a]
    rwa [value (sep x) hu]
  change MeasurableSet ((fun x => (paint (W x) (f x)).2 k) ⁻¹' U)
  rw [e]
  exact ((MeasurableSet.iUnion me).compl.inter md).union (MeasurableSet.iUnion fun u =>
    (me u).inter (((index_m u).comp hf) hU))

theorem paint_m {W : Set Spot} (sep : Separated r W) : Measurable (paint (b := b) (r := r) W) :=
  variable_m (W := fun _ => W) (fun _ => sep) (fun _ => fixed _) measurable_id

end Ink

end CutOverlaps.History.Tail
end

/-! Inserting a fresh peak is exactly a rewrite of the previously unused second track, with the row selected by the untouched first track. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
attribute [local instance] Digit.flat_prob
namespace Ink
variable {r : ℕ → ℕ} {b : ℕ}

variable {W : Set Spot} {p : Spot}

theorem freeB (h : Separated r (insert p W)) (fresh : p ∉ W) (i : Fin (r p.2)) :
    ¬∃ u, active r W (sitesB r p i) u := by
  rintro ⟨⟨q,j⟩,hq,e⟩
  have eq : q = p := h.right (mem_insert_of_mem p hq) (mem_insert _ _) j.isLt i.isLt e
  exact fresh (eq ▸ hq)

theorem same_pair (h : Separated r (insert p W)) (fresh : p ∉ W) (z : Noise r b) :
    pair r p (paint W z) = pair r p z.1 := by
  refine Prod.ext rfl ?_
  exact congrArg (Ribbon.code b (r p.2)) (funext fun i => idle (freeB h fresh i) z)

theorem insert_eq (h : Separated r (insert p W)) (fresh : p ∉ W)
    (z : Noise r b) (d : Packet r b) :
    paint (insert p W) (reroll p.1 z d) =
      paint W (resetB p z (readA r p z.1.1 - d p.2)) := by
  have sep := h.mono (subset_insert p W)
  refine Prod.ext rfl ?_
  funext k
  by_cases hp : k ∈ range (sitesB r p)
  · obtain ⟨i,rfl⟩ := hp
    rw [colored h (mem_insert p W),idle (freeB h fresh i)]
    simp only [color,reroll,Function.update_self,resetB,Ribbon.write_in _ (injB r p)]
  by_cases act : ∃ u, active r W k u
  · obtain ⟨⟨q,j⟩,hq,eq⟩ := act
    have ne : q.1 ≠ p.1 := by
      intro e
      have id := h.unique q (mem_insert_of_mem p hq) p (mem_insert _ _) e
      exact fresh (id ▸ hq)
    rw [value sep (u := ⟨q,j⟩) ⟨hq,eq⟩,value h (u := ⟨q,j⟩) ⟨mem_insert_of_mem p hq,eq⟩]
    simp only [atIndex,color,reroll,Function.update_of_ne ne,resetB]
  have idle' : ¬ ∃ u, active r (insert p W) k u := by
    rintro ⟨⟨q,j⟩,hq,eq⟩
    change q ∈ insert p W at hq
    rcases hq with rfl | hq
    · exact hp ⟨j,eq⟩
    exact act ⟨⟨q,j⟩,hq,eq⟩
  rw [idle idle',idle act]
  exact (Ribbon.write_out _ _ _ hp).symm

end Ink

end CutOverlaps.History.Tail
end

/-! Conditional likelihood for any finite set of restored peaks, in the presence of an arbitrary background of internal peaks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
attribute [local instance] Digit.flat_prob
namespace Ink
variable {r : ℕ → ℕ} {b : ℕ} [NeZero b]

theorem resampling {μ : Measure X} {ν : Measure Y} [SFinite ν] {g : X × Y → X}
    (pres : MeasurePreserving g (μ.prod ν) μ) {f : X → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ x, (∫⁻ y, f (g (x,y)) ∂ν) ∂μ = ∫⁻ x, f x ∂μ :=
  (lintegral_prod (fun z => f (g z)) (mf.comp pres.measurable).aemeasurable).symm.trans
    (pres.lintegral_comp mf)

theorem insert_test {W : Set Spot} {p : Spot} (h : Separated r (insert p W)) (fresh : p ∉ W)
    {f : Tracks b → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ z, f (paint (insert p W) z) ∂law r b =
      ∫⁻ z, price r p (paint W z) * f (paint W z) ∂law r b := by
  have m := paint_m (b := b) (h.mono (subset_insert p W))
  have first := resampling (packet (r := r) (b := b) p.1) (mf.comp (paint_m h))
  have second := resampling (refreshB (r := r) (b := b) p) (((price_m r p).comp m).mul (mf.comp m))
  refine first.symm.trans (Eq.trans ?_ second)
  apply lintegral_congr
  intro z
  simp only [Function.comp_apply,insert_eq h fresh,price,same_pair h fresh]
  exact (draw p.2 (readA r p z.1.1) (fun v => f (paint W (resetB p z v)))).trans
    (lintegral_congr fun v => congrArg (fun t => t * f (paint W (resetB p z v)))
      (price_resetB p z v).symm)

def score (r : ℕ → ℕ) (F : Finset Spot) (z : Tracks b) :=
  ∏ p ∈ F, price r p z

theorem score_m (r : ℕ → ℕ) (F : Finset Spot) : Measurable (score (b := b) r F) :=
  Finset.measurable_fun_prod _ (fun p _ => price_m _ p)

theorem finite_test {W : Set Spot} {F : Finset Spot} (h : Separated r (↑F ∪ W))
    (fresh : ∀ p ∈ F, p ∉ W) {f : Tracks b → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ z, f (paint (↑F ∪ W) z) ∂law r b =
      ∫⁻ z, score r F (paint W z) * f (paint W z) ∂law r b := by
  induction F using Finset.induction_on generalizing f with
  | empty => simp [score]
  | @insert p F hp ih =>
    rw [Finset.coe_insert,Set.insert_union] at h ⊢
    have newp : p ∉ (↑F ∪ W) := by
      rintro (e|e)
      · exact hp e
      exact fresh p (Finset.mem_insert_self _ _) e
    refine (insert_test h newp mf).trans ?_
    have old := h.mono (subset_insert p (↑F ∪ W))
    have dis (q : Spot) (hq : q ∈ F) := fresh q (Finset.mem_insert_of_mem hq)
    refine (ih old dis ((price_m r p).mul mf)).trans (lintegral_congr ?_)
    intro z
    rw [score,score,Finset.prod_insert hp,mul_assoc,mul_left_comm]

end Ink

end CutOverlaps.History.Tail
end

/-! Restoring the peaks that cross a cut. The finite product of likelihoods is measurable jointly in the state path and the two observed digit tracks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink
attribute [local instance] Digit.flat_prob
namespace Tree
variable (t : Tree) (n : ℕ) {b : ℕ} [NeZero b]

def cutList (x : Path ℕ) := (t.separated n x).at_most_two.toFinset

theorem cut_iff (x : Path ℕ) (p : Spot) : p ∈ t.cutList n x ↔ p ∈ t.atCut n x :=
  Set.Finite.mem_toFinset _

theorem cut_list (x : Path ℕ) : ↑(t.cutList n x) = t.atCut n x :=
  Set.ext (t.cut_iff n x)

theorem cut_known (p : Spot) : MeasurableSet {x | p ∈ t.atCut n x} :=
  (t.peaks_m n p).inter (fixed _)

theorem inside_known (p : Spot) : MeasurableSet {x | p ∈ t.inside n x} :=
  (t.peaks_m n p).inter (fixed _)

theorem inside_sep (x : Path ℕ) : Separated (t.radius n) (t.inside n x) :=
  (t.separated n x).mono inter_subset_left

theorem cut_fiber (F : Finset Spot) : MeasurableSet {x | t.cutList n x = F} := by
  have eq : {x | t.cutList n x = F} = ⋂ p : Spot, {x | p ∈ t.atCut n x ↔ p ∈ F} := by
    ext x
    simp only [mem_iInter,mem_setOf_eq,←t.cut_iff,Finset.ext_iff]
  rw [eq]
  apply MeasurableSet.iInter
  intro p
  by_cases h : p ∈ F
  · simpa only [h,iff_true] using t.cut_known n p
  simp only [h,iff_false]
  exact (t.cut_known n p).compl

def likelihood (x : Path ℕ) (z : Tracks b) : ℝ≥0∞ := Ink.score (t.radius n) (t.cutList n x) z

theorem likelihood_m {g : X → Path ℕ} {h : X → Tracks b} (mg : Measurable g) (mh : Measurable h) :
    Measurable (fun x => t.likelihood n (g x) (h x)) := by
  intro U hU
  have eq : (fun x => t.likelihood n (g x) (h x)) ⁻¹' U =
      ⋃ F : Finset Spot, {x | t.cutList n (g x) = F} ∩ {x | Ink.score (t.radius n) F (h x) ∈ U} := by
    ext x
    simp only [likelihood,mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq,exists_eq_left']
  rw [eq]
  exact MeasurableSet.iUnion fun F => (mg (t.cut_fiber n F)).inter
    (((score_m _ F).comp mh) hU)

theorem cut_test (x : Path ℕ) {f : Tracks b → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ z, f (paint (t.peaks n x) z) ∂law (t.radius n) b =
      ∫⁻ z, t.likelihood n x (paint (t.inside n x) z) * f (paint (t.inside n x) z)
        ∂law (t.radius n) b := by
  have restore : (↑(t.cutList n x) : Set Spot) ∪ t.inside n x = t.peaks n x := by
    rw [t.cut_list,atCut,inside,←inter_union_distrib_left]
    ext p
    simp only [mem_inter_iff,mem_union,mem_setOf_eq,or_not,and_true]
  have h := finite_test (r := t.radius n) (F := t.cutList n x) (W := t.inside n x)
    (restore.symm ▸ t.separated n x) (fun p hp e => e.2 ((t.cut_iff n x p).mp hp).2) mf
  rw [restore] at h
  exact h

variable {t n} {x : Path ℕ} {p : Spot}

theorem restore_sep (h : p ∈ t.atCut n x) : Separated (t.radius n) (insert p (t.inside n x)) :=
  (t.separated n x).mono (insert_subset h.1 inter_subset_left)

theorem fresh (h : p ∈ t.atCut n x) : p ∉ t.inside n x := fun e => e.2 h.2

omit [NeZero b] in
theorem unused (h : p ∈ t.atCut n x) (z : Noise (t.radius n) b) :
    pair (t.radius n) p (paint (t.inside n x) z) = pair (t.radius n) p z.1 :=
  same_pair (restore_sep h) (fresh h) z

theorem one_peak {j : ℕ} (e : x 0 = j+1) (h : p ∈ t.atCut n x) (z : Tracks b) :
    t.likelihood n x z = Ink.price (t.radius n) p z := by
  have eq : t.cutList n x = {p} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(t.cut_iff n x p).mpr h,fun q hq => single e ((t.cut_iff n x q).mp hq) h⟩
  rw [likelihood,eq,Ink.score,Finset.prod_singleton]

theorem no_peak (h : ¬∃ p, p ∈ t.atCut n x) (z : Tracks b) : t.likelihood n x z = 1 := by
  have eq : t.cutList n x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun p hp => h ⟨p,(t.cut_iff n x p).mp hp⟩
  rw [likelihood,eq,Ink.score,Finset.prod_empty]

end Tree

end CutOverlaps.History.Tail
end
