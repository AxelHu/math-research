import CutOverlaps.CostGeometry
import CutOverlaps.FrameDistance
import CutOverlaps.LedgerExchange
import CutOverlaps.WordConditionalRate

/-! Conditional partial sums versus terminal-history proxies. The
prediction of a residual is transferred only after averaging on its
terminal cell. All estimates below are valid on a finite table. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer

structure Window {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (Q : Measure F) [IsProbabilityMeasure Q] (K : Type*) [Fintype K] (D : ℕ) where
  history : ℕ → Cells F
  live : ∀ t x, 0 < Q.real ((history t).atPoint x)
  nest : ∀ i j, i ≤ j → (history j).refines (history i)
  valid : ℕ → F → Prop
  known : ∀ t x, ∀ y ∈ (history t).atPoint x, valid t y ↔ valid t x
  part : ℕ → F → Space K
  drift : ℕ → F → ℝ
  paid : ∀ t u, t ≤ u → ∀ x,
    2^u * Ledger.scatter Q (history u) (part t) x ≤ drift u x
  point : F → Space K
  mark : F → RatioMark K
  tagged : ∀ t, Kernel.reads (history t) mark
  start : ∀ t x, 2^t * dist (part t x) (point x) ≤ 1
  stop : ∀ t x, valid t x → 2^(t+D) * dist (part t x) (point x) ≤ 1
  clock : ∀ t x, valid t x → t+D ≤ Natural.depth (mark x)

end CutOverlaps.Dictionary

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Window
open Transfer Cells Tariff Ledger

variable {F K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] [Fintype K] {Q : Measure F} [IsProbabilityMeasure Q]
    {D : ℕ} (w : Window Q K D)
    (P : Measure F) [IsProbabilityMeasure P]

def estimate (t u : ℕ) := Ledger.center Q (w.history u) (w.part t)

def proxy (t : ℕ) (x : F) :=
  if w.valid t x then diff (t+D) (w.estimate t (t+D) x) (w.estimate t t x) else 0

def remainder (t : ℕ) (x : F) :=
  diff (t+D) (w.part t x) (w.estimate t (t+D) x)

def incurred (t : ℕ) (x : F) :=
  if w.valid t x then Ledger.cost Q (w.history t) (fun z => (Natural.grid K).cell (t+D) (w.part t z)) x
  else 0

def bid (t : ℕ) := test P (w.history t) (w.proxy t) (limit K D)

def charge (t : ℕ) (x : F) := capped (limit K D) (code 0 (w.remainder t x))

def fee (t : ℕ) := avg Q (w.history (t+D)) (w.charge t)

theorem endpoint (t : ℕ) : (w.history (t+D)).refines (w.history t) :=
  w.nest _ _ (Nat.le_add_right _ _)

theorem shift_readable (t : ℕ) : Kernel.reads (w.history (t+D)) (w.proxy t) := by
  intro x y hy
  have a := w.endpoint t x hy
  simp only [proxy,estimate,w.known t _ _ a,center_stable Q _ _ hy,center_stable Q _ _ a]

theorem tests :
    History.adapted (w.bid P) w.history (s := D) ∧
      History.adapted w.fee w.history (s := D) := by
  constructor
  · intro t x y hy
    unfold bid test
    rw [mass_fixed _ _ _ (w.endpoint t x hy),w.shift_readable t x y hy]
  intro t x y hy
  exact Ledger.stable Q hy _

theorem bid_range (t : ℕ) (x : F) : 0 ≤ w.bid P t x ∧ w.bid P t x ≤ limit K D :=
  test_range P _ _ (zero_le_one.trans (one_le _)) x

theorem fee_range (t : ℕ) (x : F) : 0 ≤ w.fee t x ∧ w.fee t x ≤ limit K D := by
  have r (y) : 0 ≤ w.charge t y ∧ w.charge t y ≤ limit K D :=
    clipped (zero_le_one.trans (one_le D)) (code_pos 0 _).le ((valid_code 0).le_one _)
  constructor
  · rw [fee,←avg_fixed Q (w.history (t+D)) x 0]
    exact avg_mono _ (w.live _ _) fun y _ => (r y).1
  unfold fee
  conv_rhs => rw [←avg_fixed Q (w.history (t+D)) x (limit K D)]
  exact avg_mono _ (w.live _ _) fun y _ => (r y).2

theorem as_pair (t : ℕ) (x : F) :
    w.incurred t x ≤ Ledger.cost Q (w.history t) (w.proxy t) x +
      Ledger.cost Q (w.history t) (w.remainder t) x := by
  rw [incurred]
  split
  · rename_i ok
    let d := Kernel.sample Q ((w.history t).atPoint x)
    let g i := (Natural.grid K).cell (t+D) (w.part t (d.value i))
    let Z i := w.proxy t (d.value i)
    let R i := w.remainder t (d.value i)
    have e (i) : g i = R i + Z i + (Natural.grid K).cell (t+D) (w.estimate t t x) := by
      have h : d.value i ∈ (w.history t).atPoint x := Kernel.supported Q _ (w.live t x) i
      have a : w.estimate t t (d.value i) = w.estimate t t x := center_stable _ _ _ h
      simp only [g,R,Z,remainder,proxy,if_pos ((w.known t _ _ h).mpr ok),a,diff]
      abel
    have r : ((label Z).pair (label R)).refines (label g) := by
      intro i j h
      change g j = g i
      rw [e j,e i,show Z j = Z i from h.1,show R j = R i from h.2]
    exact (Shared.monotone d.mass r (blank _)).trans (Shared.pair d.mass _ _ _)
  exact add_nonneg (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)

theorem drift_nn (u : ℕ) (x : F) : 0 ≤ w.drift u x := by
  refine le_trans ?_ (w.paid u u le_rfl x)
  unfold Ledger.scatter
  rw [sample_eq]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => dist_nonneg)

theorem coarse (t : ℕ) (x : F) (Z : F → K → ℤ) (r : F → ℝ) (c : ℝ)
    (bound : ∀ y, size (Z y)/2^D ≤ Tariff.dim K * (1+2^t*r y))
    (d : avg Q (w.history t) r x ≤ c*Ledger.scatter Q (w.history t) (w.part t) x)
    (nn : 0 ≤ c) :
    avg Q (w.history t) (fun y => size (Z y)) x/2^D ≤ Tariff.dim K * (1+c*w.drift t x) := by
  have h := avg_mono Q (w.live t x) (f := fun y => size (Z y)/2^D)
    (g := fun y => Tariff.dim K*(1+2^t*r y)) (fun y _ => bound y)
  rw [avg_scale,avg_add,avg_fixed,avg_scale] at h
  have e := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (2:ℝ)^t)
  have p := mul_le_mul_of_nonneg_left (w.paid t t le_rfl x) nn
  have m : 2^t*avg Q (w.history t) r x ≤ c*w.drift t x := by linarith only [e,p]
  have eq : avg Q (w.history t) (fun y => size (Z y)) x/2^D =
      avg Q (w.history t) (fun y => size (Z y)/2^D) x := by
    rw [sample_eq,sample_eq,integral_div]
  rw [eq]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right m _) dim_nn)

end CutOverlaps.Dictionary.Window
