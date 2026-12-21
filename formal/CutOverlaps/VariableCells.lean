import CutOverlaps.OffsetPrices

noncomputable section

/-! A conditional list estimate for an absolute grid
whose level is known from the conditioning data. -/

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Natural
open Transfer Cells

variable {K : Type*} [Fintype K]

def grid (K : Type*) [Fintype K] := Reference.grid (fun _ : K => (0:Fin 3))

theorem label (j : ℕ) (x : Space K) (k : K) :
    (grid K).cell j x k = ⌊(2:ℝ)^j * x k⌋ := by
  change ((Dyadic.euclidean K).shifted (fun _ => ((0:Fin 3).val:ℝ)/3)).cell j x k = _
  rw [Dyadic.Chart.label]
  simp [Dyadic.euclidean]

theorem neighbor {x y : Space K} {j w : ℕ} (h : (2:ℝ)^j * dist x y ≤ w) (k : K) :
    (grid K).cell j x k ≤ (grid K).cell j y k + (w:ℤ) := by
  rw [label,label]
  have b := (mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y k)
    (by positivity : 0 ≤ (2:ℝ)^j)).trans h
  rw [Real.dist_eq] at b
  have t := (mul_le_mul_of_nonneg_left (le_abs_self (x k - y k))
    (by positivity : 0 ≤ (2:ℝ)^j)).trans b
  rw [mul_sub] at t
  have h' := Int.floor_mono (sub_le_iff_le_add'.mp t)
  rw [Int.floor_add_natCast] at h'
  exact h'

def options (K : Type*) [Fintype K] (w : ℕ) := (2*w+1)^Fintype.card K

def fee (K : Type*) [Fintype K] (w : ℕ) := bits (1 / options K w)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    {Z : Cells Ω}
    (level : Ω → ℕ) (point : Ω → Space K) {w : ℕ}

def cells := Dictionary.label (fun x => (grid K).cell (level x) (point x))

theorem lists (fixed : ∀ x y, y ∈ Z.atPoint x → level y = level x)
    (close : ∀ x y, y ∈ Z.atPoint x → (2:ℝ)^level x * dist (point x) (point y) ≤ w) :
    Lists (cells level point) Z (options K w) := by
  intro x
  let g (y : Ω) := (grid K).cell (level y) (point y)
  let U (e : K → Fin (2*w+1)) := {y : Ω |
    g y = fun k => g x k + ((e k).val:ℤ) - (w:ℤ)}
  refine ⟨Finset.univ.image U,card_image_le.trans ?_,?_⟩
  · simp [options]
  intro y hy
  have a (k) : g x k ≤ g y k + (w:ℤ) := by
    unfold g
    rw [fixed _ _ hy]
    exact neighbor (close _ _ hy) k
  have b (k) : g y k ≤ g x k + (w:ℤ) := by
    unfold g
    rw [fixed _ _ hy]
    exact neighbor (by rw [dist_comm]; exact close _ _ hy) k
  let e : K → Fin (2*w+1) := fun k =>
    ⟨(g y k + (w:ℤ) - g x k).toNat,by have := b k; omega⟩
  refine mem_image.mpr ⟨e,mem_univ _,?_⟩
  have eq : g y = fun k => g x k + ((e k).val:ℤ) - (w:ℤ) := by
    funext k
    have := a k
    dsimp only [e]
    omega
  change {z | g z = _} = {z | g z = g y}
  rw [eq]

theorem bound (P : Measure Ω) [IsProbabilityMeasure P]
    (fixed : ∀ x y, y ∈ Z.atPoint x → level y = level x)
    (close : ∀ x y, y ∈ Z.atPoint x → (2:ℝ)^level x * dist (point x) (point y) ≤ w) :
    entropy P Set.univ (cells level point) Z ≤ fee K w := by
  have pos : 0 < options K w := by unfold options; positivity
  simpa only [probReal_univ,one_mul,fee] using
    (lists level point fixed close).price P pos MeasurableSet.univ

end CutOverlaps.Dictionary.Natural

/-! A cell at the actual word level indexed by
floor of the duration. Its image under any prefix
meets only boundedly many terminal cells. -/

open MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Natural
open Transfer

variable {K : Type*} [Fintype K]

def depth (r : RatioMark K) := ⌊bits r.ratio⌋₊

def localCell (r : RatioMark K) (x : Space K) :=
  (depth r, (grid K).cell (depth r) x)

def width (K : Type*) [Fintype K] := ⌈4*extent K⌉₊

theorem lower (r : RatioMark K) : 1 ≤ (2:ℝ)^(depth r+1)*r.ratio :=
  r.rounded.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) (Nat.ceil_le_floor_add_one (bits r.ratio))) r.pos.le)

theorem scale (q r : RatioMark K) :
    (2:ℝ)^(q*r).level*q.ratio ≤ 4*2^depth r := by
  apply le_of_mul_le_mul_right _ r.pos
  have lo := lower r
  rw [pow_succ] at lo
  have hi : (2:ℝ)^(q*r).level*(q.ratio*r.ratio) ≤ 2 := (q*r).rounded.2
  linarith only [lo,hi]

theorem close (q r : RatioMark K) {x y : Space K} (same : localCell r x = localCell r y) :
    (2:ℝ)^(q*r).level * dist (q.act x) (q.act y) ≤ width K := by
  have near : (2:ℝ)^depth r * dist x y ≤ extent K :=
    (grid K).small _ _ _ (Prod.mk.inj same).2
  rw [q.metric,←mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right (scale q r) dist_nonneg) ?_
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left near (by norm_num)) (Nat.le_ceil _)

end CutOverlaps.Dictionary.Natural
