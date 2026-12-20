import WeightedSpectrum.FourMix

/-! All powers of either code can be cut at any prescribed original
length. The resulting paths are injectively indexed by complete maps. -/

noncomputable section
namespace WeightedSpectrum.Four.Code
open Finset
open scoped Classical

variable {S : System} {p : Law} {N : ℕ} (C : Code S p N)

def select (n : ℕ) (g : Label) : Word :=
  if h : g ∈ C.maps n then Classical.choose (C.realization h) else []

theorem select_spec {n : ℕ} {g : Label} (hg : g ∈ C.maps n) :
    (C.select n g).length = n*N ∧ S.output (C.select n g) = g ∧
      weight p.prob (C.select n g) = C.prob^n := by
  rw [select, dif_pos hg]
  exact Classical.choose_spec (C.realization hg)

def pieces (n : ℕ) (g : Label) : List Label :=
  S.cut n N (C.select n g)

theorem join_pieces {n : ℕ} {g : Label} (hg : g ∈ C.maps n) :
    join (C.pieces n g) = g :=
  (S.cut_spec (C.select_spec hg).1).2.trans (C.select_spec hg).2.1

def batch (n : ℕ) (hd : 0 < C.digits.card) : Batch (S.products n) N where
  samples := (C.maps n).image (C.pieces n)
  present := by
    have hm : 0 < (C.maps n).card := by rw [C.maps_card]; exact pow_pos hd _
    exact (card_pos.mp hm).image _
  legal := by
    intro w hw
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
    exact (S.cut_spec (C.select_spec hg).1).1

theorem batch_card (n : ℕ) (hd : 0 < C.digits.card) :
    (C.batch n hd).samples.card = C.digits.card^n := by
  refine (card_image_iff.mpr ?_).trans (C.maps_card n)
  intro g hg g' hg' he
  exact (C.join_pieces hg).symm.trans ((congrArg join he).trans (C.join_pieces hg'))

def time : ℝ := -Real.log ((C.r : ℝ)/C.D)
def cost : ℝ := -Real.log C.prob

theorem batch_time (n : ℕ) (hd : 0 < C.digits.card) :
    (C.batch n hd).price (fun x => -Real.log x.1) = n * C.time := by
  apply Batch.price_constant
  intro w hw
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
  rw [pieces, S.cut_duration (C.select_spec hg).1, (C.select_spec hg).2.1, C.slope hg,
    Real.log_pow, time, mul_neg]

theorem batch_cost (n : ℕ) (hd : 0 < C.digits.card) :
    (C.batch n hd).price (fun x => -Real.log (S.reference p n x)) ≤ n * C.cost := by
  apply Batch.price_le
  intro w hw
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
  refine (S.cut_cost p (C.select_spec hg).1).trans_eq ?_
  rw [(C.select_spec hg).2.2, Real.log_pow, cost, mul_neg]

end WeightedSpectrum.Four.Code
