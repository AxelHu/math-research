import HolomorphicOverlaps.PlaneArrow

/-!
# Quantitative conjugacy along arbitrary finite packet lists

Both tracked points have their own honest path in the physical domain.
The estimate compares the two paths without requiring invariance of
that domain under any representative.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {ι U X Y : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ}
  {S : X → ℂ → ℂ} {R : Y → ℂ → ℂ} {f : U → PartialEquiv Y X}
  {ε B δ : ℝ} {m : ℕ} {c : Coding ι U m}

lemma act_equation {a : Packet ι} (ha : Padded Ω φ L δ m a.act a.den a.num a.undo)
    (c : Coding ι U m) {x : ℂ} (hx : x ∈ L) :
    c.map φ (report c a).1 (a.act x) = c.map φ (report c a).2 x := by
  simp only [Coding.map, report, c.recover a.den ha.denominator,
    c.recover a.num ha.numerator]
  exact ha.identity x hx

theorem valid.error {w : List (Packet ι)} (hw : valid Ω φ L δ m w)
    (hd : D ⊆ L) (hs : Secants L (c.map φ) B) (h : Witness D L (c.map φ) f S R ε)
    {y : Y} (hy : y ∈ (travel f (reports c w)).source)
    {x z : ℂ} (hx : x ∈ domain D w) (hz : z ∈ domain D w) :
    ε + ‖R (travel f (reports c w) y) (eval w x) - eval w z‖ ≤
      cost B ^ w.length * (ε + ‖R y x - z‖) := by
  induction w generalizing x z y with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    exact le_rfl
  | cons a w ih =>
    change Keeps D (a.act :: steps w) x at hx
    change Keeps D (a.act :: steps w) z at hz
    have h₁ : y ∈ (compareMap f (report c a)).source := hy.1
    have h₂ : compareMap f (report c a) y ∈ (travel f (reports c w)).source := hy.2
    have ha := hw a List.mem_cons_self
    have hstep := h.compare hs hd h₁ hx.start hx.tail.start hz.start hz.tail.start
      (act_equation ha c (hd hx.start)) (act_equation ha c (hd hz.start))
    have hb := hs.positive
    have hc : 0 ≤ cost B := by unfold cost; positivity
    rw [List.length_cons, pow_succ, mul_assoc]
    exact (ih hw.tail h₂ hx.tail hz.tail).trans
      (mul_le_mul_of_nonneg_left hstep (pow_nonneg hc _))

end HolomorphicOverlaps.Packet
