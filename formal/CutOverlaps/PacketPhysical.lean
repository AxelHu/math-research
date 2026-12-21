import CutOverlaps.PacketEnds

/-! A physical-history budget. Both the probability of future
activation and the terminal entropy refer to the original product
law on its actual level-t cell. No independent copy occurs here. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)
    (θ : K → Fin 3) (t : ℕ) (x : Samples p) (S : Finset (Fin m))

def panel := label (fun z : Samples p => fun i => tags f Y θ t i ((p i).value (z i)))

theorem panel_eq : (panel p f Y θ t).atPoint x = cells p (tags f Y θ t) x := by
  ext z
  exact ⟨fun e i _ => congrFun e i,fun h => funext fun i => h i (Set.mem_univ _)⟩

def actual := rows p (tags f Y θ t) x

def chance (n : ℕ) (η : ℝ) :=
  (Narrow.copies p).real ((panel p f Y θ t).atPoint x ∩ eventAt p f Y θ S n η) /
    (Narrow.copies p).real ((panel p f Y θ t).atPoint x)

theorem chance_eq {n : ℕ} (h : t ≤ n) (η : ℝ) :
    oldRate (actual p f Y θ t x) f (useOld Y S) θ n η = chance p f Y θ t x S n η := by
  rw [chance,panel_eq]
  exact rate_rows p f Y θ S h x η

def observedPrice (B : Set (Samples p)) (Y : Samples p → Space K) (n : ℕ) :=
  H (Kernel.sample (Narrow.copies p) B).mass n
    (fun y => Y ((Kernel.sample (Narrow.copies p) B).value y))

def terminal (n : ℕ) :=
  localH (Narrow.copies p) (panel p f Y θ t) (partialSum p Y S) (t+n) x

theorem terminal_eq (n : ℕ) :
    H (Narrow.copies (actual p f Y θ t x)) (t+n)
      (partialSum (actual p f Y θ t x) Y S) = terminal p f Y θ t x S n := by
  let D := tags f Y θ t
  have h := local_price (rows_law p D x) (sample_law _ _ (rows_live p D x))
    (fun w => (Natural.grid K).cell (t+n) (partialSum p Y S w))
  change _ = observedPrice p ((panel p f Y θ t).atPoint x) (partialSum p Y S) (t+n)
  rw [panel_eq]
  exact h

variable (j : Fin m) (v : Space K)

def charge (n : ℕ) :=
  H ((actual p f Y θ t x) j).mass n (readCurrent (actual p f Y θ t x) Y j t v)

def tests (q k : ℕ) (δ : ℝ)
    (e : ℕ → Fin ((actual p f Y θ t x) j).size → ℝ) :=
  ∀ i < q, current_gap ((actual p f Y θ t x) j).mass
    (readCurrent (actual p f Y θ t x) Y j t v) (i*k) k δ (e i)

def errors (q : ℕ) (e : ℕ → Fin ((actual p f Y θ t x) j).size → ℝ) :=
  ∑ i ∈ range q, ∫ y, e i y ∂((actual p f Y θ t x) j).mass

theorem physical [Nonempty K] {q r b k : ℕ} {δ η : ℝ}
    {e : ℕ → Fin ((actual p f Y θ t x) j).size → ℝ}
    (hj : j ∉ S) (hc : tests p f Y θ t x j v q k δ e) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hr : 0 < r) (hb : 2 * Fintype.card K * 2^k ≤ 2^b) (l : ℕ) :
    2*δ*k*(∑ i ∈ range q, chance p f Y θ t x S (t+i*k+b) η) ≤
      (q:ℝ) * (2*δ*k*((4:ℝ)^b/(r*η)) + overhead (Fintype.card K)) +
      errors p f Y θ t x j q e + 4*Fintype.card K +
      r * (terminal p f Y θ t x (insert j S) (q*k+l) -
        charge p f Y θ t x j v (q*k+l) + 3*Fintype.card K) := by
  let d := actual p f Y θ t x
  have h := one_copy (d j).mass (readCurrent d Y j t v) d f (useOld Y S)
    θ t v hc hδ hη hr hb l
  have he (i : ℕ) := chance_eq p f Y θ t x S (n := t+i*k+b) (by omega) η
  rw [joint_price d Y S j hj,terminal_eq] at h
  dsimp only [d] at h
  simp_rw [he] at h
  exact h

end CutOverlaps.Dictionary.Packet
