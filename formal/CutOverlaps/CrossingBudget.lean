import CutOverlaps.CutStationary

/-! Every row has at most B late deterministic letter cuts. These
are charged at the trivial bound only. This uses no estimate on
the typical length, random stop or clock fluctuations. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer Packet Lags

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (hp : p.Positive)
open StationaryCut
variable {α δ ε : ℝ} {k B : ℕ}


def profileReady (p : Process A) (s : A → RatioMark K) (c : A → Space K)
    (α δ ε : ℝ) (k B : ℕ) :=
  ∀ i R : ℕ, B ≤ R → ∀ L : Path A → K → Fin 7, ∀ hL : Measurable L,
    (∫ w, defects p s c i R L hL k α δ w ∂law p i R L) ≤ ε*k

theorem early_late (f : ℕ → ℝ) (n t : ℕ) (ht : t ≤ n) (U V : ℝ)
    (early : ∀ i ≤ n, t ≤ n-i → f i ≤ U) (late : ∀ i, f i ≤ V + U) :
    (∑ i ∈ range (n+1), f i) ≤ (n+1:ℕ)*U + t*V := by
  let l := n+1-t
  have count : l+t = n+1 := by unfold l; omega
  rw [←count,sum_range_add]
  have e : (∑ i ∈ range l, f i) ≤ l*U := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s := range l)
      (fun i hi => early i (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega))
  have h : (∑ i ∈ range t, f (l+i)) ≤ t*(V+U) := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range t) (fun i _ => late (l+i))
  rw [Nat.cast_add]
  linarith only [e,h]

theorem deterministic_cost (j : Fin m) (θ : K → Fin 3) (d D : ℕ)
    (ha : 0 ≤ α) (hd : 0 ≤ δ) (ep : 0 < ε) (long : B ≤ n)
    (g : profileReady p s c α δ ε k B) :
    (∑ i ∈ range (a.len j+1),
      ((∫ x, a.cutLoss s c (a.laws hp) j θ k δ (a.joint hp) α i d x ∂a.joint hp) +
        inverseFee K D)) ≤
      (a.len j+1:ℕ)*(ε*k+inverseFee K D) + B*((α+2*δ)*k) := by
  refine early_late _ _ B (long.trans (a.short j)) _ _ ?_ ?_
  · intro i le enough
    rw [a.deterministic_view s c hp j θ i d le]
    exact add_le_add (g _ _ enough _ _) le_rfl
  intro i
  have e : (∫ x, a.cutLoss s c (a.laws hp) j θ k δ (a.joint hp) α i d x ∂a.joint hp) ≤
      (α+2*δ)*k := by
    refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite
      (g := fun _ => (α+2*δ)*k) fun _ => shortfall_cap _ _ _ _ ha hd) ?_
    rw [integral_const,probReal_univ,one_smul]
  linarith only [e,mul_nonneg ep.le (Nat.cast_nonneg k)]

theorem geometric_account (norm : normalized s c)
    (ha : 0 ≤ α) (hd : 0 ≤ δ) (ep : 0 < ε) (long : B ≤ n)
    (g : profileReady p s c α δ ε k B) (θ : K → Fin 3) :
    a.geometricBill r c (a.laws hp) θ k δ (a.joint hp) α
      (fun j => a.crossingRow s c (a.laws hp) j θ) ≤
      ((⌈r.hi⌉₊:ℝ)+1)*((N+m:ℝ)*(ε*k+inverseFee K ⌈r.hi⌉₊) +
        m*(B*((α+2*δ)*k))) := by
  let D := ⌈r.hi⌉₊
  have row (j : Fin m) :
      Ledger.total (a.joint hp) (r.horizon (a.len j))
        (a.rowGap s c (a.laws hp) θ k δ j (a.joint hp)
          (a.crossingRow s c (a.laws hp) j θ) α) ≤
        (D+1:ℕ)*((a.len j+1:ℕ)*(ε*k+inverseFee K D) + B*((α+2*δ)*k)) := by
    apply (a.crossing_account r c (a.laws hp) θ k δ j (a.joint hp) α norm _).trans
    rw [sum_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s := range (D+1))
      (fun d _ => a.deterministic_cost c hp j θ d D ha hd ep long g)
  refine (sum_le_sum (s := univ) (fun j _ => row j)).trans_eq ?_
  rw [←mul_sum,sum_add_distrib,←sum_mul,←Nat.cast_sum,sum_add_distrib,a.total,
    sum_const,card_univ,Fintype.card_fin,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,mul_one]
  push_cast
  rfl

end CutOverlaps.Dictionary.Layout
