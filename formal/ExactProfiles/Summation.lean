import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Weight sums for all ordered finite segment lists. No probability measure is used. -/

namespace ExactProfiles.Summation

variable {E : Type*} {w : E → ℝ} {s : ℝ}

/-- A fixed length contributes a power of the one-label mass; at zero the only tuple is empty. -/
theorem hasSum_tuple_weight (hw : ∀ e, 0 ≤ w e) (hs : HasSum w s) (n : ℕ) :
    HasSum (fun t : Fin n → E => ∏ i, w (t i)) (s ^ n) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let v : (Fin n → E) → ℝ := fun t => ∏ i, w (t i)
    have hv : HasSum v (s ^ n) := ih
    have hv0 : 0 ≤ v := fun t => Finset.prod_nonneg (fun i _ => hw (t i))
    have hpair : Summable (fun t : E × (Fin n → E) => w t.1 * v t.2) :=
      Summable.mul_of_nonneg (f := w) (g := v) hs.summable hv.summable hw hv0
    have hprod : HasSum (fun t : E × (Fin n → E) => w t.1 * v t.2) (s * s ^ n) :=
      HasSum.mul (f := w) (g := v) hs hv hpair
    let e := Fin.consEquiv (fun _ : Fin (n+1) => E)
    have hpull := (e.symm.hasSum_iff (f := fun t : E × (Fin n → E) => w t.1 * v t.2)).mpr hprod
    change HasSum (fun t : Fin (n+1) → E => w (t 0) * ∏ i : Fin n, w (t i.succ))
      (s * s ^ n) at hpull
    simpa only [Fin.prod_univ_succ, pow_succ'] using hpull

/-- The sigma index counts different orders separately and includes the length-zero fiber. -/
theorem hasSum_sigma_weight (hw : ∀ e, 0 ≤ w e) (hs : HasSum w s) (hlt : s < 1) :
    HasSum (fun t : Σ n, Fin n → E => ∏ i, w (t.2 i)) (1 / (1 - s)) := by
  have hpos : 0 ≤ s := hs.tsum_eq ▸ tsum_nonneg hw
  have hgeo : HasSum (fun n : ℕ => s ^ n) (1 / (1 - s)) := by
    simpa only [one_div] using hasSum_geometric_of_lt_one hpos hlt
  let F : (Σ n : ℕ, Fin n → E) → ℝ := fun t => ∏ i, w (t.2 i)
  have hrow (n : ℕ) : HasSum (fun t : Fin n → E => F ⟨n,t⟩) (s ^ n) :=
    hasSum_tuple_weight hw hs n
  have hnonneg (t) : 0 ≤ F t := Finset.prod_nonneg (fun i _ => hw (t.2 i))
  have htot : Summable F := (summable_sigma_of_nonneg hnonneg).2
    ⟨fun n => (hrow n).summable, hgeo.summable.congr (fun n => (hrow n).tsum_eq.symm)⟩
  exact HasSum.sigma_of_hasSum (f := F) hgeo hrow htot

/-- The total includes the weight one of the empty list, even if there are no labels. -/
theorem hasSum_list_weight (hw : ∀ e, 0 ≤ w e) (hs : HasSum w s) (hlt : s < 1) :
    HasSum (fun l : List E => (l.map w).prod) (1 / (1 - s)) := by
  apply List.equivSigmaTuple.symm.hasSum_iff.mp
  simpa [Function.comp_def, List.map_ofFn, List.prod_ofFn] using hasSum_sigma_weight hw hs hlt

/-- Version with summability and total mass as separate assumptions and conclusions. -/
theorem list_weight_total (hw : ∀ e, 0 ≤ w e) (hsum : Summable w)
    (ht : ∑' e, w e = s) (hlt : s < 1) :
    Summable (fun l : List E => (l.map w).prod) ∧
      (∑' l : List E, (l.map w).prod) = 1 / (1 - s) := by
  have h := hasSum_list_weight hw (ht ▸ hsum.hasSum) hlt
  exact ⟨h.summable, h.tsum_eq⟩

/-- Every finite family of different ordered lists obeys the same bound. -/
theorem sum_list_weight_le (hw : ∀ e, 0 ≤ w e) (hs : HasSum w s) (hlt : s < 1)
    (F : Finset (List E)) : (∑ l ∈ F, (l.map w).prod) ≤ 1 / (1 - s) := by
  apply sum_le_hasSum F _ (hasSum_list_weight hw hs hlt)
  intro l hnot
  clear hnot
  induction l with
  | nil => simp
  | cons e l ih => simpa only [List.map_cons, List.prod_cons] using mul_nonneg (hw e) ih

/-- Unshifted indexing: the term at n is (n+2)(n+1)^(-a). -/
noncomputable def segmentTerm (a : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 2) * ((n : ℝ) + 1) ^ (-a)

/-- The stronger sum starting at n=0 also converges. -/
theorem summable_segmentTerm {a : ℝ} (ha : 2 < a) : Summable (segmentTerm a) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-a + 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hq : Summable (fun n : ℕ => (n : ℝ) ^ (-a)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h := (summable_nat_add_iff 1).mpr (hp.add hq)
  refine h.congr (fun n => ?_)
  simp only [Nat.cast_add, Nat.cast_one, segmentTerm]
  rw [Real.rpow_add_one (by positivity : (n : ℝ) + 1 ≠ 0)]
  ring

/-- The desired sum over positive lengths, written as n=k+1, k≥0. -/
theorem summable_positive_segmentTerm {a : ℝ} (ha : 2 < a) :
    Summable (fun k : ℕ => segmentTerm a (k + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_segmentTerm ha)

/-- A positive scale works for the genuine finite sum of the positive-length series. -/
theorem exists_scale {a C q : ℝ} (ha : 2 < a) (hC : 0 < C) (hq : 0 < q) :
    ∃ δ : ℝ, 0 < δ ∧ C * δ ^ q * (∑' k : ℕ, segmentTerm a (k + 1)) < 1 := by
  let S := ∑' k : ℕ, segmentTerm a (k + 1)
  have hterm (k : ℕ) : 0 ≤ segmentTerm a (k+1) := by unfold segmentTerm; positivity
  have hS : 0 ≤ S := (hterm 0).trans ((summable_positive_segmentTerm ha).le_tsum 0
    (fun k _ => hterm k))
  have hd : 0 < 1 + C * S := by positivity
  refine ⟨((1 + C*S)⁻¹) ^ q⁻¹, Real.rpow_pos_of_pos (inv_pos.mpr hd) _, ?_⟩
  change C * (((1 + C*S)⁻¹) ^ q⁻¹) ^ q * S < 1
  rw [Real.rpow_inv_rpow (inv_nonneg.mpr hd.le) hq.ne']
  calc C * (1 + C*S)⁻¹ * S = C*S / (1+C*S) := by rw [div_eq_mul_inv]; ring
       _ < 1 := (div_lt_one hd).mpr (by linarith)

end ExactProfiles.Summation
