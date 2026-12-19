import MultiplicativeConvolutions.FiniteGridObservationEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! A finite distribution puts substantial mass on at most exp(a) popular cells when its Shannon entropy is below a. This bound does not assume that entropy alone produces a full-measure low-dimensional set. -/
noncomputable section
namespace MultiplicativeConvolutions.PopularEntropyCells
open Finset
open MultiplicativeConvolutions.FiniteEntropyChain
open scoped Classical
variable {A : Type*} [Fintype A]
def popular (p : A→ℝ) (a : ℝ):=Finset.univ.filter (fun i=>Real.exp (-a)≤p i)
theorem popular_bounds (p : A→ℝ) (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1) {a : ℝ} (ha : 0<a) :
    ((popular p a).card:ℝ)≤Real.exp a ∧ 1-entropy p/a≤∑ i∈popular p a,p i:=by
  let T:=popular p a
  have hmem (i : A) : i∈T ↔ Real.exp (-a)≤p i:=by simp [T,popular]
  have hmass := Finset.sum_add_sum_compl T p
  rw [hm] at hmass
  have hpos : 0≤∑ i∈Tᶜ,p i:=Finset.sum_nonneg (fun i _=>hp i)
  have hcard : (T.card:ℝ)*Real.exp (-a)≤∑ i∈T,p i:=by
    simpa using (Finset.sum_le_sum (s:=T) (f:=fun _=>Real.exp (-a)) (g:=p) (fun i hi=>(hmem i).mp hi))
  have hone (i) : p i≤1:=by rw [←hm];exact Finset.single_le_sum (fun j _=>hp j) (Finset.mem_univ i)
  have hent (i) : 0≤entropyTerm (p i):=by
    unfold entropyTerm
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp i)) (Real.log_nonpos (hp i) (hone i))
  have htail (i) (hi : i∈Tᶜ) : a*p i≤entropyTerm (p i):=by
    rcases (hp i).eq_or_lt with h|h
    · simp [←h,entropyTerm]
    have hlt : p i<Real.exp (-a):=lt_of_not_ge (fun hn=>(Finset.mem_compl.mp hi) ((hmem i).mpr hn))
    have hlog:= (Real.log_lt_iff_lt_exp h).mpr hlt
    unfold entropyTerm
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog.le) h.le]
  have hcost : a*(∑ i∈Tᶜ,p i)≤entropy p:=by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum htail).trans (Finset.sum_le_univ_sum_of_nonneg hent)
  refine ⟨?_,?_⟩
  · change (T.card:ℝ)≤Real.exp a
    rw [Real.exp_neg] at hcard
    have hx : (T.card:ℝ)/Real.exp a≤1:=by rw [div_eq_mul_inv];linarith only [hcard,hmass,hpos]
    simpa using (div_le_iff₀ (Real.exp_pos a)).mp hx
  · change 1-entropy p/a≤∑ i∈T,p i
    have hr : (∑ i∈Tᶜ,p i)≤entropy p/a:=(le_div_iff₀ ha).mpr (by linarith only [mul_comm a (∑ i∈Tᶜ,p i),hcost])
    linarith only [hmass,hr]
end MultiplicativeConvolutions.PopularEntropyCells
