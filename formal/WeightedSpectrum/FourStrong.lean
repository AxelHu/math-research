import WeightedSpectrum.FourPieces
import WeightedSpectrum.AffineMaximum

/-! Maximization at each original length. The simplex is indexed by
exact affine maps, allowing zero coordinates. Coordinates outside the
product alphabet do not enter any objective. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Finset
open scoped Classical
open Affine (shannon duration divergence score extend_score
  shannon_continuous duration_continuous divergence_continuous)

variable (S : System)

def simplex (n : ℕ) : Set (Label → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => 1) ∩ {u | ∑ g ∈ S.products n, u g = 1}

def values (p : Law) (n : ℕ) : Set ℝ :=
  (fun u => score (S.products n) u (S.reference p n)) '' S.simplex n

def strong (p : Law) (n : ℕ) : ℝ := sSup (S.values p n)

theorem to_values (p : Law) {n : ℕ} {q : Label → ℝ}
    (h0 : ∀ x, 0 ≤ q x) (ht : ∑ x ∈ S.products n, q x = 1) :
    score (S.products n) q (S.reference p n) ∈ S.values p n := by
  let u : Label → ℝ := fun x => if x ∈ S.products n then q x else 0
  have he : ∀ x ∈ S.products n, q x = u x := fun _ hx => (if_pos hx).symm
  refine ⟨u, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x
    by_cases h : x ∈ S.products n
    · exact (h0 x).trans_eq (he x h)
    · exact le_of_eq (if_neg h).symm
  · intro x
    by_cases h : x ∈ S.products n
    · exact (he x h).ge.trans ((single_le_sum (f:=q) (fun y _ => h0 y) h).trans_eq ht)
    · exact (show u x = 0 from if_neg h).le.trans zero_le_one
  · exact (sum_congr rfl he).symm.trans ht
  · exact (extend_score (Subset.refl _) he (fun _ hx hn => False.elim (hn hx)) _).symm

theorem simplex_compact (n : ℕ) : IsCompact (S.simplex n) := by
  refine isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)
  exact continuous_finset_sum _ fun g _ => continuous_apply g

theorem simplex_duration {n : ℕ} (hn : 0 < n) {u : Label → ℝ} (hu : u ∈ S.simplex n) :
    0 < duration (S.products n) u := by
  have h0 : ∀ g, 0 ≤ u g := hu.1.1
  have ht : ∑ g ∈ S.products n, u g = 1 := hu.2
  have hex : ∃ g ∈ S.products n, 0 < u g := by
    by_contra! h
    have hh : ∑ g ∈ S.products n, u g ≤ 0 := sum_nonpos h
    linarith
  obtain ⟨g,hg,hp⟩ := hex
  have hlog : ∀ x ∈ S.products n, 0 < -Real.log x.1 := by
    intro x hx
    obtain ⟨hl,hr⟩ := S.product_contraction hn hx
    exact neg_pos.mpr (Real.log_neg hl hr)
  exact sum_pos' (fun x hx => mul_nonneg (h0 x) (hlog x hx).le)
    ⟨g, hg, mul_pos hp (hlog g hg)⟩

theorem score_continuous (p : Label → ℝ) {n : ℕ} (hn : 0 < n) :
    ContinuousOn (fun u => score (S.products n) u p) (S.simplex n) := by
  have ht := (duration_continuous (S.products n)).continuousOn (s := S.simplex n)
  have hp : ∀ u ∈ S.simplex n, duration (S.products n) u ≠ 0 :=
    fun _ hu => (S.simplex_duration hn hu).ne'
  have hh := (shannon_continuous (S.products n)).continuousOn.div ht hp
  have hk := ((continuous_const (y := (1/16 : ℝ))).mul
    (divergence_continuous (S.products n) p)).continuousOn.div ht hp
  exact (continuousOn_const.inf hh).sub hk

theorem strong_maximum (p : Law) {n : ℕ} (hn : 0 < n) :
    IsGreatest (S.values p n) (S.strong p n) := by
  obtain ⟨u,hu,_⟩ := S.to_values p (S.reference_nonneg p n) (S.reference_total p n)
  obtain ⟨v,hv,hm⟩ := (S.simplex_compact n).exists_isMaxOn ⟨u,hu⟩
    (S.score_continuous (S.reference p n) hn)
  have hg : IsGreatest (S.values p n) (score (S.products n) v (S.reference p n)) := by
    refine ⟨⟨v,hv,rfl⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hm hz
  rw [strong, hg.csSup_eq]
  exact hg

end WeightedSpectrum.Four.System
