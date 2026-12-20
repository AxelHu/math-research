import DiagonalDimension.EntropyJoin
import DiagonalDimension.Mixture

/-! Resampling a finite law on a level set of a specified observation. -/
noncomputable section
namespace DelayedFibres

open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω)
variable (k : Ω → K)

/-- First draw a point, then draw again from its conditional law given the key. -/
def resample : Law (Ω × Ω) where
  p t := μ.p t.1 * (post μ k t.1).p t.2
  nn t := mul_nonneg (μ.nn _) ((post μ k _).nn _)
  total := by
    simp [Fintype.sum_prod_type, ← mul_sum, Law.total]

theorem maps_first : maps (resample μ k) μ Prod.fst := by
  intro f
  simp only [mean, resample, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by
    rw [← sum_mul, ← mul_sum, Law.total, mul_one]

theorem maps_second : maps (resample μ k) μ Prod.snd := by
  intro f
  rw [← disintegrate μ k f]
  simp [mean, resample, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem same_key {t : Ω × Ω} (ht : 0 < (resample μ k).p t) :
    k t.1 = k t.2 := by
  have hx := (maps_first μ k).positive ht
  have hy : 0 < (post μ k t.1).p t.2 := pos_of_mul_pos_right ht (μ.nn _)
  exact ((post_pos μ k hx).mp hy).2.symm

lemma post_first {t : Ω × Ω} (ht : 0 < (resample μ k).p t) :
    maps (post μ k t.1) (post (resample μ k) Prod.fst t) (fun y => (t.1, y)) := by
  intro f
  have hx := (maps_first μ k).positive ht
  have hm : (resample μ k).mass (cell Prod.fst t) = μ.p t.1 := by
    have he := (maps_first μ k).prob_map id t.1
    have hs : cell id t.1 = {t.1} := by ext; simp
    change _ = μ.mass (cell id t.1) at he
    rw [hs, mass, sum_singleton] at he
    exact he
  rw [mean, mean, Fintype.sum_prod_type]
  simp_rw [post_p _ Prod.fst ht, hm]
  symm
  rw [sum_eq_single t.1]
  · exact sum_congr rfl fun y _ => by
      simp only [ite_true, resample, mul_div_cancel_left₀ _ hx.ne']
  · intro x _ he
    simp [he]
  · simp

theorem entropy_given_first (f : Ω → X) :
    CE (resample μ k) Prod.fst (fun t => f t.2) = CE μ k f := by
  rw [CE_eq, CE_eq]
  refine (mean_eq _ ?_).trans
    (maps_first μ k (fun x => (post μ k x).H f))
  intro t ht
  exact ((post_first μ k ht).entropy (fun p => f p.2)).symm

def twice (f : Ω → X) (t : Ω × Ω) : X × X := (f t.1, f t.2)

theorem twice_upper (f : Ω → X) :
    (resample μ k).H (twice f) ≤ 2 * μ.H f := by
  have hp := H_pair_le (resample μ k) (fun t => f t.1) (fun t => f t.2)
  rw [(maps_first μ k).entropy f, (maps_second μ k).entropy f] at hp
  exact hp.trans_eq (two_mul _).symm

theorem twice_lower (f : Ω → X) :
    μ.H f + CE μ k f ≤ (resample μ k).H (twice f) := by
  have hp := CE_coarse (resample μ k) Prod.fst (fun t => f t.1) (fun t => f t.2)
    (fun _ _ h => congrArg f h)
  rw [entropy_given_first] at hp
  change _ ≤ (resample μ k).H (finer (fun t => f t.1) (fun t => f t.2))
  rw [H_couple, (maps_first μ k).entropy f]
  exact add_le_add le_rfl hp

end DelayedFibres
