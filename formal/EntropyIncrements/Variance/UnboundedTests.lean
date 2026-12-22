import EntropyIncrements.Variance.Factor

/-!
# Clipping an unbounded test of one law

A test may be unbounded if its square has a logarithmic envelope in
every representation. For the common score the same parameter works
in every representation. The tests used to invoke the variance
hypothesis are always bounded.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

universe u v
variable {G : Type v}

def clip (f : G → ℝ) (n : ℕ) (x : G) := if |f x| ≤ n then f x else 0

theorem clip_bounded (f : G → ℝ) (n : ℕ) : Bounded (clip f n) := by
  refine ⟨n,fun x => ?_⟩
  unfold clip
  split
  · assumption
  · simp

theorem clip_sq (f : G → ℝ) (n : ℕ) (x : G) : clip f n x ^ 2 ≤ f x ^ 2 := by
  unfold clip
  split
  · exact le_rfl
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (f x)

theorem clip_limit (f : G → ℝ) (x : G) :
    Tendsto (fun n => clip f n x) atTop (𝓝 (f x)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge |f x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (if_pos (hN.trans (Nat.cast_le.mpr hn))).symm

namespace Factor

variable [AddCommGroup G] (P : Factor.{u} G) {b : ℝ} {f : G → ℝ}
  (hf : ∀ a, f (P.Y a) ^ 2 ≤ P.law.cap b a)
include hf

theorem clip_mean :
    Tendsto (fun n => P.law.mean (clip f n ∘ P.Y)) atTop (𝓝 (P.law.mean (f ∘ P.Y))) :=
  P.law.mean_limit (fun a => clip_limit f (P.Y a))
    (fun n => P.law.abs_le_cap (f := clip f n ∘ P.Y)
      (fun a => (clip_sq f n _).trans (hf a)))

theorem clip_second :
    Tendsto (fun n => P.law.second (clip f n ∘ P.Y)) atTop (𝓝 (P.law.second (f ∘ P.Y))) :=
  P.law.second_limit (fun a => clip_limit f (P.Y a))
    (fun n a => (clip_sq f n _).trans (hf a))

theorem clip_gain :
    Tendsto (fun n => P.gain (clip f n)) atTop (𝓝 (P.gain f)) :=
  P.law.projected_limit P.swap (fun a => clip_limit f (P.Y a))
    P.admissible (fun n a => (clip_sq f n _).trans (hf a))

theorem clip_spread :
    Tendsto (fun n => P.spread (clip f n)) atTop (𝓝 (P.spread f)) :=
  (P.clip_second hf).sub ((P.clip_mean hf).pow 2)

end Factor

namespace Criterion

variable [AddCommGroup G] {J : Type*} [Fintype J] {F : J → Factor.{u} G} {j₀ : J} {w : J → ℝ}
    (h : Criterion F j₀ w) {f : G → ℝ} {b : ℝ}
    (hf : ∀ j a, f ((F j).Y a)^2 ≤ (F j).law.cap b a)
include h hf

theorem same_mean (j : J) :
    (F j).law.mean (f ∘ (F j).Y) = (F j₀).law.mean (f ∘ (F j₀).Y) := by
  apply tendsto_nhds_unique ((F j).clip_mean (hf j))
  exact ((F j₀).clip_mean (hf j₀)).congr'
    (Eventually.of_forall fun n => (h.common j _ (clip_bounded f n)).symm)

theorem same_second (j : J) :
    (F j).law.second (f ∘ (F j).Y) = (F j₀).law.second (f ∘ (F j₀).Y) := by
  apply tendsto_nhds_unique ((F j).clip_second (hf j))
  refine ((F j₀).clip_second (hf j₀)).congr' (Eventually.of_forall fun n => ?_)
  refine (h.common j (fun x => clip f n x ^ 2) ?_).symm
  obtain ⟨r,hr⟩ := clip_bounded f n
  refine ⟨r^2,fun x => ?_⟩
  rw [abs_of_nonneg (sq_nonneg (clip f n x))]
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hr x) 2

theorem cap_bound : (∑ j, w j * (F j).gain f) ≤ (F j₀).spread f := by
  exact le_of_tendsto_of_tendsto'
    (tendsto_finset_sum univ (fun j _ => ((F j).clip_gain (hf j)).const_mul (w j)))
    ((F j₀).clip_spread (hf j₀)) (fun n => h.bound _ (clip_bounded f n))

end Criterion

end EntropyIncrements.Gauss.Factors
