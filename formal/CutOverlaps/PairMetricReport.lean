import CutOverlaps.PairMetricOriginal

/-! A common output for all contracting similarities, with no
hypothesis on the orthogonal products. Both the ambient and the
projected dimensions refer to the specified probability law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {b : A → Space K}

theorem bottom_rate (s : A → RatioMark K) (b : A → Space K) :
    rateOf (induced s b ⊥) p = actualRate p s b := by
  have labels : productLabel (induced s b ⊥) =
      productLabel (Affine.letter (RatioMark.linear s) b) := by
    funext n
    apply Cells.ext
    intro x
    ext y
    rw [product_eq,product_eq,quotient_eq inv_bot]
    have e : ⇑(perpendicular (⊥ : Plane K)) = id :=
      funext fun _ => Submodule.starProjection_eq_self_iff.mpr (by simp)
    rw [e]
    exact ⟨fun h => funext h,fun h _ => congrFun h _⟩
  have lim := rate_limit (induced s b ⊥) p
  rw [labels] at lim
  exact tendsto_nhds_unique lim (rate_limit _ p)

structure Report (s : A → RatioMark K) (b : A → Space K) (p : Process A) : Prop where
  tends : ∀ w x, Tendsto (fun n => multiply (Affine.letter (RatioMark.linear s) b) n w x)
    atTop (𝓝 (coding s b w))
  measurable : Measurable (coding s b)
  positive : 0 < Natural.chi p s
  whole : Ball.Hausdorff (law s b p) (projected s b p ⊥)
  quotient : ∀ T, invariant s T →
    Ball.Hausdorff ((law s b p).map (perpendicular T)) (projected s b p T)
  rates : ∀ T, invariant s T →
    Tendsto (fun n : ℕ => entropyOf p (productLabel (induced s b T) n) / n)
      atTop (𝓝 (rateOf (induced s b T) p))
  bottom : rateOf (induced s b ⊥) p = actualRate p s b
  top : rateOf (induced s b ⊤) p = 0
  bounds : ∀ T, invariant s T → projected s b p T ∈ lowerBounds (scores s b p T)

theorem report (hp : p.Positive) (contract : ∀ i, (s i).ratio < 1) :
    Report s b p := by
  obtain ⟨B,c,pos,norm,eq⟩ := rescale b contract
  let r := ClockRange.make s contract
  refine ⟨independent r norm eq,measurable_coding_aux r norm eq,positive_clock p r,
    ?_,?_,fun T _ => rate_limit (induced s b T) p,bottom_rate p s b,top_rate p s b,?_⟩
  · rw [projected_eq r norm pos eq p inv_bot,dim_bot r norm p]
    exact dimension_scale r norm pos eq p
  · intro T t
    rw [projected_eq r norm pos eq p t]
    exact projected_scale r norm pos eq p t
  intro T t
  rw [projected_eq r norm pos eq p t,scores_eq p pos eq]
  exact score_bound r norm p hp t

theorem ordinary.ambient (h : ordinary s b p) :
    IsLeast {y | ∃ W, invariant s W ∧
      (finrank ℝ W : ℝ) + rateOf (induced s b W) p / Natural.chi p s = y}
      (projected s b p ⊥) := by
  simpa only [scores,bot_le,true_and,finrank_bot,Nat.cast_zero,sub_zero] using h ⊥ inv_bot


end CutOverlaps.Dictionary.MetricCode
