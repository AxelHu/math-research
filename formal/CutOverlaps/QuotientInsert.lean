import CutOverlaps.QuotientErase

/-! Prefix insertion on the actual two-sided process. A prefix
is represented by its length and a path. No choice of the
unused coordinates affects the coded point. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
    {Q B : Endo K}

def insertWord (f : Prefix A) (x : Path A) := splice f.1 (f.2,shift (-(f.1:ℤ)) x)

theorem insert_meas [MeasurableSpace A] (f : Prefix A) :
    Measurable (insertWord f) :=
  (measurable_splice _).comp (measurable_const.prodMk (measurable_shift _))

theorem future_equal {x y : Path A} (h : ∀ i : ℤ, 0 ≤ i → x i = y i) :
    Natural.code r norm x = Natural.code r norm y := by
  refine tendsto_nhds_unique (Natural.tends r norm x) ((Natural.tends r norm y).congr ?_)
  intro n
  apply Natural.same_translation
  funext i
  exact (h _ (by omega)).symm

theorem inserted_code (f : Prefix A) (x : Path A) :
    Natural.code r norm (insertWord f x) = Natural.B s c f.1 f.2 +
      (multiply s f.1 f.2).act (Natural.code r norm x) := by
  have e : block 0 f.1 (insertWord f x) = block 0 f.1 f.2 := before_splice _ _ _
  have rest : Natural.code r norm (shift f.1 (insertWord f x)) = Natural.code r norm x := by
    apply future_equal
    intro i hi
    simp [insertWord,MobiusOverlaps.Cuts.shift,splice,show ¬ i+(f.1:ℤ) < f.1 by omega]
  rw [split_code r norm f.1,rest,Natural.same_translation e,multiply_depends s _ e]

theorem insert_distance (f : Prefix A) (u : Space K) (x y : Path A) :
    dist (sight r norm u (insertWord f y)) (sight r norm u (insertWord f x)) =
    (multiply s f.1 f.2).ratio *
      dist (sight r norm (turn s f u) y) (sight r norm (turn s f u) x) := by
  have diff : Natural.code r norm (insertWord f y) - Natural.code r norm (insertWord f x) =
      (2:ℝ)^0 • (multiply s f.1 f.2).act (Natural.code r norm y - Natural.code r norm x) := by
    rw [inserted_code,inserted_code,add_sub_add_left_eq_sub,pow_zero,one_smul,map_sub]
  unfold sight turn
  rw [project_distance _ _ _ _ _ u 0 diff,pow_zero,one_mul]

theorem cut_insertion (f : Prefix A) (x y : Path A) (same : block 0 f.1 x = block 0 f.1 f.2) :
    Natural.code r norm (splice f.1 (x,y)) =
      Natural.code r norm (insertWord f (shift f.1 y)) := by
  apply future_equal
  intro i hi
  by_cases h : i < f.1
  · have e := congrFun same ⟨i.toNat,by omega⟩
    simp only [MobiusOverlaps.Cuts.block,Nat.cast_zero,zero_add,Int.toNat_of_nonneg hi] at e
    simp only [splice,insertWord,h,if_true,e]
  simp [insertWord,MobiusOverlaps.Cuts.shift,splice,h]

end CutOverlaps.Dictionary.Past.Quotient
