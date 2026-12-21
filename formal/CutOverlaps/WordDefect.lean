import CutOverlaps.WordRecovery

/-! The deficit left over after observing a word in its own grid and
conditioning on the exact multiplier is almost subadditive. The second
decoding is allowed to use the first spelling, not vice versa. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped Classical
namespace CutOverlaps.Dictionary.Natural
open Transfer Cells

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem defect_formula {X U M : Cells Ω} (r : X.refines (U.pair M)) :
    entropy P Set.univ X (blank Ω) - entropy P Set.univ M U =
      entropy P Set.univ U (blank Ω) + entropy P Set.univ X (U.pair M) := by
  have e := Shared.chain P (U.pair M) X (blank Ω)
  rw [Cells.pair_comm _ X,absorbed r,pair_unit,Shared.chain,pair_unit] at e
  linarith only [e]

theorem debit_part {X U M Z : Cells Ω} (r : X.refines (U.pair M))
    (u : Z.refines U) :
    entropy P Set.univ U (blank Ω) + entropy P Set.univ X Z ≤
      entropy P Set.univ X (blank Ω) - entropy P Set.univ M U +
      entropy P Set.univ M Z := by
  have h := Shared.signal P X Z M
  have d := entropy_mono P MeasurableSet.univ X
    (show (Z.pair M).refines (U.pair M) from fun x y e => ⟨u x e.1,e.2⟩)
  linarith only [h,d,defect_formula P r]

theorem joint_defect {X Y W U V R M N O : Cells Ω} {C : ℝ}
    (rx : X.refines (U.pair M)) (ry : Y.refines (V.pair N))
    (r : (U.pair V).refines R) (w : (X.pair Y).refines W)
    (left : entropy P Set.univ M ((U.pair V).pair O) ≤ C)
    (right : entropy P Set.univ N (((U.pair V).pair O).pair X) ≤ C) :
    entropy P Set.univ W (blank Ω) - entropy P Set.univ O R ≤
      (entropy P Set.univ X (blank Ω) - entropy P Set.univ M U) +
      (entropy P Set.univ Y (blank Ω) - entropy P Set.univ N V) + 2*C := by
  let Z := (U.pair V).pair O
  have ux : Z.refines U := ((U.pair V).fst O).trans (U.fst V)
  have vy : (Z.pair X).refines V :=
    ((Z.fst X).trans ((U.pair V).fst O)).trans (U.snd V)
  have l := debit_part P rx ux
  have h := debit_part P ry vy
  have c := Shared.joint P W Z
  have k := Shared.monotone P w Z
  have b := Shared.pair P U V (blank Ω)
  have m := entropy_mono P MeasurableSet.univ O r
  have e := Shared.chain P (U.pair V) O (blank Ω)
  rw [pair_unit] at e
  rw [Shared.chain] at k
  unfold Z at *
  linarith only [l,h,c,k,b,m,e,left,right]

variable {A K : Type*} [Fintype K] (s : A → RatioMark K) (c : A → Space K)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def conditioned (n : ℕ) :=
  entropy p.law Set.univ (word s c n) (productLabel s n)

def defect (n : ℕ) := entropyOf p (words A n) - conditioned s c p n

def allowance (K : Type*) [Fintype K] := fee K (tolerance K)

theorem spelling (n : ℕ) : (words A n).refines ((productLabel s n).pair (word s c n)) := by
  intro x y e
  exact ⟨(product_eq s _ _ _).mpr (multiply_depends s _ e),
    (word_at s c _ _ _).mpr (depends s c _ e)⟩

theorem prefix_bill (norm : Layout.normalized s c) (a b : ℕ) :
    entropy p.law Set.univ (word s c a)
      (((productLabel s a).pair ((productLabel s b).pull (shift a) (measurable_shift _))).pair
        (word s c (a+b))) ≤ allowance K := by
  apply bounded_read p.law (fun x => depth (multiply s a x))
    (Affine.point (RatioMark.linear s) c a) (tolerance K) (word_at s c a)
  · exact fun x y e => congrArg depth ((product_eq s _ x y).mp e.1.1)
  intro x y h
  have m := (product_eq s _ x y).mp h.1.1
  have b' := (product_eq s b (shift a x) (shift a y)).mp h.1.2
  have u := (word_at s c _ x y).mp h.2
  unfold reading localCell at u
  rw [Affine.split,Affine.split,multiply_add s,multiply_add s,←RatioMark.act_word,
    ←RatioMark.act_word,m,b'] at u
  exact pre_close (multiply s a x) (multiply s a x * multiply s b (shift a x)) _ _ _ _
    (mul_le_of_le_one_right (multiply s a x).pos.le (multiply s b (shift a x)).small)
    (Layout.unit s c norm _ _) (Layout.unit s c norm _ _) (Prod.mk.inj u.symm).2

theorem suffix_bill (a b : ℕ) :
    entropy p.law Set.univ ((word s c b).pull (shift a) (measurable_shift _))
      ((((productLabel s a).pair ((productLabel s b).pull (shift a) (measurable_shift _))).pair
        (word s c (a+b))).pair (words A a)) ≤ allowance K := by
  apply bounded_read p.law (fun x => depth (multiply s b (shift a x)))
    (fun x => Affine.point (RatioMark.linear s) c b (shift a x)) (tolerance K)
    (fun x y => word_at s c b (shift a x) (shift a y))
  · exact fun x y e => congrArg depth ((product_eq s _ (shift a x) (shift a y)).mp e.1.1.2)
  intro x y h
  have m := (product_eq s _ x y).mp h.1.1.1
  have b' := (product_eq s b (shift a x) (shift a y)).mp h.1.1.2
  have u := (word_at s c _ x y).mp h.1.2
  have e : Affine.point (RatioMark.linear s) c a y = Affine.point (RatioMark.linear s) c a x :=
    congrFun (multiply_depends (Affine.letter (RatioMark.linear s) c) a h.2) 0
  unfold reading localCell at u
  rw [Affine.split,Affine.split,multiply_add s,multiply_add s,←RatioMark.act_word,
    ←RatioMark.act_word,m,b',e] at u
  exact post_close (multiply s a x) (multiply s b (shift a x)) _ _ _ (Prod.mk.inj u.symm).2

end CutOverlaps.Dictionary.Natural
