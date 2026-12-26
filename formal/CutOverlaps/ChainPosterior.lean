import CutOverlaps.HistoryPosteriorAverage
import CutOverlaps.HistoryPosteriorTemplate

/-! Coordinates may have different ranges, even between templates. Encoding only the attained values preserves both conditional entropy and Hamming distance. -/

noncomputable section
open Finset DistinctPressure.CollisionSum CutOverlaps.Components
open scoped Classical ENNReal
namespace CutOverlaps.History.Posterior.Range

variable {X A C V I : Type*} [Fintype X] {M : ℝ} {n : ℕ}

def Width (v : X → A) (M : ℝ) (n : ℕ) :=
  (Fintype.card (Set.range v) : ℝ) ≤ M^n

theorem encode (v : X → A) (card : Width v M n) :
    ∃ e : X → Fin ⌊M^n⌋₊, ∀ x y, e x = e y ↔ v x = v y := by
  have bound : Fintype.card (Set.range v) ≤ Fintype.card (Fin ⌊M^n⌋₊) := by
    rw [Fintype.card_fin]
    exact Nat.le_floor card
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
  refine ⟨fun x => f (Set.rangeFactorization v x),fun x y => ?_⟩
  rw [f.injective.eq_iff,Subtype.ext_iff]
  rfl

theorem alphabet (wide : 1 ≤ M) (n : ℕ) :
    Nonempty (Fin ⌊M^n⌋₊) ∧ (Fintype.card (Fin ⌊M^n⌋₊) : ℝ) ≤ M^n := by
  have pos : 1 ≤ M^n := one_le_pow₀ wide
  have low : 1 ≤ ⌊M^n⌋₊ := Nat.le_floor (by simpa using pos)
  exact ⟨⟨⟨0,low⟩⟩,by rw [Fintype.card_fin]; exact Nat.floor_le (zero_le_one.trans pos)⟩

theorem price (p : X → ℝ) (c : X → C) {e : X → V} {v : X → A}
    (eq : ∀ x y, e x = e y ↔ v x = v y) :
    conditional p c e = conditional p c v := by
  unfold conditional
  exact congrArg (· - entropy p c) (entropy_same p (fun _ _ => by simp only [Prod.mk.injEq,eq]))

theorem distance [Fintype I] {e f : I → V} {v w : I → A}
    (eq : ∀ i, e i = f i ↔ v i = w i) : hamming e f = hamming v w := by
  simp only [hamming,ne_eq,eq]

end CutOverlaps.History.Posterior.Range
end

/-! The conditional entropy estimate on the original label values. Templates and target vectors enumerate their positive supports. Only the coordinates which split over their own coarse labels are charged. -/

noncomputable section
open Finset DistinctPressure.CollisionSum CutOverlaps.Components
open scoped Classical ENNReal
namespace CutOverlaps.History.Posterior.Range

variable {I B A C Z : Type*} [Fintype I] [Fintype B]
    {Y U : B → Type*} [∀ b, Fintype (Y b)] [∀ b, Fintype (U b)]
    {w : B → ℝ} {P : ∀ b, Y b → ℝ} {Q : ∀ b, U b → ℝ}
    {coarse : ∀ b, Y b → I → C} {fine : ∀ b, Y b → I → A}
    {report : ∀ b, U b → Y b → Z} {γ L M a : ℝ} {n : ℕ}

def splits (coarse : ∀ b, Y b → I → C) (fine : ∀ b, Y b → I → A) : Finset I :=
  univ.filter fun i => ∃ b, ∃ x y : Y b, coarse b x i = coarse b y i ∧ fine b x i ≠ fine b y i

theorem labels [Fintype C] (hw : ∀ b, 0 < w b) (norm : ∑ b, w b = 1)
    (hp : ∀ b x, 0 < P b x) (hq : ∀ b g, 0 ≤ Q b g)
    (one : ∀ b, ∑ x, P b x = 1) (unit : ∀ b, ∑ g, Q b g = 1)
    (bound : ∀ b x y, coarse b y = coarse b x →
      collision (Q b) (report b) x y ≤ tolerance (γ*L*hamming (fine b x) (fine b y)))
    (pg : 0 < γ) (pl : 0 < L) (wide : 2 ≤ M)
    (card : ∀ b i, Width (fun x => fine b x i) M n) (pa : 0 < a) :
    ∑ b, w b * conditional (P b) (coarse b) (fine b) ≤
      factor M n a (γ*L) * (∑ b, w b * reported (P b) (Q b) (coarse b) (report b)) +
      (splits coarse fine).card * slack a n := by
  have enough : 1 ≤ M := by linarith only [wide]
  obtain ⟨live,sz⟩ := alphabet enough n
  choose code eq using fun b i => encode (fun x => fine b x i) (card b i)
  let v (b : B) (x : Y b) (i : I) := code b i x
  have same (b : B) (x y : Y b) : v b x = v b y ↔ fine b x = fine b y :=
    funext_iff.trans ((forall_congr' fun i => eq b i x y).trans funext_iff.symm)
  have charge (b : B) := price (P b) (coarse b) (same b)
  simp_rw [←charge]
  refine Template.labels (fun b => (hw b).le) hp hq one unit ?_ norm
    (splits coarse fine) ?_ (mul_pos pg pl) enough sz pa.le
  · intro b x y coarse_eq
    rw [distance (e := v b x) (f := v b y) (v := fine b x) (w := fine b y)
      (fun i => eq b i x y)]
    exact bound b x y coarse_eq
  intro b x y coarse_eq i hi
  apply (eq b i x y).mpr
  by_contra ne
  exact hi (mem_filter.mpr ⟨mem_univ _,b,x,y,congrFun coarse_eq.symm i,ne⟩)

end CutOverlaps.History.Posterior.Range
end

/-! Independent, non-identically distributed targets. The source atom bound already forces a nonnegative exponent when there is a coordinate. -/

noncomputable section
open Finset DistinctPressure.CollisionSum CutOverlaps.Components
open scoped Classical ENNReal
namespace CutOverlaps.History.Posterior.Range

variable {I B A C Z : Type*} [Fintype I] [Fintype B]
    {Y : I → Type*} {U : B → Type*} [∀ i, Fintype (Y i)] [∀ b, Fintype (U b)]
    {w : B → ℝ} {P : ∀ i, Y i → ℝ} {Q : ∀ b, U b → ℝ}
    {coarse : ∀ i, Y i → C} {fine : ∀ i, Y i → A}
    {report : ∀ b, U b → (∀ i, Y i) → Z} {γ L M b₀ : ℝ} {n : ℕ}

omit [Fintype I] in
private theorem rate (i : I) (hp : ∀ i x, 0 < P i x)
    (one : ∀ i, ∑ x, P i x = 1)
    (hn : 1 ≤ n) (atom : ∀ i x, tolerance (b₀*n) ≤ P i x) : 0 ≤ b₀ := by
  obtain ⟨x,_⟩ := (Finset.univ : Finset (Y i)).eq_empty_or_nonempty.resolve_left (by
    intro empty
    have e := one i
    rw [empty,sum_empty] at e
    exact zero_ne_one e)
  have le : tolerance (b₀*n) ≤ 1 := by
    refine le_trans (atom i x) ?_
    rw [←one i]
    exact single_le_sum (fun y _ => (hp i y).le) (mem_univ x)
  by_contra! neg
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have hi : 1 < tolerance (b₀*n) := Real.one_lt_rpow (by norm_num)
    (neg_pos.mpr (mul_neg_of_neg_of_pos neg pos))
  exact hi.not_ge le

theorem pure [Fintype C] (hw : ∀ b, 0 < w b) (norm : ∑ b, w b = 1)
    (hp : ∀ i x, 0 < P i x) (hq : ∀ b g, 0 ≤ Q b g)
    (one : ∀ i, ∑ x, P i x = 1) (unit : ∀ b, ∑ g, Q b g = 1)
    (bound : ∀ b x y, Product.labels coarse y = Product.labels coarse x →
      collision (Q b) (report b) x y ≤ tolerance
        (γ*L*hamming (Product.labels fine x) (Product.labels fine y)))
    (pg : 0 < γ) (pl : 0 < L) (wide : 2 ≤ M)
    (card : ∀ i, Width (fine i) M n)
    (hn : 1 ≤ n) (atom : ∀ i x, tolerance (b₀*n) ≤ P i x) :
    (1-tolerance n)/factor M n (b₀+2) (γ*L) *
        (∑ i, conditional (P i) (coarse i) (fine i)) ≤
      Template.average w (Product.law P) Q (Product.labels coarse) report := by
  have enough : 1 ≤ M := by linarith only [wide]
  obtain ⟨live,sz⟩ := alphabet enough n
  cases isEmpty_or_nonempty I with
  | inl empty =>
    rw [sum_of_isEmpty,mul_zero]
    exact Template.average_nonneg (fun b => (hw b).le) hq
      (Product.positive hp) (Product.labels coarse) report
  | inr nonempty =>
    choose v eq using fun i => encode (fine i) (card i)
    have charge (i : I) := price (P i) (coarse i) (eq i)
    simp_rw [←charge]
    refine Template.pure_average (fun b => (hw b).le) norm hq unit hp one coarse v report ?_
      (mul_pos pg pl) enough sz (rate nonempty.some hp one hn atom) hn atom
    intro b x y coarse_eq
    have same : hamming (Product.labels v x) (Product.labels v y) =
        hamming (Product.labels fine x) (Product.labels fine y) :=
      distance (fun i => eq i (x i) (y i))
    rw [same]
    exact bound b x y coarse_eq

end CutOverlaps.History.Posterior.Range
end
