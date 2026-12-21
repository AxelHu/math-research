import CutOverlaps.PrefixView

noncomputable section

/-! The clock estimates hold for every tuple of
spellings, even those with zero joint probability.
This avoids making support assumptions on the joint law. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
namespace CutOverlaps.Dictionary.Layout
open Transfer Lags

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K)

def tags (v : Fin m → Path A) := fun j => a.mark s j (v j)

def elapsed (v : Fin m → Path A) (j : ℕ) := bits (before (a.tags s v) j).ratio

theorem bump (v : Fin m → Path A) (j : Fin m) :
    a.elapsed s v (j.val+1) =
      a.elapsed s v j.val + time (RatioMark.timeOf s) (v j) (a.len j) := by
  rw [elapsed,before_succ,←RatioMark.cost_word]
  let r := before (a.tags s v) j.val
  let t := multiply s (a.len j) (v j)
  change bits (r.ratio*t.ratio) = bits r.ratio + bits t.ratio
  unfold bits
  rw [Real.log_mul r.pos.ne' t.pos.ne']
  ring

theorem interval (v : Fin m → Path A) {j k : ℕ} (jk : j ≤ k) (endK : k ≤ m)
    {l u : ℝ} (lo : ∀ b, l ≤ RatioMark.timeOf s b)
    (hi : ∀ b, RatioMark.timeOf s b ≤ u) :
    a.elapsed s v j + l*((a.pos k:ℝ)-a.pos j) ≤ a.elapsed s v k ∧
      a.elapsed s v k ≤ a.elapsed s v j + u*((a.pos k:ℝ)-a.pos j) := by
  induction k, jk using Nat.le_induction with
  | base => simp
  | succ k jk ih =>
    let i : Fin m := ⟨k,endK⟩
    have e : a.elapsed s v (k+1) =
        a.elapsed s v k + time (RatioMark.timeOf s) (v i) (a.len i) := a.bump s v i
    have x : a.pos (k+1) = a.pos k + a.len i := a.next i
    have lsum : (a.len i:ℝ)*l ≤ time (RatioMark.timeOf s) (v i) (a.len i) := by
      simpa only [sum_const,card_range,nsmul_eq_mul,time] using
        sum_le_sum (s := range (a.len i)) (fun t _ => lo (v i t))
    have usum : time (RatioMark.timeOf s) (v i) (a.len i) ≤ (a.len i:ℝ)*u := by
      simpa only [sum_const,card_range,nsmul_eq_mul,time] using
        sum_le_sum (s := range (a.len i)) (fun t _ => hi (v i t))
    rw [e,x,Nat.cast_add]
    specialize ih (by omega)
    constructor <;> linarith only [ih.1,ih.2,lsum,usum]

end CutOverlaps.Dictionary.Layout

/-! For a fixed test length choose a dyadic mesh
resolving every distinct relative translation. There
is no linear or exponential separation assumption. -/

open Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] (s : A → RatioMark K) (c : A → Space K)

def gap (n d : ℕ) :=
  ∀ x y : Path A, Affine.point (RatioMark.linear s) c n x =
      Affine.point (RatioMark.linear s) c n y ∨
    max (extent K) (1/4) < (2:ℝ)^d *
      dist (Affine.point (RatioMark.linear s) c n x) (Affine.point (RatioMark.linear s) c n y)

theorem mesh [Fintype A] [Nonempty A] (n : ℕ) :
    ∀ᶠ d : ℕ in atTop, gap s c n d := by
  let f (w : Word A n) := Affine.point (RatioMark.linear s) c n (extend w)
  have fact (x : Path A) : Affine.point (RatioMark.linear s) c n x = f (block 0 n x) :=
    congrFun (multiply_depends (Affine.letter (RatioMark.linear s) c) n
      (read_extend (block 0 n x))).symm 0
  have good : ∀ᶠ d : ℕ in atTop, ∀ i j : Word A n, f i = f j ∨
      max (extent K) (1/4) < (2:ℝ)^d * dist (f i) (f j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases eq : f i = f j
    · exact Eventually.of_forall fun _ => Or.inl eq
    have live := dist_pos.mpr eq
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_gt_atTop (max (extent K) (1/4) / dist (f i) (f j)))] with d h
    exact Or.inr ((div_lt_iff₀ live).mp h)
  filter_upwards [good] with d h x y
  rw [fact x,fact y]
  exact h _ _

theorem carry (r : RatioMark K) {d T : ℕ}
    (room : r.level + d ≤ T) (x y : Space K) :
    (2:ℝ)^d * dist x y ≤ (2:ℝ)^T * dist (r.act x) (r.act y) := by
  calc
    _ ≤ ((2:ℝ)^r.level*r.ratio) * (2^d * dist x y) :=
      le_mul_of_one_le_left (by positivity) r.rounded.1
    _ = (2:ℝ)^(r.level+d) * dist (r.act x) (r.act y) := by
      rw [pow_add,r.metric]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) room) dist_nonneg

end CutOverlaps.Dictionary.Layout
