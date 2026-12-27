import OneStatePair.Alternating
import CutOverlaps.IidSpelling

/-!
# Coincidences for a rational contraction on two alternating phases

Subtract the two translation digits at each position after clearing
denominators. In one phase the differences have absolute value at most one.
Without the phase restriction the corresponding bound is three.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

def input (r : ℝ) (hr : 0 < r) (lt : r < 1) : SimInput Letter ℝ where
  b a := 2 * (a.1.val : ℝ) + a.2.val
  U _ := LinearIsometryEquiv.refl ℝ ℝ
  r _ := r
  pos _ := hr
  small _ := lt

private def digit (w : Letter) : ℤ := 2 * (w.1.val : ℤ) + w.2.val

/-- The displacement difference with the powers of the denominator cleared. -/
private def numerator (q : ℚ) (x y : Path Letter) : ℕ → ℤ
  | 0 => 0
  | m+1 => q.den * numerator q x y m + q.num^m * (digit (x m) - digit (y m))

private theorem numerator_zero {q : ℚ} {x y : Path Letter} {m : ℕ}
    (small : ∀ k : ℕ, k < m → (digit (x k) - digit (y k)).natAbs < q.den)
    (h : numerator q x y m = 0) : block 0 m x = block 0 m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [numerator] at h
    -- The leading multiplier is a unit modulo the denominator.
    have dvd : q.den ∣ (digit (x m) - digit (y m)).natAbs := by
      apply (q.reduced.pow_left m).symm.dvd_of_dvd_mul_left
      have e : q.num^m * (digit (x m) - digit (y m)) =
          (q.den : ℤ) * (-numerator q x y m) := by
        rw [mul_neg]
        linarith only [h]
      exact ⟨(-numerator q x y m).natAbs,
        by simpa [Int.natAbs_pow,Int.natAbs_mul] using congrArg Int.natAbs e⟩
    have last : x m = y m := by
      have eq : digit (x m) = digit (y m) := by
        by_contra ne
        have pos : 0 < (digit (x m) - digit (y m)).natAbs := by omega
        exact (small m (by omega)).not_ge (Nat.le_of_dvd pos dvd)
      unfold digit at eq
      apply Prod.ext <;> apply Fin.ext <;> omega
    rw [last,sub_self,mul_zero,add_zero] at h
    have earlier := ih (fun k hk => small k (by omega))
      ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast q.den_pos.ne'))
    funext j
    by_cases hj : j.val < m
    · exact congrFun earlier ⟨j.val,hj⟩
    simp [block, show j.val = m by omega, last]

private theorem scaled_difference {q : ℚ} (hr : 0 < (q:ℝ)) (lt : (q:ℝ) < 1)
    (x y : Path Letter) (m : ℕ) (z w : ℝ) :
    (q.den:ℝ)^m * (points (input q hr lt).system.f (chunk m x) z -
      points (input q hr lt).system.f (chunk m y) w) =
        (q.den:ℝ) * numerator q x y m + (q.num:ℝ)^m * (z-w) := by
  induction m generalizing z w with
  | zero =>
    rw [numerator,Int.cast_zero,mul_zero,zero_add,pow_zero,pow_zero,one_mul,one_mul]
    rfl
  | succ m ih =>
    have step (a : Path Letter) (u : ℝ) :
        points (input q hr lt).system.f (chunk (m+1) a) u =
          points (input q hr lt).system.f (chunk m a) ((digit (a m):ℝ) + q*u) := by
      rw [chunk_add,chunk_one,points,move_append]
      simp only [shift,zero_add,digit]
      push_cast
      rfl
    have rel : (q.den:ℝ) * q = q.num := by
      rw [Rat.cast_def]
      exact mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne')
    rw [step,step,pow_succ' (q.den:ℝ),mul_assoc,ih,numerator]
    push_cast
    rw [pow_succ (q.num:ℝ)]
    linear_combination (q.num:ℝ)^m * (z-w) * rel

private theorem small_digits {q : ℚ} (hr : 0 < (q:ℝ)) (lt : (q:ℝ) < 1)
    {m : ℕ} {x y : Path Letter} {z : ℝ}
    (small : ∀ k : ℕ, k < m → (digit (x k) - digit (y k)).natAbs < q.den)
    (e : points (input q hr lt).system.f (chunk m x) z =
      points (input q hr lt).system.f (chunk m y) z) : block 0 m x = block 0 m y := by
  have h := scaled_difference hr lt x y m z z
  rw [e,sub_self,sub_self,mul_zero,mul_zero,add_zero,eq_comm] at h
  have pos : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  apply numerator_zero small
  exact_mod_cast (mul_eq_zero.mp h).resolve_left pos.ne'

/-- Even equality at a single common argument determines both digits
of every letter, for arbitrary words of the same length. -/
theorem digits_unique {q : ℚ} (hr : 0 < (q:ℝ)) (lt : (q:ℝ) < 1) (big : 3 < q.den)
    {m : ℕ} {x y : Path Letter} {z : ℝ}
    (e : points (input q hr lt).system.f (chunk m x) z =
      points (input q hr lt).system.f (chunk m y) z) : block 0 m x = block 0 m y := by
  apply small_digits hr lt _ e
  intro k _
  have range (a : Letter) : 0 ≤ digit a ∧ digit a ≤ 3 := by
    unfold digit
    omega
  have u := range (x k)
  have v := range (y k)
  omega

private theorem recover {r : ℝ} (hr : 0 < r) (lt : r < 1) (rat : ∃ q : ℚ, (q:ℝ) = r)
    {i : Bit} {x y : Path Bit} {m : ℕ} {z : ℝ}
    (e : points (input r hr lt).f (chunk m (mark i x)) z =
      points (input r hr lt).f (chunk m (mark i y)) z) :
    block 0 m x = block 0 m y := by
  obtain ⟨q, eq⟩ := rat
  have big : 1 < q.den := by
    have hp := q.den_pos
    by_contra! small
    rw [Rat.cast_def,show q.den = 1 by omega,Nat.cast_one,div_one] at eq
    have lo : (0:ℤ) < q.num := by exact_mod_cast (eq.symm ▸ hr : 0 < (q.num:ℝ))
    have hi : q.num < 1 := by exact_mod_cast (eq.symm ▸ lt : (q.num:ℝ) < 1)
    omega
  subst r
  have h := small_digits hr lt (x:=mark i x) (y:=mark i y) (m:=m) (by
    intro k _
    simp only [digit, mark, add_sub_add_left_eq_sub]
    have a : (x k).val < 2 := (x k).isLt
    have b : (y k).val < 2 := (y k).isLt
    omega) e
  funext j
  exact congrArg Prod.snd (congrFun h j)

private theorem uniform {m : ℕ} (w : Word Bit m) :
    noise.real (MobiusOverlaps.Cuts.cylinder 0 w) = (1/2:ℝ)^m := by
  have single (j : Bit) : coin.real {j} = 1/2 := by
    rw [coin,measureReal_def,Tail.Digit.single]
    norm_num
  rw [noise, Line.Iid.probability, Line.Iid.weight]
  simp only [single, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every finite bit string marked by either phase occurs with positive probability. -/
theorem live_word (i : Bit) (x : Path Bit) (m : ℕ) :
    0 < law.μ {y | block 0 m y = block 0 m (mark i x)} := by
  have pos : 0 < noise.real (MobiusOverlaps.Cuts.cylinder 0 (block 0 m x)) := by
    rw [uniform]
    positivity
  apply pos_iff_ne_zero.mpr
  intro h
  have null := component_ac i h
  have meas : MeasurableSet {y | block 0 m y = block 0 m (mark i x)} :=
    cylinder_measurable 0 (block 0 m (mark i x))
  rw [component, Measure.map_apply (mark_m i) meas] at null
  have sub : MobiusOverlaps.Cuts.cylinder 0 (block 0 m x) ⊆
      mark i ⁻¹' {y | block 0 m y = block 0 m (mark i x)} := by
    intro y hy
    change block 0 m y = block 0 m x at hy
    change block 0 m (mark i y) = block 0 m (mark i x)
    funext j
    exact Prod.ext rfl (congrFun hy j)
  rw [measureReal_def, measure_mono_null sub null, ENNReal.toReal_zero] at pos
  exact lt_irrefl _ pos

/-- Each free report fibre, restricted to the given phase, agrees
almost surely with a single binary cylinder. -/
theorem word_bits (p : Law Letter) (i : Bit) (m : ℕ) {s t : ℕ} (ht : t ∈ p.active)
    (rows : ∀ᵐ x ∂noise, p.state (mark i x) = s ∧ p.state (shift m (mark i x)) = t)
    {r : ℝ}
    (hr : 0 < r) (lt : r < 1) (rat : ∃ a : ℚ, (a:ℝ) = r) :
    let S := (input r hr lt).system
    (S.scheme (S.bottom p)).free (component i) m = m := by
  let S := (input r hr lt).system
  let d := S.scheme (S.bottom p)
  let R := d.representative m
  obtain ⟨z,hz⟩ := (p.room_carries S.measurable t).live ht
  have mass : ∀ᵐ x ∂noise, Report.mass (component i) R (R (mark i x)) = (1/2:ℝ)^m := by
    filter_upwards [rows] with x hx
    rw [Report.mass,component,measureReal_def,Measure.map_apply (mark_m i) (R.fibre_m _),
      ←measureReal_def,←uniform (block 0 m x)]
    apply measureReal_congr
    filter_upwards [rows] with y hy
    change (R (mark i y) = R (mark i x)) = (block 0 m y = block 0 m x)
    have ends : Scheme.ends p m (mark i y) = Scheme.ends p m (mark i x) := by
      rw [Scheme.ends_val,Scheme.ends_val,hx.1,hx.2,hy.1,hy.2]
    apply propext
    rw [show R = d.representative m from rfl,d.representative_eq m ends,hy.2]
    constructor
    · intro same
      have eq : points S.f (chunk m (mark i y)) z - points S.f (chunk m (mark i x)) z = 0 :=
        d.same_iff.mp same z hz
      exact recover hr lt rat (sub_eq_zero.mp eq)
    · intro eq
      have same : block 0 m (mark i y) = block 0 m (mark i x) := by
        funext j
        exact Prod.ext rfl (congrFun eq j)
      rw [← Scheme.letters,← Scheme.letters,same]
      rfl
  change (∫ x, Report.info (component i) R x ∂noise.map (mark i)) = _
  rw [integral_map (mark_m i).aemeasurable (Report.info_m _ _).aestronglyMeasurable]
  calc
    _ = ∫ _ : Path Bit, (m:ℝ) ∂noise := by
      apply integral_congr_ae
      filter_upwards [mass] with x hx
      rw [Report.info, hx, CutOverlaps.bits, Real.log_pow, one_div, Real.log_inv]
      have nz := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
      field_simp
    _ = (m:ℝ) := by rw [integral_const, probReal_univ, one_smul]

/-! ## Exact overlaps when the initial phases may differ -/

def allowed (m : ℕ) (x : Path Letter) := 0 < law.μ {y | block 0 m y = block 0 m x}

def collision (r : ℝ) (hr : 0 < r) (lt : r < 1) : Prop :=
  ∃ (m : ℕ) (x y : Path Letter), allowed m x ∧ allowed m y ∧
    block 0 m x ≠ block 0 m y ∧
    ∀ z : ℝ, points (input r hr lt).system.f (chunk m x) z =
      points (input r hr lt).system.f (chunk m y) z

def special (r : ℝ) := r = 1/3 ∨ r = 1/2 ∨ r = 2/3

private def start (a b : Bit) : Path Bit := fun j => if j = 0 then a else b

private theorem at_two {r : ℝ} (hr : 0 < r) (lt : r < 1) (a b : Bit) (z : ℝ) :
    points (input r hr lt).system.f (chunk 2 (mark 0 (start a b))) z =
       (a.val : ℝ) + r * (2 + (b.val:ℝ) + r*z) ∧
    points (input r hr lt).system.f (chunk 2 (mark 1 (start 0 0))) z = 2 + r * (r*z) := by
  let f := (input r hr lt).system.f
  have formula (x : Path Letter) : points f (chunk 2 x) z =
      2 * ((x 0).1.val:ℝ) + (x 0).2.val +
        r * (2 * ((x 1).1.val:ℝ) + (x 1).2.val + r*z) := by
    change points f (chunk (1+1) x) z = _
    rw [chunk_add,chunk_one,chunk_one,points,move_append]
    simp only [shift,zero_add]
    rfl
  change points f _ _ = _ ∧ points f _ _ = _
  rw [formula,formula]
  simp [mark,start,show (1:Bit)+1=0 by decide]

private theorem small_denominator {q : ℚ} (hr : 0 < (q:ℝ)) (lt : (q:ℝ) < 1)
    (small : q.den ≤ 3) : special q := by
  have hp : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hr lt ⊢
  have lo : 0 < q.num := by exact_mod_cast (div_pos_iff_of_pos_right hp).mp hr
  have hi : q.num < (q.den:ℤ) := by exact_mod_cast (div_lt_one hp).mp lt
  have cases : (q.num=1 ∧ q.den=3) ∨ (q.num=1 ∧ q.den=2) ∨
      (q.num=2 ∧ q.den=3) := by omega
  rcases cases with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> norm_num [special,a,b]

theorem later_parameters {n : ℕ} (hn : 2 ≤ n) :
    ¬special ((2 + (n:ℝ)⁻¹)⁻¹) := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have b : 0 < (n:ℝ) := by linarith
  unfold special
  push Not
  constructor
  · intro eq
    field_simp at eq
    linarith
  constructor
  · intro eq
    field_simp at eq
    linarith
  · intro eq
    field_simp at eq
    linarith

/-- A word from each phase with the same affine map, already at length two. -/
theorem cross {r : ℝ} (hr : 0 < r) (lt : r < 1) (h : special r) :
    collision r hr lt := by
  have make (a b : Bit) (e : (a.val:ℝ) + r * (2 + b.val) = 2) : collision r hr lt := by
    refine ⟨2, mark 0 (start a b),mark 1 (start 0 0),live_word _ _ _,live_word _ _ _,?_,?_⟩
    · intro same
      have bad := congrArg Prod.fst (congrFun same 0)
      change (0:Bit) = 1 at bad
      exact zero_ne_one bad
    intro z
    rw [(at_two hr lt a b z).1,(at_two hr lt a b z).2]
    linear_combination e
  rcases h with e|e|e
  · exact make 1 1 (by norm_num [e])
  · exact make 1 0 (by norm_num [e])
  · exact make 0 1 (by norm_num [e])

theorem classification {r : ℝ} (hr : 0 < r) (lt : r < 1)
    (rat : ∃ a : ℚ, (a:ℝ) = r) : collision r hr lt ↔ special r := by
  obtain ⟨q,rfl⟩ := rat
  refine ⟨?_,cross hr lt⟩
  rintro ⟨m,x,y,_,_,ne,eq⟩
  by_cases h : 3 < q.den
  · exact (ne (digits_unique hr lt h (eq 0))).elim
  exact small_denominator hr lt (le_of_not_gt h)

theorem late_free {r : ℝ} (hr : 0 < r) (lt : r < 1)
    {n : ℕ} (hn : 2 ≤ n) (ratio : r = (2 + (n:ℝ)⁻¹)⁻¹) :
    ¬ collision r hr lt := by
  have rat : ∃ a : ℚ, (a:ℝ) = r := ⟨(2 + (n:ℚ)⁻¹)⁻¹,by push_cast;exact ratio.symm⟩
  rw [classification hr lt rat,ratio]
  exact later_parameters hn

/-- At every reversal parameter with n ≥ 2 there is no overlap
even between arbitrary words, including words forbidden by the source. -/
theorem late_unique {r : ℝ} (hr : 0 < r) (lt : r < 1)
    {n : ℕ} (hn : 2 ≤ n) (ratio : r = (2 + (n:ℝ)⁻¹)⁻¹)
    {m : ℕ} {x y : Path Letter} {z : ℝ}
    (e : points (input r hr lt).system.f (chunk m x) z =
      points (input r hr lt).system.f (chunk m y) z) : block 0 m x = block 0 m y := by
  have rat : ∃ a : ℚ, (a:ℝ) = r := ⟨(2 + (n:ℚ)⁻¹)⁻¹,by push_cast; exact ratio.symm⟩
  obtain ⟨q,rfl⟩ := rat
  apply digits_unique hr lt _ e
  by_contra! small
  exact later_parameters hn (ratio ▸ small_denominator hr lt small)

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end
