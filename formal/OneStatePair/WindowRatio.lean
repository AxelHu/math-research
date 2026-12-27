import OneStatePair.MeanLength
import OneStatePair.Example

/-!
# Counting admissible offsets and their total length

For large widths one of the offsets hits the admissible residue class
at or beyond the mean length. At bounded widths every length grows
with the centre. The fraction of mass carried by short offsets is
controlled by a corner of the offset square.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

def visits (p : Law A) (s t n L : ℕ) :=
  ∑ u ∈ pairs L, Rows.mass p s t (length n L u)

def letters (p : Law A) (s t n L : ℕ) :=
  ∑ u ∈ pairs L, Rows.mass p s t (length n L u) * (length n L u : ℝ)

/-- A sufficiently wide window always contains a long offset in the class. -/
private theorem long_hit (hs : s ∈ p.active) (ht : t ∈ p.active) :
    ∃ W : ℕ, ∀ n L : ℕ, W ≤ L → ∃ u ∈ pairs L,
      n + L ≤ length n L u ∧ share p s t / 2 ≤ Rows.mass p s t (length n L u) := by
  obtain ⟨d, hd, law⟩ := Rows.cyclic p
  obtain ⟨a, ha, _, live, _⟩ := law s hs t ht
  obtain ⟨N, ok⟩ := eventually_atTop.1 (live.and (Rows.positive_rows hs ht))
  refine ⟨max d N, ?_⟩
  intro n L wide
  let k := (d - (L + n) % d + a) % d
  have rem := Nat.mod_lt (L + n) hd
  have in_class : (L + n + k) % d = a := by
    dsimp only [k]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show (L + n) % d + (d - (L + n) % d + a) = d + a by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  have hk : k < L := (Nat.mod_lt _ hd).trans_le (by omega)
  refine ⟨(0, k), ?_, ?_, ?_⟩
  · simp only [pairs, Finset.mem_product, Finset.mem_range]
    omega
  · simp only [length, Nat.sub_zero]
    omega
  simp only [length, Nat.sub_zero]
  obtain ⟨good, bound⟩ := ok (L + n + k) (by omega)
  exact bound (good.mpr in_class)

variable {ι : Type*} {l : Filter ι} {n L : ι → ℕ}

/-- A diverging width suffices, with no condition on the centres. -/
theorem visits_pos (hs : s ∈ p.active) (ht : t ∈ p.active)
    (n : ι → ℕ) (wide : Tendsto L l atTop) :
    ∀ᶠ i in l, 0 < visits p s t (n i) (L i) := by
  obtain ⟨W, hit⟩ := long_hit hs ht
  filter_upwards [wide.eventually (eventually_ge_atTop W)] with i hi
  obtain ⟨u, hu, _, good⟩ := hit (n i) (L i) hi
  refine lt_of_lt_of_le ((half_pos (share_pos hs ht)).trans_le good) ?_
  exact Finset.single_le_sum (f := fun v => Rows.mass p s t (length (n i) (L i) v))
    (fun _ _ => measureReal_nonneg) hu

private theorem letters_top (hs : s ∈ p.active) (ht : t ∈ p.active)
    (grow : Tendsto (fun i => n i + L i) l atTop)
    (live : ∀ᶠ i in l, 0 < visits p s t (n i) (L i)) :
    Tendsto (fun i => letters p s t (n i) (L i)) l atTop := by
  obtain ⟨W, hit⟩ := long_hit hs ht
  obtain ⟨N, bound⟩ := eventually_atTop.1 (Rows.positive_rows hs ht)
  have pos := half_pos (share_pos hs ht)
  apply tendsto_atTop.2
  intro b
  obtain ⟨M, big⟩ := exists_nat_gt (b / (share p s t / 2))
  filter_upwards [grow.eventually (eventually_ge_atTop (W + N + M)), live] with i hi good
  change W + N + M ≤ n i + L i at hi
  obtain ⟨u, hu, large, high⟩ : ∃ u ∈ pairs (L i),
      M ≤ length (n i) (L i) u ∧ share p s t / 2 ≤ Rows.mass p s t (length (n i) (L i) u) := by
    by_cases h : W ≤ L i
    · obtain ⟨u, hu, large, high⟩ := hit (n i) (L i) h
      exact ⟨u, hu, by omega, high⟩
    unfold visits at good
    obtain ⟨u, hu, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero good.ne'
    have long : N + M ≤ length (n i) (L i) u := by unfold length; omega
    exact ⟨u, hu, by omega, bound _ (by omega) (lt_of_le_of_ne measureReal_nonneg ne.symm)⟩
  have le : b ≤ share p s t / 2 * (M : ℝ) := (div_lt_iff₀' pos).mp big |>.le
  refine le.trans ((mul_le_mul high (Nat.cast_le.mpr large) (Nat.cast_nonneg M)
    (pos.le.trans high)).trans ?_)
  exact Finset.single_le_sum (f := fun v => Rows.mass p s t (length (n i) (L i) v) *
    (length (n i) (L i) v : ℝ)) (fun _ _ => mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)) hu

/-- Offsets of length below M fit in an M by M corner, uniformly in n and L. -/
private theorem corner (n L M : ℕ) :
    ((pairs L).filter (fun u => length n L u < M)).card ≤ M * M := by
  have c : (pairs M).card = M * M := by simp only [pairs, Finset.card_product, Finset.card_range]
  rw [← c]
  apply Finset.card_le_card_of_injOn (fun u => (L - u.1, u.2))
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    unfold length at h
    simp only [Finset.mem_coe, pairs, Finset.mem_product, Finset.mem_range]
    omega
  intro u hu v hv eq
  have a := (Finset.mem_filter.mp hu).1
  have b := (Finset.mem_filter.mp hv).1
  simp only [pairs, Finset.mem_product, Finset.mem_range] at a b
  simp only [Prod.mk.injEq] at eq
  exact Prod.ext (by omega) eq.2

private theorem visits_bound (p : Law A) (s t n L M : ℕ) :
    (M : ℝ) * visits p s t n L ≤ letters p s t n L + (M : ℝ) ^ 3 := by
  let short := fun u => length n L u < M
  have count : (∑ u ∈ pairs L, if short u then (M : ℝ) else 0) ≤ (M : ℝ) ^ 3 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ ((M * M : ℕ) : ℝ) * M :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (corner n L M)) (Nat.cast_nonneg M)
      _ = _ := by rw [Nat.cast_mul]; ring
  unfold visits letters
  refine le_trans ?_ (add_le_add le_rfl count)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  have nn : 0 ≤ Rows.mass p s t (length n L u) := measureReal_nonneg
  split_ifs with h
  · have small : Rows.mass p s t (length n L u) ≤ 1 := measureReal_le_one
    exact (mul_le_of_le_one_right (Nat.cast_nonneg M) small).trans
      (le_add_of_nonneg_left (mul_nonneg nn (Nat.cast_nonneg _)))
  rw [add_zero, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_gt h)) nn

/-- The reciprocal of the mass-weighted mean length tends to zero.
Only eventual nonemptiness of the row is required, even at bounded width. -/
theorem visits_div_letters (hs : s ∈ p.active) (ht : t ∈ p.active)
    (grow : Tendsto (fun i => n i + L i) l atTop)
    (live : ∀ᶠ i in l, 0 < visits p s t (n i) (L i)) :
    Tendsto (fun i => visits p s t (n i) (L i) / letters p s t (n i) (L i)) l (𝓝 0) := by
  have top := letters_top hs ht grow live
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨M, high⟩ := exists_nat_gt (2 / ε)
  have mp : 0 < (M : ℝ) := (div_pos (by norm_num) pos).trans high
  filter_upwards [top.eventually (eventually_ge_atTop ((M : ℝ) ^ 3)), live] with i hi good
  have lp : 0 < letters p s t (n i) (L i) := (pow_pos mp 3).trans_le hi
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos good lp), div_lt_iff₀ lp]
  apply lt_of_mul_lt_mul_left _ mp.le
  calc
    _ ≤ letters p s t (n i) (L i) + (M : ℝ) ^ 3 :=
      visits_bound p s t (n i) (L i) M
    _ ≤ 2 * letters p s t (n i) (L i) := by rw [two_mul]; exact add_le_add le_rfl hi
    _ < M * ε * letters p s t (n i) (L i) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ pos).mp high) lp
    _ = _ := mul_assoc _ _ _

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end

/-!
# Endogenous normalization of a window

Each offset is charged its actual number of letters on the chosen
endpoint event. Wide windows work even with a central block of length
zero. The nonempty-window condition matters for bounded widths.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows


variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {I : Type*} {l : Filter I} {n L : I → ℕ}

def offsets (p : Law A) (s t n L : ℕ) : Sample (ℕ × ℕ) where
  indices := pairs L
  size := length n L
  weight u := mass p s t (length n L u)
  nonneg _ _ := measureReal_nonneg

theorem length_pos {n L : ℕ} {u : ℕ × ℕ} (hu : u ∈ pairs L) : 0 < length n L u := by
  simp only [pairs,Finset.mem_product,Finset.mem_range] at hu
  unfold length
  omega

theorem offsets_valid {n L : ℕ} (hit : 0 < visits p s t n L) :
    (offsets p s t n L).Valid p s t := by
  refine ⟨?_,fun _ hu pos => ⟨length_pos hu,pos⟩⟩
  apply lt_of_lt_of_le hit
  apply Finset.sum_le_sum
  intro u hu
  exact le_mul_of_one_le_right measureReal_nonneg
    (by exact_mod_cast (length_pos (n := n) hu))

theorem offsets_long (hs : s ∈ p.active) (ht : t ∈ p.active)
    (grow : Tendsto (fun i => n i + L i) l atTop)
    (hit : ∀ᶠ i in l, 0 < visits p s t (n i) (L i)) :
    Long (fun i => offsets p s t (n i) (L i)) p s t l :=
  ⟨hit.mono fun _ h => offsets_valid h,visits_div_letters hs ht grow hit⟩

theorem wide_long (hs : s ∈ p.active) (ht : t ∈ p.active)
    (n : I → ℕ) (wide : Tendsto L l atTop) :
    Long (fun i => offsets p s t (n i) (L i)) p s t l :=
  offsets_long hs ht (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) wide)
    (visits_pos hs ht n wide)

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

omit [Nonempty A] in
/-- Ratio of two unnormalized sums. A zero-mass offset contributes zero
to both independently of Lean's convention for division by zero. -/
theorem ratio (d : Scheme p E) (s t n L : ℕ) :
    (offsets p s t n L).reading s t d =
      (∑ u ∈ pairs L, row d s t (length n L u)) / letters p s t n L := by
  suffices same : ∀ u ∈ pairs L, mass p s t (length n L u) * length n L u *
      read d s t (length n L u) = row d s t (length n L u) by
    change (∑ u ∈ pairs L, mass p s t (length n L u) * length n L u *
      read d s t (length n L u)) / letters p s t n L = _
    rw [Finset.sum_congr rfl same]
  intro u hu
  have m := length_pos (n := n) hu
  by_cases z : mass p s t (length n L u) = 0
  · unfold mass at z
    simp only [mass,z,zero_mul,row,weighted]
  rw [Rows.read,mul_div_cancel₀ _ (mul_ne_zero z (Nat.cast_ne_zero.mpr m.ne'))]

theorem wide [l.NeBot] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    (g : SimInput A E) (hs : s ∈ p.active) (ht : t ∈ p.active)
    (n : I → ℕ) (grow : Tendsto L l atTop) :
    let S := g.system
    let T := S.bottom p
    Ball.Hausdorff (S.measure p) (S.relative T) ∧
      Result (fun i => offsets p s t (n i) (L i)) l s t T (S.relative T) :=
  ⟨(g.compatible p).exact,((wide_long hs ht n grow).relative g (g.system.bottom p) hs ht).2⟩

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end

/-!
# The corrected estimator on the alternating source

Each charged occurrence carries one bit per letter. Both finite scores
are therefore exact, independently of the sizes and weights.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Scheme Rows


variable {J : Type*}
open Alternating
open scoped ENNReal Fin.CommRing

variable {F : Bit → ℕ} (inj : Function.Injective F)
    (ph : ∀ i : Bit, ∀ᵐ x ∂noise, law.state (mark i x) = F i)
    {r : ℝ} (hr : 0 < r) (lt : r < 1) (rat : ∃ a : ℚ, (a:ℝ) = r)

include inj ph rat in
theorem bits_per_letter (i j : Bit) {a : Sample J} (ok : a.Valid law (F i) (F j)) :
    a.reading (F i) (F j) (report r hr lt) = 1 := by
  have point (u : J) (hu : u ∈ a.indices) :
      a.weight u * a.size u * read (report r hr lt) (F i) (F j) (a.size u) =
        a.weight u * a.size u := by
    rcases (a.nonneg u hu).eq_or_lt with zero|pos
    · simp only [←zero,zero_mul]
    obtain ⟨m,h⟩ := ok.live u hu pos
    have eq : i + (a.size u:Bit) = j := by
      by_contra ne
      rw [Alternating.mass rfl inj ph,if_neg ne] at h
      exact lt_irrefl _ h
    rw [Rows.read_eq _ h,Alternating.bits inj ph hr lt rat i j _ eq,div_self (by positivity),mul_one]
  unfold Sample.reading Sample.blend
  rw [Finset.sum_congr rfl point]
  exact div_self ok.positive.ne'

include inj ph rat in
theorem exact_scores (i j : Bit) {a : Sample J} (ok : a.Valid law (F i) (F j)) :
    let S := (input r hr lt).system
    let T := S.bottom law
    let α := Real.log 2 / Real.log r⁻¹
    a.first (F i) (F j) T = min 1 α ∧ a.second (F i) (F j) T = max 1 α := by
  let S := (input r hr lt).system
  let T := S.bottom law
  have yes := active rfl inj ph i
  have one : a.reading (F i) (F j) (S.scheme T) = 1 := bits_per_letter inj ph hr lt rat i j ok
  change a.first (F i) (F j) T = _ ∧ a.second (F i) (F j) T = _
  rw [a.short yes ok (line_bound T _),a.short_second yes ok (line_bound T _)
    (distinct hr lt rat),Sample.score,sub_self,zero_add,one,one_mul,factor,exponent]
  exact ⟨rfl,rfl⟩

include rat in
theorem calibrated (n L : ℕ) :
    let S := (input r hr lt).system
    let T := S.bottom law
    let α := Real.log 2 / Real.log r⁻¹
    ∃ F : Bit → ℕ, Function.Injective F ∧
      (∀ i : Bit, ∀ᵐ x ∂noise, law.state (mark i x) = F i) ∧
      ∀ i j : Bit, 0 < visits law (F i) (F j) n L →
        let a := offsets law (F i) (F j) n L
        a.first (F i) (F j) T = min 1 α ∧ a.second (F i) (F j) T = max 1 α := by
  obtain ⟨G,hg,phase⟩ := phases law rfl
  exact ⟨G,hg,phase,fun i j hit => exact_scores hg phase hr lt rat i j (offsets_valid hit)⟩

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end
