import WeightedSpectrum.AffineDigits

/-! Pure high and pure low families embedded in the same level of
the original system. A single representative supplies the required
lower bound for the merged reference mass. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Letter Finset
variable (S : System)

def highMaps (n : ℕ) := pureMaps S.a S.b S.b n
def lowMaps (n : ℕ) := pureMaps 1 S.a S.d n

theorem highMaps_card (hc : Nat.Coprime S.a S.b) (n : ℕ) :
    (S.highMaps n).card = S.b^n := pure_card S.b_pos hc le_rfl n

theorem lowMaps_card (n : ℕ) :
    (S.lowMaps n).card = S.d^n := pure_card S.a_pos (Nat.coprime_one_left _) S.d_lt.le n

theorem high_slope {g : Label} {n : ℕ} (hg : g ∈ S.highMaps n) :
    g.1 = S.highRatio^n := pure_slope hg

theorem low_slope {g : Label} {n : ℕ} (hg : g ∈ S.lowMaps n) :
    g.1 = S.lowRatio^n := by
  simpa only [Nat.cast_one] using pure_slope hg

theorem pure_disjoint (hsep : S.b < S.a^2) {n : ℕ} (hn : 0 < n) :
    Disjoint (S.highMaps n) (S.lowMaps n) := by
  have ha := S.a_real
  have hb := S.b_real
  have hlt : S.lowRatio < S.highRatio := by
    rw [lowRatio, highRatio, div_lt_div_iff₀ ha hb, one_mul, ← sq]
    exact_mod_cast hsep
  apply disjoint_left.mpr
  intro g hg hg'
  exact (pow_lt_pow_left₀ hlt (by unfold lowRatio; positivity) hn.ne').ne
    ((S.low_slope hg').symm.trans (S.high_slope hg))

private theorem extend_digit {r m n x i : ℕ} (hm : 0 < m)
    {w : Word} {e : Letter} (hw : S.output w = digitLabel r m n x)
    (hf : S.factor e = (r : ℝ)/m) (he : S.letter e 0 = (i : ℝ)/m) :
    S.output (w ++ [e]) = digitLabel r m (n+1) (step r m n (x,i)) := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj hw
  have hp : (m : ℝ) ≠ 0 := by positivity
  apply Prod.ext
  · change S.ratio (highs (w ++ [e])) (lows (w ++ [e])) = ((r : ℝ)/m)^(n+1)
    rw [highs_append, lows_append, ratio_add, ratio_cons, h1, hf, pow_succ]
    simp [ratio]
  · change S.act (w ++ [e]) 0 = _
    rw [act_append, act_cons, act_nil, he, S.act_affine w ((i : ℝ)/m), h1, h2]
    simp only [digitLabel, step, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, div_pow, pow_succ]
    field_simp

private theorem realizes_digits {r m D : ℕ} (hm : 0 < m) (tag : ℕ → Letter)
    (α p : ℝ)
    (hs : ∀ i < D, S.valid (tag i) ∧ S.factor (tag i) = (r : ℝ)/m ∧
      S.letter (tag i) 0 = (i : ℝ)/m ∧ S.letterMass α (1-α) (tag i) = p)
    {n : ℕ} {g : Label} (hg : g ∈ pureMaps r m D n) :
    ∃ w ∈ S.level n, S.output w = g ∧ S.weight α (1-α) w = p^n := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
  clear hg
  induction n generalizing x with
  | zero =>
    have he : x = 0 := by simpa [numbers] using hx
    exact ⟨[], by simp, by simp [he, output, digitLabel, ratio], by simp⟩
  | succ n ih =>
    obtain ⟨⟨u, i⟩, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨hnum, hi⟩ := mem_product.mp hu
    obtain ⟨hv, hf, he, hp⟩ := hs i (mem_range.mp hi)
    obtain ⟨w, hw, hmap, hwgt⟩ := ih u hnum
    refine ⟨w ++ [tag i], ?_, S.extend_digit hm hmap hf he, ?_⟩
    · obtain ⟨hw', hn⟩ := S.level_iff.mp hw
      simp [hw', hn]
      exact hv
    · rw [weight_append, hwgt, weight_cons, weight_nil, hp, mul_one, pow_succ]

theorem high_realization (α : ℝ) {n : ℕ} {g : Label} (hg : g ∈ S.highMaps n) :
    ∃ w ∈ S.level n, S.output w = g ∧ S.weight α (1-α) w = (α/S.b)^n := by
  refine S.realizes_digits S.b_pos high α (α/S.b) ?_ hg
  intro i hi
  exact ⟨hi, rfl, by simp, rfl⟩

theorem low_realization (α : ℝ) {n : ℕ} {g : Label} (hg : g ∈ S.lowMaps n) :
    ∃ w ∈ S.level n, S.output w = g ∧ S.weight α (1-α) w = ((1-α)/S.d)^n := by
  refine S.realizes_digits S.a_pos low α ((1-α)/S.d) ?_ hg
  intro i hi
  exact ⟨hi, by simp [lowRatio], by simp, rfl⟩

end WeightedSpectrum.Affine.System
