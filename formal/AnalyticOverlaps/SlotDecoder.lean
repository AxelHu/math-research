import AnalyticOverlaps.SlotEntropy

/-! A refined label is ambiguous when the same data allow another label.
The candidate decoder pays only on the ambiguous cells. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {X A C Y O : Type*}

def Ambiguous (b : X → Y) (f : X → O) (x : X) : Prop :=
  ∃ y, f y = f x ∧ b y ≠ b x

lemma Ambiguous.transfer {b : X → Y} {f : X → O} {x y : X}
    (h : Ambiguous b f x) (he : f y = f x) : Ambiguous b f y := by
  by_cases hb : b y = b x
  · simpa only [Ambiguous, he, hb] using h
  · exact ⟨x, he.symm, Ne.symm hb⟩

def hit (E : Prop) : ℝ := if E then 1 else 0

lemma hit_nonneg (E : Prop) : 0 ≤ hit E := by
  unfold hit
  split <;> simp

lemma hit_mono {E F : Prop} (h : E → F) : hit E ≤ hit F := by
  unfold hit
  split <;> split <;> simp_all

variable [Fintype A] {p : A → ℝ}

/-- Each outcome in a nontrivial coarse cell misses at least one atom of
mass λ. This pointwise lower bound is in nats, hence also holds in bits. -/
lemma ambiguity_price (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    {μ₀ : ℝ} (hmin : ∀ a, μ₀ ≤ p a)
    (b : A → Y) (c : A → C) (x : A) :
    hit (Ambiguous b c x) * μ₀ ≤ surprise p b c x := by
  by_cases he : Ambiguous b c x
  · simp only [hit, if_pos he, one_mul]
    obtain ⟨y, hy, hyx⟩ := he
    let d := fun z => (c z, b z)
    have hn : y ∉ cell d x := by simp [d, hyx]
    have hs : insert y (cell d x) ⊆ cell c x := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_cell.mpr hy
      · exact mem_cell.mpr (congrArg Prod.fst (mem_cell.mp hz))
    have hgap : p y + mass p d x ≤ mass p c x := by
      rw [mass, ← sum_insert hn]
      exact sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => (hp z).le)
    have hratio : mass p d x / mass p c x ≤ 1 - p y := by
      rw [div_le_iff₀ (mass_pos hp c x)]
      nlinarith [mul_le_mul_of_nonneg_left (mass_le_one hp hp1 c x) (hp y).le]
    have hlog := log_le_sub_one_of_pos (div_pos (mass_pos hp d x) (mass_pos hp c x))
    rw [log_div (mass_pos hp d x).ne' (mass_pos hp c x).ne'] at hlog
    change μ₀ ≤ log (mass p c x) - log (mass p d x)
    linarith [hmin y]
  · simpa only [hit, if_neg he, zero_mul] using surprise_nonneg hp b c x

def code (p : A → ℝ) (a : X → A) (b : A → Y) (c : A → C)
    (f : X → O) (M : ℝ) (x : X) : ℝ :=
  (p (a x) / mass p (fun i => (c i, b i)) (a x)) /
    (if Ambiguous (b ∘ a) f x then M else 1)

lemma code_log (hp : ∀ i, 0 < p i) (a : X → A) (b : A → Y) (c : A → C)
    (f : X → O) {M : ℝ} (hM : 0 < M) (x : X) :
    log (code p a b c f M x) =
      log (p (a x)) - log (mass p c (a x)) + surprise p b c (a x)
        - hit (Ambiguous (b ∘ a) f x) * log M := by
  have hm := mass_pos hp (fun i => (c i, b i)) (a x)
  have hq := div_pos (hp (a x)) hm
  by_cases he : Ambiguous (b ∘ a) f x
  · simp only [code, hit, if_pos he, one_mul, surprise, log_div hq.ne' hM.ne',
      log_div (hp (a x)).ne' hm.ne']
    ring
  · simp only [code, hit, if_neg he, zero_mul, div_one, surprise,
      log_div (hp (a x)).ne' hm.ne']
    ring

lemma decoder_code (hp : ∀ i, 0 < p i) (a : X → A) (b : A → Y)
    (c : A → C) (f : X → O) (hc : ∀ x y, f y = f x → c (a y) = c (a x))
    {M : ℝ} (hM : 0 < M) (hcard : (Fintype.card A : ℝ) ≤ M) :
    Decoder a f (code p a b c f M) := by
  let q := fun i => (c i, b i)
  have hm := mass_pos hp q
  constructor
  · intro x
    refine div_pos (div_pos (hp (a x)) (hm (a x))) ?_
    split <;> positivity
  intro x
  by_cases he : Ambiguous (b ∘ a) f x
  · refine ⟨fun _ => 1 / M, fun _ => by positivity, ?_, ?_⟩
    · simpa [sum_const, nsmul_eq_mul, ← mul_div_assoc] using
        (div_le_one hM).mpr hcard
    intro y hy
    rw [code, if_pos (he.transfer hy)]
    exact div_le_div_of_nonneg_right
      ((div_le_one (hm (a y))).mpr (mass_ge hp q (a y))) hM.le
  · refine ⟨fun i => if i ∈ cell q (a x) then p i / mass p q (a x) else 0,
      fun i => ?_, ?_, ?_⟩
    · dsimp only
      split
      · exact (div_pos (hp i) (hm (a x))).le
      · exact le_rfl
    · rw [sum_ite_mem, univ_inter]
      simp only [div_eq_mul_inv, ← sum_mul]
      exact (mul_inv_cancel₀ (hm (a x)).ne').le
    intro y hy
    have hy0 : ¬ Ambiguous (b ∘ a) f y := fun ha => he (ha.transfer hy.symm)
    have eq : q (a y) = q (a x) :=
      Prod.ext (hc x y hy) (by_contra fun h => he ⟨y, hy, h⟩)
    change (p (a y) / mass p q (a y)) /
      (if Ambiguous (b ∘ a) f y then M else 1) ≤ _
    dsimp only
    rw [if_neg hy0, div_one, mass_same eq, if_pos (mem_cell.mpr eq)]

end AnalyticOverlaps.Slot
