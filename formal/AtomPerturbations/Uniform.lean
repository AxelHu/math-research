import AtomPerturbations.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Section 9: the simultaneous second and third normalized moments
can force arbitrarily many positive atoms, even with diffuse slack. -/

noncomputable section
namespace AtomPerturbations.Tail

theorem centered_identity (x : Tail) (c : ℝ) :
    (∑' i, x.size i * (x.size i - c)^2) =
      x.power 3 - (2*c) * x.power 2 + c^2 * x.mass := by
  have h₃ := x.summable_power (show 1 ≤ 3 by decide)
  have h₂ := (x.summable_power (show 1 ≤ 2 by decide)).mul_left (2*c)
  have h₁ := x.summable.mul_left (c^2)
  unfold power mass
  rw [← tsum_mul_left, ← tsum_mul_left, ← h₃.tsum_sub h₂, ← (h₃.sub h₂).tsum_add h₁]
  apply tsum_congr
  intro i
  ring

theorem centered_summable (x : Tail) (c : ℝ) :
    Summable fun i => x.size i * (x.size i - c)^2 := by
  have h₃ := x.summable_power (show 1 ≤ 3 by decide)
  have h₂ := (x.summable_power (show 1 ≤ 2 by decide)).mul_left (2*c)
  have h₁ := x.summable.mul_left (c^2)
  exact ((h₃.sub h₂).add h₁).congr fun i => by ring

/-- Equality in the moment bound leaves no unused mass and sets every
positive entry equal to c. -/
theorem rigid_size {x : Tail} {c : ℝ} (hc : 0 < c) (hm : x.mass ≤ 1)
    (h₂ : x.power 2 = c) (h₃ : x.power 3 = c^2) :
    x.mass = 1 ∧ ∀ i, x.size i = c := by
  have hp (i : x.Index) : 0 ≤ x.size i * (x.size i - c)^2 :=
    mul_nonneg (x.pos i).le (sq_nonneg _)
  have hz := x.centered_identity c
  rw [h₂, h₃] at hz
  have hn : 0 ≤ ∑' i, x.size i * (x.size i - c)^2 := tsum_nonneg hp
  have hzero : (∑' i, x.size i * (x.size i - c)^2) = 0 := by
    apply le_antisymm _ hn
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hm)]
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
    linarith
  · intro i
    have hi := (x.centered_summable c).le_tsum i fun j _ => hp j
    rw [hzero] at hi
    have he := (mul_eq_zero.mp (le_antisymm hi (hp i))).resolve_left (x.pos i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem rigid_count {x : Tail} {k : ℕ} (hk : 0 < k) (hm : x.mass ≤ 1)
    (h₂ : x.power 2 = 1 / (k : ℝ)) (h₃ : x.power 3 = (1 / (k : ℝ))^2) :
    Nonempty (x.Index ≃ Fin k) ∧ ∀ i, x.size i = 1 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨ht, hv⟩ := rigid_size (by positivity : 0 < 1 / (k : ℝ)) hm h₂ h₃
  refine ⟨?_, hv⟩
  have hf : (Set.univ : Set x.Index).Finite :=
    (x.finite_fiber (1 / (k : ℝ))).subset fun i _ => hv i
  letI : Finite x.Index := Set.finite_univ_iff.mp hf
  letI := Fintype.ofFinite x.Index
  simp only [mass, tsum_fintype, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin]
  have he : (Fintype.card x.Index : ℝ) = k := by
    rw [← mul_div_assoc, mul_one] at ht
    exact (div_eq_one_iff_eq hk'.ne').mp ht
  exact_mod_cast he

/-- A normalized tail with exactly k identical positive atoms. -/
def uniform (k : ℕ) (hk : 0 < k) : Tail where
  Index := Fin k
  size _ := 1 / (k : ℝ)
  pos _ := by positivity
  summable := (hasSum_fintype _).summable
  diffuse := 0
  diffuse_nonneg := le_rfl

theorem uniform_data (k : ℕ) (hk : 0 < k) :
    (uniform k hk).mass = 1 ∧
    (uniform k hk).power 2 = 1 / (k : ℝ) ∧
    (uniform k hk).power 3 = (1 / (k : ℝ))^2 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  simp only [uniform, mass, power, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  constructor
  · field_simp
  constructor <;> field_simp

/-- No bound on the allowed number of positive atoms works for all
realizable pairs of second and third moments. -/
theorem arbitrarily_many_atoms (B : ℕ) :
    ∃ x : Tail, x.mass = 1 ∧ ∀ y : Tail, y.mass ≤ 1 →
      y.power 2 = x.power 2 → y.power 3 = x.power 3 →
      Nonempty (y.Index ≃ Fin (B+1)) := by
  obtain ⟨h, h₂, h₃⟩ := uniform_data (B+1) (Nat.succ_pos B)
  exact ⟨_, h, fun _ hm e₂ e₃ =>
    (rigid_count (Nat.succ_pos B) hm (e₂.trans h₂) (e₃.trans h₃)).1⟩

end AtomPerturbations.Tail
