import BooleanThreshold.Barriers

/-! Analytic interfaces stated at the unshifted time s. The available
mass and the disjointness integral are the only inputs on each cube.
The choice of the shift is uniform over the cubes and the initial laws. -/

noncomputable section
namespace BooleanThreshold

open Finset Real Filter
universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {h : ℕ → ℝ}
variable {p α d δ ε η : ℝ} {s₀ : ℕ} {g : ℕ → ℕ → ℝ}

def BalanceInput (h : ℕ → ℝ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], ∃ ν : Weights ι,
    (∀ X, 0 ≤ ν X) ∧ mirror ν = ν ∧ ∀ A, A.Nonempty →
      partialMass ν A = 2*h A.card ∧ loss ν ν A = 2*h A.card

theorem BalanceInput.reference (hb : BalanceInput.{u} h)
    (hm : Monotone h) (h₂ : h 2 = 1) : ReferenceInput.{u} h := by
  intro ι _ _
  obtain ⟨ν,hν,hs,he⟩ := hb ι
  have hf : ∀ A : Finset ι, A.Nonempty → (∃ i, A = {i}) ∨ 2 ≤ partialMass ν A := by
    intro A ha
    have hpos := card_pos.mpr ha
    rcases eq_or_lt_of_le (show 1 ≤ A.card from hpos) with h₁|hk
    · exact Or.inl (card_eq_one.mp h₁.symm)
    · right
      have hh := hm (show 2 ≤ A.card from hk)
      linarith only [hh,h₂,(he A ha).1]
  have hbal : ∀ A : Finset ι, A.Nonempty → loss ν ν A = partialMass ν A :=
    fun A ha => (he A ha).2.trans (he A ha).1.symm
  have hr := Reference.of_symmetric ν hν hs hf hbal
  refine ⟨ν, _, hr, hs, ?_⟩
  intro A ha
  linarith only [(he A ha).1,hr.mass A ha]

/-- One admissible shape after a fixed time. Both of its integral bounds
are independent of the initial law. -/
structure Shape (g : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (α η δ : ℝ) (s₀ : ℕ) : Prop where
  margin : 0 < δ
  singleton : ∀ s ≥ s₀, g s 1 = 0
  cap : ∀ s ≥ s₀, ∀ k ≥ 2, g s k ≤ (1-δ)*α
  upper : ∀ s ≥ s₀, ∀ k ≥ 2, g s k ≤ h k / s
  lower : ∀ s ≥ s₀, ∀ k ≥ 2, (1-η)*min (h k / s) α ≤ g s k

def DisjointInput (g : ℕ → ℕ → ℝ) (s₀ : ℕ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (s : ℕ), s₀ ≤ s →
    ∃ (π : Weights ι) (r : ℝ), (∀ X, 0 ≤ π X) ∧ (∑ X, π X) ≤ 1 ∧
      ∀ A, A.Nonempty → excess π r A = g s A.card ∧
        loss π π A / 2 ≤ g s A.card - g (s+1) A.card

def ShapeInput (h : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∃ (g : ℕ → ℕ → ℝ) (δ : ℝ) (s₀ : ℕ),
    Shape g h α η δ s₀ ∧ DisjointInput.{u} g s₀

theorem DisjointInput.shift (hi : DisjointInput.{u} g s₀) {S : ℕ} (hs : s₀ ≤ S)
    (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ∃ (π : ℕ → Weights ι) (r : ℕ → ℝ), LowerFamily π r (fun n => g (S+n)) := by
  have hx := fun n : ℕ => hi ι (S+n) (by omega)
  choose π r hπ hm hg using hx
  refine ⟨π,r,hπ,hm,fun n A ha => (hg n A ha).1,?_⟩
  intro n A ha
  unfold advance
  rw [(hg n A ha).1, ← Nat.add_assoc]
  linarith only [(hg n A ha).2]

theorem shift_min {x s n : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hn : 0 < n)
    (ha : 0 < α) (hη : 0 < η) (hu : η ≤ 1/2) (he : 2*η ≤ ε)
    (hsize : s/η ≤ n) :
    (1-ε)*min (x/n) α ≤ (1-η)*min (x/(s+n)) α := by
  have hb : 0 ≤ 1-η := by linarith
  have hmin : (1-η)*min (x/n) α ≤ min (x/(s+n)) α := by
    apply le_min
    · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hb).trans
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hn (by positivity : 0 < s+n)).mpr
      have ht : (1-η)*(s+n) ≤ n := by
        nlinarith only [(div_le_iff₀ hη).mp hsize,mul_nonneg hη.le hs]
      nlinarith only [mul_le_mul_of_nonneg_right ht hx]
    · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hb).trans
      nlinarith only [mul_pos hη ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left hmin hb)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [he,sq_nonneg η])
    (le_min (div_nonneg hx hn.le) ha.le)

theorem ShapeInput.soft (hi : ShapeInput.{u} h α)
    (hm : Monotone h) (h₂ : h 2 = 1) (ha : 0 < α) (hd : 0 < d) :
    SoftInput.{u} h α d := by
  intro ε he
  let η := min (1/2) (ε/2)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hu : η ≤ 1/2 := min_le_left _ _
  have ht : 2*η ≤ ε := by linarith only [show η ≤ ε/2 from min_le_right _ _]
  obtain ⟨g,δ,s₀,hg,hπ⟩ := hi η hη hu
  refine ⟨min δ ε, lt_min hg.margin he, min_le_right _ _, ?_⟩
  intro K
  obtain ⟨m,hmax⟩ := exists_nat_gt (h K / d)
  let S := s₀+m+1
  have hs : s₀ ≤ S := by unfold S; omega
  have hpos : 0 < (S:ℝ) := by exact_mod_cast (by unfold S; omega : 0 < S)
  refine ⟨fun n => g (S+n), ?_, hπ.shift hs⟩
  refine ⟨(hg.singleton S hs).le,?_,?_,?_⟩
  · intro k hk hk'
    apply (hg.upper S hs k hk).trans
    apply (div_le_iff₀ hpos).mpr
    have h₁ : (m:ℝ) ≤ S := by exact_mod_cast (by unfold S; omega : m ≤ S)
    linarith only [hm hk'.le,(div_lt_iff₀ hd).mp hmax,mul_le_mul_of_nonneg_right h₁ hd.le]
  · intro k hk _
    apply (hg.cap S hs k hk).trans
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) ha.le
  · filter_upwards [eventually_gt_atTop (0:ℕ),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((S:ℝ)/η)] with n hn hsize
    intro k hk
    have hx : 0 ≤ h k := by linarith only [hm hk,h₂]
    apply le_trans _ (hg.lower (S+n) (by omega) k hk)
    rw [Nat.cast_add]
    exact shift_min hx hpos.le (by exact_mod_cast hn) ha hη hu ht hsize

theorem Profile.joint (ph : Profile h) (h₂ : h 2 = 1)
    (hb : BalanceInput.{u} h) (hi : ShapeInput.{u} h α)
    (hp₀ : 0 < p) (hp : p < 1) (ha : 0 < α) (hd : 0 < d) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (μ : Weights ι),
        Marginals μ p → PairGap μ p d → Tail μ p α δ K → ∀ A, 2 ≤ A.card →
        (1-ε)*min (h A.card / n) α ≤ excess (orbit μ n) p A ∧
        excess (orbit μ n) p A ≤ (1+ε)*min (h A.card / n) α :=
  ph.uniform (hb.reference ph.mono h₂) (hi.soft ph.mono h₂ ha hd) hp₀ hp ha

end BooleanThreshold
