import BooleanThreshold.Universal

/-! The lower comparison needs only one family of measures. The sharp
clock and the initial tail bound give the full upper estimate directly,
without any upper comparison measure. -/

noncomputable section
namespace BooleanThreshold

open Finset Real Filter
universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {μ ν : Weights ι} {p q t α δ ε d : ℝ} {K N : ℕ} {h : ℕ → ℝ}

def PairGap (μ : Weights ι) (p d : ℝ) : Prop :=
  ∀ i j, i ≠ j → d ≤ excess μ p {i,j}

def Tail (μ : Weights ι) (p α δ : ℝ) (K : ℕ) : Prop :=
  ∀ A, A.Nonempty → K ≤ A.card →
    (1-δ)*α ≤ excess μ p A ∧ excess μ p A ≤ (1+δ)*α

theorem PairGap.block (hμ : Marginals μ p) (hd : PairGap μ p d)
    (A : Finset ι) (ha : 2 ≤ A.card) : d ≤ excess μ p A := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp ha
  have hs : ({i,j} : Finset ι) ⊆ A :=
    insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩
  exact (hd i j hne).trans (excess_mono hμ.nonneg p hs)

theorem Tail.ceiling (hμ : Marginals μ p) (ht : Tail μ p α δ K)
    (ha : 0 < α) (hd : 0 < δ) (n : ℕ) (hn : (K:ℝ)/α ≤ n)
    (A : Finset ι) (hA : A.Nonempty) :
    excess (orbit μ n) p A ≤ (1+δ)*α := by
  rcases le_or_gt K A.card with hk|hk
  · exact (hμ.antitone A (Nat.zero_le n)).trans (ht A hA hk).2
  have h₁ := (div_le_iff₀ ha).mp hn
  have h₂ : (A.card:ℝ) ≤ (K:ℝ) := by exact_mod_cast hk.le
  apply (hμ.crude n hA).trans
  apply le_trans _ (show α ≤ (1+δ)*α by nlinarith only [mul_pos hd ha])
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr
  linarith only [h₁,h₂,ha]

theorem Start.upper (st : Start h p t N) (hp : p < 1)
    (ha : 0 < α) (hd : 0 < δ) (he : δ ≤ ε) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (μ ν : Weights ι) {q : ℝ}, Marginals μ p → Represents ν q h → Tail μ p α δ K →
        ∀ A, A.Nonempty → excess (orbit μ n) p A ≤ (1+ε)*min (h A.card / n) α := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2*N+2), hl.eventually_ge_atTop (N+log 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((K:ℝ)/α)] with n hn hlog hK
  intro ι _ _ μ ν q hμ hν ht A hA
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnonneg : 0 ≤ h A.card := by
    rw [← hν.realization A hA]
    rcases hν.floor A hA with ⟨i,rfl⟩|hx
    · exact (hν.base i).ge
    · exact zero_le_one.trans hx
  have hscale : 1 ≤ 1+ε := by linarith only [hd,he]
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hscale)]
  apply le_min
  · apply (st.bound hp hμ hν n hn A hA).trans
    apply le_trans _ (le_mul_of_one_le_left (div_nonneg hnonneg hn'.le) hscale)
    apply div_le_div_of_nonneg_left hnonneg hn'
    linarith only [hlog]
  · exact (ht.ceiling hμ ha hd n hK A hA).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right he _) ha.le)

structure LowerProfile (g : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (α d ε δ : ℝ) (K : ℕ) : Prop where
  singleton : g 0 1 ≤ 0
  small : ∀ k, 2 ≤ k → k < K → g 0 k ≤ d
  tail : ∀ k, 2 ≤ k → K ≤ k → g 0 k ≤ (1-δ)*α
  final : ∀ᶠ n : ℕ in atTop, ∀ k ≥ 2, (1-ε)*min (h k / n) α ≤ g n k

structure LowerFamily (π : ℕ → Weights ι) (r : ℕ → ℝ) (g : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ n X, 0 ≤ π n X
  subprob : ∀ n, ∑ X, π n X ≤ 1
  profile : ∀ n A, A.Nonempty → excess (π n) (r n) A = g n A.card
  step : ∀ n A, A.Nonempty → g (n+1) A.card ≤ advance (π n) (r n) A

variable {g : ℕ → ℕ → ℝ} {π : ℕ → Weights ι} {r : ℕ → ℝ}

theorem LowerProfile.initial (hg : LowerProfile g h α d ε δ K) (hμ : Marginals μ p)
    (hd : PairGap μ p d) (ht : Tail μ p α δ K) (A : Finset ι) (ha : A.Nonempty) :
    g 0 A.card ≤ excess μ p A := by
  rcases eq_or_lt_of_le (show 1 ≤ A.card from card_pos.mpr ha) with he|hk
  · obtain ⟨i,rfl⟩ := card_eq_one.mp he.symm
    rw [card_singleton, hμ.zero_singleton]
    exact hg.singleton
  rcases le_or_gt K A.card with h₁|h₁
  · exact (hg.tail _ hk h₁).trans (ht A ha h₁).1
  · exact (hg.small _ hk h₁).trans (hd.block hμ A hk)

theorem LowerFamily.induction (hπ : LowerFamily π r g) (hμ : Marginals μ p)
    (h₀ : ∀ A, A.Nonempty → g 0 A.card ≤ excess μ p A) (n : ℕ) :
    ∀ A, A.Nonempty → g n A.card ≤ excess (orbit μ n) p A := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    intro A ha
    rw [hμ.step]
    apply (hπ.step n A ha).trans
    have hu := hμ.iterate n
    apply comparison (hπ.nonneg n) hu.nonneg (hπ.subprob n) hu.mass.le ha
    intro B _ hb
    rw [hπ.profile n B hb]
    exact ih B hb

/-- The analytic input used by the lower estimate, independently of the
initial law. The relative tail tolerance is chosen before the cutoff. -/
def SoftInput (h : ℕ → ℝ) (α d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ K : ℕ, ∃ g : ℕ → ℕ → ℝ,
    LowerProfile g h α d ε δ K ∧ ∀ (ι : Type u) [Fintype ι] [DecidableEq ι],
      ∃ (π : ℕ → Weights ι) (r : ℕ → ℝ), LowerFamily π r g

def ReferenceInput (h : ℕ → ℝ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], ∃ (ν : Weights ι) (q : ℝ), Represents ν q h

theorem Profile.uniform (ph : Profile h) (hr : ReferenceInput.{u} h)
    (hs : SoftInput.{u} h α d) (hp₀ : 0 < p) (hp : p < 1) (ha : 0 < α) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (μ : Weights ι),
        Marginals μ p → PairGap μ p d → Tail μ p α δ K → ∀ A, 2 ≤ A.card →
        (1-ε)*min (h A.card / n) α ≤ excess (orbit μ n) p A ∧
        excess (orbit μ n) p A ≤ (1+ε)*min (h A.card / n) α := by
  intro ε he
  obtain ⟨t,N,st⟩ := ph.start hp₀
  obtain ⟨δ,hd,hde,hg⟩ := hs ε he
  refine ⟨δ, hd, ?_⟩
  intro K
  obtain ⟨g,hg,hreal⟩ := hg K
  filter_upwards [hg.final, st.upper hp ha hd hde K] with n hlo hhi
  intro ι _ _ μ hμ hsep ht A hk
  have hA := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨ν,q,hν⟩ := hr ι
  obtain ⟨π,r,hπ⟩ := hreal ι
  exact ⟨(hlo _ hk).trans (hπ.induction hμ (hg.initial hμ hsep ht) n A hA),
    hhi μ ν hμ hν ht A hA⟩

end BooleanThreshold
