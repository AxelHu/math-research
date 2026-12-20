import DependentRotations.WeakPad

/-!
# A common, fixed-length initial net at every positive tolerance

The maximum number of ratios can be kept fixed as the common block
length increases. The distance need only be continuous in each argument
separately and vanish on the diagonal.
-/

noncomputable section
namespace DependentRotations.Mixing
open Set

variable {K α : Type*} [Group K] [DecidableEq α]
  {H : Subgroup K} {v : α → K} {d : K → K → ℝ} {ε : ℝ}

def InitialNet (H : Subgroup K) (v : α → K) (d : K → K → ℝ)
    (b m : ℕ) (ε : ℝ) : Prop :=
  ∀ g : H, ∃ h : H, d h g < ε ∧ FixedProduct H v b m h.val

theorem FixedProduct.mono {x : K} {b m n : ℕ} (hp : FixedProduct H v b m x)
    (hm : m ≤ n) : FixedProduct H v b n x := by
  obtain ⟨l,hl,hv,he⟩ := hp
  exact ⟨l,hl.trans hm,hv,he⟩

theorem basic_inside (H : Subgroup K) (v : α → K) :
    Submonoid.closure (basicRatios H v) ≤ H.toSubmonoid := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  exact hp.2.2

variable [TopologicalSpace K]

theorem compact_initial_net (hc : IsCompact (H : Set K))
    (hd : (H : Set K) ⊆ closure (Submonoid.closure (basicRatios H v) : Set K))
    (h₁ : ∀ y, Continuous fun x => d x y) (h₂ : ∀ x, Continuous fun y => d x y)
    (h₀ : ∀ x, d x x = 0) (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ b ≥ n, InitialNet H v d b m ε := by
  classical
  have hx (g : H) : ∃ (x : H) (r s : ℕ),
      d x g < ε ∧ ∀ b ≥ s, FixedProduct H v b r x.val := by
    have hg : g.val ∈ {x | d x g < ε} := (h₀ g).trans_lt hε
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (hd g.property) _
      (isOpen_lt (h₁ g) continuous_const) hg
    obtain ⟨r,s,hf⟩ := fixed_eventually hz'
    exact ⟨⟨z,basic_inside H v hz'⟩,r,s,hz,hf⟩
  choose x r s hx using hx
  let V (g : H) := {y : K | d (x g) y < ε}
  have hV : ∀ g, IsOpen (V g) := fun g => isOpen_lt (h₂ (x g)) continuous_const
  have hcov : (H : Set K) ⊆ ⋃ g, V g := by
    intro g hg
    exact mem_iUnion.mpr ⟨⟨g,hg⟩,(hx _).1⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover V hV hcov
  refine ⟨t.sup s + 1,t.sup r,Nat.zero_lt_succ _,?_⟩
  intro b hb g
  obtain ⟨i,hi,hg⟩ := mem_iUnion₂.mp (ht g.property)
  have hbi : s i ≤ b := (Finset.le_sup hi).trans ((Nat.le_succ _).trans hb)
  exact ⟨x i,hg,((hx i).2 b hbi).mono (Finset.le_sup hi)⟩

end DependentRotations.Mixing
