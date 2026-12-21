import GaussianPins.OnePin.Stages

/-! One countable intersection for every alphabet, stage, cardinality
and both kinds of projection transitions. -/
noncomputable section
namespace OnePin
open GaussianPins GaussianPins.Thin ExactPins MeasureTheory Measure Set

lemma combine {A B : Set Circle} (ha : IsGδ A ∧ Dense A) (hb : IsGδ B ∧ Dense B) :
    IsGδ (A∩B) ∧ Dense (A∩B) :=
  ⟨ha.1.inter hb.1,Dense.inter_of_Gδ ha.1 hb.1 ha.2 hb.2⟩

lemma good_or {A : Set Circle} {P : Prop} (h : (IsGδ A ∧ Dense A) ∨ P) :
    IsGδ {v | P ∨ v∈A} ∧ Dense {v | P ∨ v∈A} := by
  by_cases hp : P
  · simpa only [hp,true_or,setOf_true] using
      (show IsGδ (univ : Set Circle) ∧ Dense (univ : Set Circle) from
        ⟨isOpen_univ.isGδ,dense_univ⟩)
  simpa only [hp,false_or,setOf_mem_eq] using h.resolve_right hp

instance : Countable Family := by
  have hi : Function.Injective Family.p := by
    rintro ⟨p,hp⟩ ⟨q,hq⟩ h
    change p=q at h
    subst q
    rfl
  exact hi.countable

def good (A : Set ℂ) : Set Circle :=
  {v | FullLength A ∨ v∈zeroSet A} ∩ {v | FullInterval A ∨ v∈emptySet A}

theorem all_stages (f : Family) (j : ℕ) :
    IsGδ (good (f.sys j).attractor) ∧ Dense (good (f.sys j).attractor) := by
  have hu := (f.sys j).rotation_dense f.p.rot
  exact combine (good_or (length_dichotomy _ hu)) (good_or (interval_dichotomy _ hu))

def directions : Set Circle :=
  common ∩ ⋂ k : Family × ℕ, good (k.1.sys k.2).attractor

theorem residual : IsGδ directions ∧ Dense directions := by
  have hg (k : Family × ℕ) := (all_stages k.1 k.2).1
  have hd (k : Family × ℕ) := (all_stages k.1 k.2).2
  exact combine common_residual ⟨IsGδ.iInter hg,dense_iInter_of_Gδ hg hd⟩

lemma respects {v : Circle} (h : v∈directions) (f : Family) (j : ℕ) :
    v∈good (f.sys j).attractor := mem_iInter.mp h.2 (f,j)

lemma transition {P : ℕ → Prop} {n : ℕ} (h : ¬P 0) (he : P n) :
    ∃ j<n, ¬P j ∧ P (j+1) := by
  induction n with
  | zero => exact (h he).elim
  | succ n ih =>
    by_cases hn : P n
    · obtain ⟨j,hj,h₀,h₁⟩ := ih hn
      exact ⟨j,Nat.lt_succ_of_lt hj,h₀,h₁⟩
    exact ⟨n,Nat.lt_succ_self n,hn,he⟩

end OnePin
