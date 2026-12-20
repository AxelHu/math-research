import PlaneGap.Charge

/-! A report is read from the next prefix. It need not determine that prefix.
An initial prefix can already contain nontrivial information. -/

noncomputable section

namespace PlaneGap

open Finset Real

structure Reports (A B C : Type*) where
  history : ℕ → A → B
  value : ℕ → A → C
  refines : ∀ {i j}, i ≤ j → ∀ {x y}, history j x = history j y → history i x = history i y
  readable : ∀ j, ∀ {x y}, history (j+1) x = history (j+1) y → value j x = value j y

namespace Reports

variable {A B C : Type*} (R : Reports A B C)

def frame (j : ℕ) : View A (Option (B × Option C)) where
  obs n x := if n = 0 then none else
    some (R.history j x, if n = 1 then none else some (R.value j x))
  initial _ _ := rfl
  refines := by
    intro n m h x y he
    by_cases h0 : n = 0
    · simp [h0]
    have hm : m ≠ 0 := by omega
    by_cases h1 : n = 1
    · simp only [hm,if_false,Option.some.injEq,Prod.mk.injEq] at he
      simp [h1,he.1]
    have hm' : m ≠ 1 := by omega
    simpa [hm,hm',h0,h1] using he

theorem before (j : ℕ) {x y : A} :
    (R.frame j).obs 1 x = (R.frame j).obs 1 y ↔ R.history j x = R.history j y := by
  simp [frame]

theorem after (j : ℕ) {x y : A} :
    (R.frame j).obs 2 x = (R.frame j).obs 2 y ↔
    R.history j x = R.history j y ∧ R.value j x = R.value j y := by
  simp [frame]

variable [DecidableEq B] [DecidableEq C]

def allowed (T : Finset A) (j : ℕ) (b : B) :=
  (T.filter fun x => R.history j x = b).image (R.value j)

theorem capacity (T : Finset A) (j c : ℕ) (h : ∀ b, (R.allowed T j b).card ≤ c)
    (u : Option (B × Option C)) : ((R.frame j).children T 1 u).card ≤ c := by
  by_cases he : ((R.frame j).localSet T 1 u) = ∅
  · simp [View.children,he]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr he
  have hua := (mem_filter.mp ha).2
  let f (v : C) := some (R.history j a,some v)
  have hs : (R.frame j).children T 1 u ⊆ (R.allowed T j (R.history j a)).image f := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨ht,hu⟩ := mem_filter.mp hx
    have hx' := (R.before j).mp (hu.trans hua.symm)
    refine mem_image.mpr ⟨R.value j x,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨ht,hx'⟩,rfl⟩,?_⟩
    simp [frame,hx',f]
  exact (card_le_card hs).trans (card_image_le.trans (h _))

variable [Fintype A]

theorem earlier (T : Finset A) {i j : ℕ} (h : i < j) (b : B) :
    R.allowed ((R.frame j).cover T 1) i b ⊆ R.allowed T i b := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hc,hb⟩ := mem_filter.mp hx
  obtain ⟨y,hy,he⟩ := ((R.frame j).mem_cover T 1 x).mp hc
  have hxy := (R.before j).mp he
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,(R.refines h.le hxy).trans hb⟩,
    R.readable i (R.refines h hxy)⟩

def info (P : Law A) (j : ℕ) (x : A) : ℝ :=
  P.info (R.frame j) 2 x - P.info (R.frame j) 1 x

theorem cumulative_reads (P : Law A) (j : ℕ) :
    (R.frame j).reads 1 (fun x => ∑ i ∈ range j, R.info P i x) := by
  intro x y h
  apply sum_congr rfl
  intro i hi
  have hij := mem_range.mp hi
  have hxy := (R.before j).mp h
  have h1 := (R.before i).mpr (R.refines hij.le hxy)
  have h2 := (R.after i).mpr ⟨R.refines hij.le hxy,R.readable i (R.refines hij hxy)⟩
  simp only [info,Law.info,h1,h2]

end Reports

end PlaneGap
