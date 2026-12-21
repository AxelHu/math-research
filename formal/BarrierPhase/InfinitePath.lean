import BarrierPhase.Arrival

/-!
# From arbitrary heights to an infinite alive ray

The argument only uses finite branching. It is pathwise and does
not discard any exceptional trees.
-/

namespace BarrierPhase.Family

open Set

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)

def state (δ : ℝ) (s : Tree Ω ι × ℝ) (i : ι) : Tree Ω ι × ℝ :=
  (subtree s.1 i,s.2 + F.d (s.1 []) i - δ)

def path (δ : ℝ) (t : Tree Ω ι) (y : ℝ) (a : ℕ → ι) : ℕ → Tree Ω ι × ℝ
  | 0 => (t,y)
  | n+1 => F.state δ (path δ t y a n) (a n)

def rays (δ y : ℝ) : Set (Tree Ω ι) :=
  {t | ∃ a : ℕ → ι, ∀ n : ℕ, (F.path δ t y a n).2 ≤ 0 ∧
    F.a ((F.path δ t y a n).1 []) (a n) = 1}

theorem reach_antitone (δ y : ℝ) : Antitone (fun n ↦ F.reach δ n y) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing y with
  | zero =>
    intro t ht
    exact (F.reach_zero δ y t).mpr ((F.reach_succ δ y t 0).mp ht).1
  | succ n ih =>
    intro t ht
    obtain ⟨hy,i,hi,hsub⟩ := (F.reach_succ δ y t (n+1)).mp ht
    exact (F.reach_succ δ y t n).mpr ⟨hy,i,hi,ih _ hsub⟩

private def tall (δ : ℝ) (s : Tree Ω ι × ℝ) := ∀ n, s.1 ∈ F.reach δ n s.2

private theorem tall_child (δ : ℝ) (s : Tree Ω ι × ℝ) (h : F.tall δ s) :
    ∃ i, F.a (s.1 []) i = 1 ∧ F.tall δ (F.state δ s i) := by
  by_contra hn
  have bad (i : ι) : ∃ n, F.a (s.1 []) i = 1 →
      (F.state δ s i).1 ∉ F.reach δ n (F.state δ s i).2 := by
    by_cases hi : F.a (s.1 []) i = 1
    · have hm : ¬ F.tall δ (F.state δ s i) := fun ht ↦ hn ⟨i,hi,ht⟩
      obtain ⟨n,h'⟩ := not_forall.mp hm
      exact ⟨n,fun _ ↦ h'⟩
    · exact ⟨0,fun ha ↦ False.elim (hi ha)⟩
  choose N hN using bad
  let M := Finset.univ.sup N
  obtain ⟨_,i,hi,ht⟩ := (F.reach_succ δ s.2 s.1 M).mp (h (M+1))
  have hle : N i ≤ M := Finset.le_sup (f := N) (Finset.mem_univ i)
  exact hN i hi ((F.reach_antitone δ _ hle) ht)

private theorem tall_ray (δ y : ℝ) {t : Tree Ω ι} (h : F.tall δ (t,y)) :
    t ∈ F.rays δ y := by
  let S := {s // F.tall δ s}
  have hex (s : S) := F.tall_child δ s.val s.property
  let child (s : S) := Classical.choose (hex s)
  let advance (s : S) : S :=
    ⟨F.state δ s.val (child s),(Classical.choose_spec (hex s)).2⟩
  let v (n : ℕ) : S := advance^[n] ⟨(t,y),h⟩
  let a (n : ℕ) := child (v n)
  have hp (n : ℕ) : F.path δ t y a n = (v n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [path,ih]
      rw [show v (n+1) = advance (v n) by exact Function.iterate_succ_apply' _ _ _]
  refine ⟨a,fun n ↦ ?_⟩
  rw [hp]
  exact ⟨(F.reach_zero δ _ _).mp ((v n).property 0),
    (Classical.choose_spec (hex (v n))).1⟩

theorem rays_eq (δ y : ℝ) : F.rays δ y = ⋂ n, F.reach δ n y := by
  ext t
  rw [mem_iInter]
  refine ⟨?_,fun h ↦ F.tall_ray δ y h⟩
  rintro ⟨a,ha⟩ n
  have hr (k : ℕ) : (F.path δ t y a k).1 ∈ F.reach δ n (F.path δ t y a k).2 := by
    induction n generalizing k with
    | zero => exact (F.reach_zero δ _ _).mpr (ha k).1
    | succ n ih =>
      apply (F.reach_succ δ _ _ n).mpr
      exact ⟨(ha k).1,a k,(ha k).2,ih (k+1)⟩
  exact hr 0

end

end BarrierPhase.Family
