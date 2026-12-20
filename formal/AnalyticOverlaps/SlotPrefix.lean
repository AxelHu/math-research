import AnalyticOverlaps.SlotPrior

/-! Reveal the exact target prefix in the entropy chain rule. Each new
slot gets its own comparison, with no charge for the preceding true slots. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {A G C Y Z : Type*} {k : ℕ}

/-- All public data, the observation, and exactly the targets before time n. -/
def view (c : A → C) (z : Sample A G k → Z) (n : ℕ) (x : Sample A G k) :=
  ((report c x, z x), fun i : Fin k => if i.val < n then some (x.1 i) else none)

lemma view_eq (c : A → C) (z : Sample A G k → Z) (n : ℕ) (x y : Sample A G k) :
    view c z n y = view c z n x ↔
      (report c y = report c x ∧ z y = z x) ∧
        ∀ i : Fin k, i.val < n → y.1 i = x.1 i := by
  simp only [view, Prod.mk.injEq, funext_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  by_cases hi : i.val < n <;> simp [hi]

lemma view_step (c : A → C) (z : Sample A G k → Z) (i : Fin k) (x y : Sample A G k) :
    (view c z i.val y, target i y) = (view c z i.val x, target i x) ↔
       view c z (i.val+1) y = view c z (i.val+1) x := by
  rw [Prod.mk.injEq, view_eq, view_eq]
  constructor
  · rintro ⟨⟨hp, h⟩, hi⟩
    refine ⟨hp, fun j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with he | he
    · rw [Fin.ext he]
      exact hi
    exact h j he
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp, fun j hj => h j (Nat.lt_succ_of_lt hj)⟩, h i i.val.lt_succ_self⟩

lemma view_full (c : A → C) (z : Sample A G k → Z) (x y : Sample A G k) :
    view c z k y = view c z k x ↔ y = x := by
  rw [view_eq]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩
    have hg := congrArg Prod.snd hp
    exact Prod.ext (funext fun i => h i i.isLt) hg
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩

lemma view_coarse (c : A → C) (z : Sample A G k → Z) (i : Fin k)
    (x y : Sample A G k) (h : view c z i.val y = view c z i.val x) :
    c (target i y) = c (target i x) :=
  congrFun (congrArg Prod.fst ((view_eq c z i.val x y).mp h).1.1) i

/-- A competing target list can use arbitrary later targets. Only the
current refined class must differ. The guards and exact past agree. -/
def Collision (c : A → C) (b : A → Y) (z : Sample A G k → Z)
    (r : Row A k) (i : Fin k) (g : G) : Prop :=
  ∃ s : Row A k, (∀ j, c (s j) = c (r j)) ∧ z (s,g) = z (r,g) ∧
    (∀ j : Fin k, j < i → s j = r j) ∧ b (s i) ≠ b (r i)

lemma collision_iff (c : A → C) (b : A → Y) (z : Sample A G k → Z)
    (i : Fin k) (r : Row A k) (g : G) :
    Ambiguous (b ∘ target i) (view c z i.val) (r,g) ↔ Collision c b z r i g := by
  constructor
  · rintro ⟨⟨s,h⟩, he, hb⟩
    obtain ⟨⟨hf, hz⟩, hp⟩ := (view_eq c z _ _ _).mp he
    have hg : h = g := congrArg Prod.snd hf
    subst h
    exact ⟨s, congrFun (congrArg Prod.fst hf), hz, hp, hb⟩
  · rintro ⟨s, hc, hz, hp, hb⟩
    exact ⟨(s,g), (view_eq c z _ _ _).mpr ⟨⟨Prod.ext (funext hc) rfl, hz⟩, hp⟩, hb⟩

variable [Fintype A] [Fintype G]

lemma view_chain (w : Sample A G k → ℝ) (c : A → C) (z : Sample A G k → Z)
    (x : Sample A G k) :
    ∑ i : Fin k, surprise w (target i) (view c z i.val) x =
      log (mass w (fun y => (report c y, z y)) x) - log (w x) := by
  let t := fun n => log (mass w (view c z n) x)
  have hempty : mass w (view c z 0) x = mass w (fun y => (report c y, z y)) x :=
    mass_congr (fun y => by simp only [view_eq, Prod.mk.injEq, Nat.not_lt_zero,
      false_implies, implies_true, and_true])
  have hfull : mass w (view c z k) x = w x := by
    have he : cell (view c z k) x = {x} := by ext y; simp [view_full]
    rw [mass, he, sum_singleton]
  calc
    _ = ∑ i : Fin k, (t i.val - t (i.val+1)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold surprise
      rw [mass_congr (w := w) (view_step c z i x)]
    _ = t 0 - t k := by
      rw [Fin.sum_univ_eq_sum_range (fun n => t n - t (n+1)), sum_range_sub']
    _ = _ := by simp only [t, hempty, hfull]

/-- Information in the refined class less the price of ambiguity. -/
def credit (p : A → ℝ) (b : A → Y) (c : A → C) (z : Sample A G k → Z)
    (M : ℝ) (i : Fin k) (x : Sample A G k) : ℝ :=
  surprise p b c (x.1 i) - hit (Collision c b z x.1 i x.2) * log M

variable {p : A → ℝ} {q : G → ℝ} {M : ℝ}

lemma credit_identity (hp : ∀ a, 0 < p a) (hq : ∀ g, 0 < q g) (hM : 0 < M)
    (b : A → Y) (c : A → C) (z : Sample A G k → Z) (x : Sample A G k) :
    ∑ i : Fin k, (surprise (law p q k) (target i) (view c z i.val) x +
      log (code p (target i) b c (view c z i.val) M x)) =
      (∑ i, credit p b c z M i x) - surprise (law p q k) z (report c) x := by
  have h (i : Fin k) :
      log (code p (target i) b c (view c z i.val) M x) =
      (log (p (x.1 i)) - log (mass p c (x.1 i))) + credit p b c z M i x := by
    rw [code_log hp _ _ _ _ hM, credit,
      propext (collision_iff c b z i x.1 x.2)]
    unfold target
    ring
  simp only [h, sum_add_distrib, view_chain, ← log_prior hp hq c x]
  unfold surprise
  ring

theorem total_credit (hp : ∀ a, 0 < p a) (hq : ∀ g, 0 < q g)
    (hM : 0 < M) (hcard : (Fintype.card A : ℝ) ≤ M)
    (b : A → Y) (c : A → C) (z : Sample A G k → Z) :
    ∑ i, ∑ x, law p q k x * credit p b c z M i x ≤
      ∑ x, law p q k x * surprise (law p q k) z (report c) x := by
  rw [sum_comm, ← sub_nonpos, ← sum_sub_distrib]
  simp_rw [← mul_sum, ← mul_sub, ← credit_identity hp hq hM, mul_sum]
  rw [sum_comm]
  refine sum_nonpos fun i _ => ?_
  exact decoder_log (law_pos hp hq k)
    (decoder_code hp (target i) b c (view c z i.val) (view_coarse c z i) hM hcard)

end AnalyticOverlaps.Slot
