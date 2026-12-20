import RealMultipliers.Tangent

/-! Products are indexed by lists in composition order. The empty list acts by
the identity and is excluded from the periodic data. -/
noncomputable section
open Filter Set Topology Function
namespace RealMultipliers

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}

def word (φ : ι → ℂ → ℂ) : List ι → ℂ → ℂ
  | [] => id
  | i :: w => φ i ∘ word φ w

def products (φ : ι → ℂ → ℂ) : Set (ℂ → ℂ) :=
  {f | ∃ w : List ι, w ≠ [] ∧ word φ w = f}

def AllReal (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∀ w : List ι, w ≠ [] → ∀ p ∈ Ω, word φ w p = p → (deriv (word φ w) p).im = 0

/-- The standing assumptions. We allow infinitely many generators until the
assertions concerning uniformity, diameter and the finite number of intervals. -/
structure Family (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop where
  domain : Domain Ω
  letter : ∀ i, Embeds Ω (φ i)
  moves : ∀ p ∈ Ω, ∃ i, φ i p ≠ p

theorem word_append (φ : ι → ℂ → ℂ) (u v : List ι) :
    word φ (u ++ v) = word φ u ∘ word φ v := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, word, word, ih]; rfl

theorem generator_subset : range φ ⊆ products φ := by
  rintro _ ⟨i, rfl⟩
  exact ⟨[i], List.cons_ne_nil _ _, rfl⟩

theorem compose_products {f g : ℂ → ℂ} (hf : f ∈ products φ) (hg : g ∈ products φ) :
    f ∘ g ∈ products φ := by
  obtain ⟨u, hu, rfl⟩ := hf
  obtain ⟨v, _, rfl⟩ := hg
  exact ⟨u ++ v, by simp [hu], word_append φ u v⟩

theorem curve_products (C : InvariantCurve Ω (range φ)) : InvariantCurve Ω (products φ) := by
  obtain ⟨Γ, hn, hsub, hc, hΓ, hm⟩ := C
  have he : ∀ w, MapsTo (word φ w) Γ Γ := by
    intro w
    induction w with
    | nil => exact mapsTo_id _
    | cons i w ih => exact (hm _ (mem_range_self i)).comp ih
  refine ⟨Γ, hn, hsub, hc, hΓ, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact he w

namespace Family
variable (F : Family Ω φ)
include F

theorem maps (w : List ι) : MapsTo (word φ w) Ω Ω := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (F.letter i).maps.comp ih

theorem hol (w : List ι) : AnalyticOnNhd ℂ (word φ w) Ω := by
  induction w with
  | nil => exact analyticOnNhd_id
  | cons i w ih => exact (F.letter i).hol.comp ih (F.maps w)

theorem embeds (w : List ι) (hw : w ≠ []) : Embeds Ω (word φ w) := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons i w ih =>
    by_cases h : w = []
    · subst w
      exact F.letter i
    · exact (F.letter i).comp (ih h)

theorem product {f : ℂ → ℂ} (hf : f ∈ products φ) : Embeds Ω f := by
  obtain ⟨w, hw, rfl⟩ := hf
  exact F.embeds w hw

theorem homothetic_products (C : ConjugateHomothetic Ω (range φ)) :
    ConjugateHomothetic Ω (products φ) := by
  obtain ⟨h, ha, hj, hc⟩ := C
  have he : ∀ w, ∃ c : ℝ, c ≠ 0 ∧ ∃ b : ℂ, ∀ z ∈ Ω, h (word φ w z) = (c : ℂ) * h z + b := by
    intro w
    induction w with
    | nil => exact ⟨1, one_ne_zero, 0, by simp [word]⟩
    | cons i w ih =>
      obtain ⟨c, hc', b, hb⟩ := hc _ (mem_range_self i)
      obtain ⟨u, hu, v, hv⟩ := ih
      refine ⟨c * u, mul_ne_zero hc' hu, (c : ℂ) * v + b, fun z hz => ?_⟩
      rw [word, comp_apply, hb _ (F.maps w hz), hv _ hz, Complex.ofReal_mul]
      ring
  refine ⟨h, ha, hj, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact he w

theorem system (R : AllReal Ω φ) : System Ω (products φ) := by
  refine ⟨F.domain.op, F.domain.conn.isPreconnected, fun hf hg => compose_products hf hg,
    fun hg => (F.product hg).maps, fun hg => (F.product hg).hol,
    fun hg => (F.product hg).inj, fun hg => ?_, ?_, ?_⟩
  · exact fun hz => no_critical F.domain.op (F.product hg).hol (F.product hg).inj hz
  · intro g hg
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp F.domain.bounded
    exact ⟨M, fun z hz => hM _ ((F.product hg).maps hz)⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, he⟩ := (F.embeds w hw).fixed_exists F.domain
    exact ⟨p, hp, he, R w hw p hp he⟩

theorem compact_images : CompactImages Ω (products φ) :=
  fun g hg => ⟨closure (g '' Ω), (F.product hg).compact F.domain,
    (F.product hg).inner, fun _ hz => subset_closure (mem_image_of_mem g hz)⟩

theorem real_iff :
    AllReal Ω φ ↔ InvariantCurve Ω (range φ) ∨ ConjugateHomothetic Ω (range φ) := by
  constructor
  · intro R
    obtain ⟨p, hp⟩ := F.domain.conn.nonempty
    obtain ⟨i, _⟩ := F.moves p hp
    obtain ⟨x, hx, hfix⟩ := (F.letter i).fixed_exists F.domain
    have A := (F.letter i).attracting F.domain hx hfix
    have hreal := R [i] (List.cons_ne_nil _ _) x hx hfix
    have he : ((deriv (φ i) x).re : ℂ) = deriv (φ i) x := ofReal_re_of_im hreal
    have hm : ∃ b ∈ products φ, b x ≠ x := by
      obtain ⟨j, hj⟩ := F.moves x hx
      exact ⟨φ j, generator_subset (mem_range_self _), hj⟩
    have hne : (deriv (φ i) x).re ≠ 0 :=
      fun e => A.ne (he.symm.trans (by simp [e]))
    have hs : ‖(deriv (φ i) x).re‖ < 1 := by rw [← Complex.norm_real, he]; exact A.small
    have hl : ∀ z ∈ Ω, koenigs (φ i) x (φ i z) =
        ((deriv (φ i) x).re : ℂ) * koenigs (φ i) x z :=
      fun z hz => by rw [he, A.intertwines hz]
    obtain hc | hc := A.chart.from_linearization (F.system R) F.compact_images
      hx A.value hm hne hs ⟨φ i, generator_subset (mem_range_self _), hl⟩
    · obtain ⟨h, ha, hj, hq⟩ := hc
      exact Or.inr ⟨h, ha, hj, fun _ hg => hq _ (generator_subset hg)⟩
    · obtain ⟨Γ, hn, hsub, hcl, hΓ, hm'⟩ := hc
      exact Or.inl ⟨Γ, hn, hsub, hcl, hΓ, fun _ hg => hm' _ (generator_subset hg)⟩
  · intro hc w hw p hp hf
    have hmem : word φ w ∈ products φ := ⟨w, hw, rfl⟩
    obtain h | h := hc
    · exact multiplier_of_curve F.domain (F.embeds w hw) (curve_products h) hmem hp hf
    · exact multiplier_of_homothety F.domain (F.embeds w hw)
        (F.homothetic_products h) hmem hp hf

end Family
end RealMultipliers
