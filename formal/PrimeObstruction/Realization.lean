import PrimeObstruction.Scale

noncomputable section
namespace PrimeObstruction.Series.Word

open Finset Integral
variable {ι : Type*}

variable [Fintype ι]

section Ordered

variable [LinearOrder ι] {F : Coeff ι} {c : ℕ}

lemma finite_words (n : ℕ) :
    ∃ S : Finset (List ι), ∀ z : List ι, z.length = n → z ∈ S := by
  induction n with
  | zero =>
    refine ⟨{[]}, fun z hz => ?_⟩
    exact Finset.mem_singleton.mpr (List.length_eq_zero_iff.mp hz)
  | succ n ih =>
    obtain ⟨S,h⟩ := ih
    refine ⟨(univ ×ˢ S).image fun p : ι × List ι => p.1::p.2, ?_⟩
    intro z hz
    cases z with
    | nil => simp at hz
    | cons x z =>
      exact mem_image.mpr ⟨(x,z), mem_product.mpr ⟨mem_univ _, h z (by simpa using hz)⟩, rfl⟩

/-- A correction may introduce a new error later in the same degree.
    The induction set therefore contains all places still available,
    not just the currently nonzero coefficients. -/
lemma correct_degree (hF : Character c F) (n : ℕ) (hn : 0 < n) (hc : n ≤ c)
    (S : Finset (List ι))
    (hup : ∀ u ∈ S, ∀ z : List ι, z.length = n → u < z → z ∈ S)
    (w : Signed ι)
    (hl : ∀ z : List ι, z.length < n → F (delta z) = series w (delta z))
    (hs : ∀ z : List ι, z.length = n → F (delta z) ≠ series w (delta z) → z ∈ S) :
    ∃ t : Signed ι, ∀ z : List ι, z.length ≤ n → F (delta z) = series t (delta z) := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    let A := S.filter (fun z => z.length = n ∧ F (delta z) ≠ series w (delta z))
    by_cases h : A.Nonempty
    · let u := A.min' h
      have hm : u ∈ A := min'_mem _ h
      obtain ⟨hu,he,hne⟩ := mem_filter.mp hm
      have minErr (z : List ι) (hz : z.length = n)
          (e : F (delta z) ≠ series w (delta z)) : u ≤ z :=
        min'_le A _ (mem_filter.mpr ⟨hs z hz e,hz,e⟩)
      have hl' (L : Tests ι) (hL : L.length < u.length) : F L = series w L := by
        apply expand_agree hF (series_character c w) (k := L.length) (by omega) _ L rfl
        intro y hy
        exact hl y (by omega)
      obtain ⟨t,ht,ht'⟩ := repair hF w (u := u) (List.ne_nil_of_length_pos (by omega))
        (by omega) hl' (fun z hz lt => by
          by_contra ne
          exact lt.not_ge (minErr z (hz.trans he) ne)) hne
      let T := S.filter fun z => u < z
      have htS : T ⊂ S := by
        refine ⟨filter_subset _ _, fun hs' => ?_⟩
        exact lt_irrefl _ (mem_filter.mp (hs' hu)).2
      have hup' : ∀ y ∈ T, ∀ z : List ι, z.length = n → y < z → z ∈ T := by
        intro y hy z hz lt
        obtain ⟨hy',hyu⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hup _ hy' z hz lt, hyu.trans lt⟩
      apply ih T htS hup' t (fun z hz => ht z (by omega))
      intro z hz ne
      have hlt : u < z := lt_of_not_ge fun le => ne (ht' z (hz.trans he.symm) le)
      exact mem_filter.mpr ⟨hup u hu z hz hlt,hlt⟩
    · refine ⟨w, fun z hz => ?_⟩
      rcases hz.eq_or_lt with e | lt
      · by_contra ne
        exact h ⟨z, mem_filter.mpr ⟨hs z e ne,e,ne⟩⟩
      · exact hl z lt

theorem by_degree (hF : Character c F) (n : ℕ) (hc : n ≤ c) :
    ∃ t : Signed ι, ∀ z : List ι, z.length ≤ n → F (delta z) = series t (delta z) := by
  induction n with
  | zero =>
    refine ⟨[], fun z hz => ?_⟩
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    rw [e, delta_nil, hF.unit, series_nil]
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    obtain ⟨S,hS⟩ := finite_words (ι := ι) (n+1)
    exact correct_degree hF _ (by omega) hc S (fun _ _ z hz _ => hS z hz)
      w (fun z hz => hw z (by omega)) (fun z hz _ => hS z hz)

end Ordered

/-- Every integral character through degree c is represented by one finite signed word. -/
theorem realization {F : Coeff ι} {c : ℕ} (hF : Character c F) :
    ∃ w : Signed ι, ∀ L : Tests ι, L.length ≤ c → coefficient L w = F L := by
  letI := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨w,hw⟩ := by_degree hF c le_rfl
  refine ⟨w, fun L hL => ?_⟩
  exact (expand_agree hF (series_character c w) hL (fun z hz => hw z (hz.trans_le hL)) L rfl).symm

end PrimeObstruction.Series.Word
