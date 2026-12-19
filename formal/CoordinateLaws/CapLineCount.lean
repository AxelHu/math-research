import CoordinateLaws.ActiveLines

/-! Exact decomposition of the number of changes into leading caps
and proper upper level sets. The full table is counted only once. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical
variable {ι : Type*} [Fintype ι] {c d : ι → ℕ} {k : ℕ}

def leadingCaps (c : ι → ℕ) : Finset ℕ :=
  (levels c).filter (LeadsBelow c)

def properUpper (c : ι → ℕ) : Finset (ι → ℕ) :=
  (pool c).filter fun d => d ≠ c ∧ ∃ q : ℝ, 1 < q ∧ ∀ e, Maximizes q c e ↔ e = d

theorem cap_top (c : ι → ℕ) : cap c (largest c) = c :=
  funext fun i => min_eq_left (le_largest c i)

theorem leading_active (hk : k ∈ leadingCaps c) : cap c k ∈ activeLines c := by
  obtain ⟨hk',a,b,ha,hab,_,h⟩ := mem_filter.mp hk
  obtain ⟨q,haq,hqb⟩ := exists_between hab
  exact mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_image.mpr ⟨k,hk',rfl⟩)),
    q,ha.trans_lt haq,h q haq hqb⟩

theorem upper_active (hd : d ∈ properUpper c) : d ∈ activeLines c := by
  obtain ⟨hpool,_,q,hq,h⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hpool,q,zero_lt_one.trans hq,h⟩

theorem no_upper_cap (hc : ∀ i, 0 < c i) (hk : k ∈ levels c) :
    cap c k ∉ properUpper c := by
  intro h
  obtain ⟨_,hne,q,hq,hm⟩ := mem_filter.mp h
  have he := optimal_prefix hq ((hm _).mpr rfl)
  apply hne
  funext i
  have hi : 0 < cap c k i := lt_min (hc i) (mem_Icc.mp hk).1
  have hi' := congrFun he i
  rw [fullPrefix] at hi'
  split at hi'
  · exact hi'
  exact False.elim (hi.ne' hi')

variable [Nonempty ι]

theorem top_leads (hc : ∀ i, 0 < c i) : largest c ∈ leadingCaps c := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hk : largest c ∈ levels c :=
    mem_Icc.mpr ⟨(hc i).trans_le (le_largest c i), le_rfl⟩
  refine mem_filter.mpr ⟨hk, (leadsBelow_iff hc hk).mpr ?_⟩
  intro j hj hj'
  exact False.elim (hj'.not_ge (mem_Icc.mp hj).2)

theorem active_split (hc : ∀ i, 0 < c i) :
    activeLines c = (leadingCaps c).image (cap c) ∪ properUpper c := by
  ext d
  rw [mem_union]
  constructor
  · intro hd
    obtain ⟨hpool,q,hq,h⟩ := mem_filter.mp hd
    by_cases he : d = c
    · exact Or.inl (mem_image.mpr ⟨largest c, top_leads hc, (cap_top c).trans he.symm⟩)
    rcases lt_trichotomy q 1 with hq' | hq' | hq'
    · obtain ⟨k,hk,rfl⟩ := optimal_cap hq.le hq'.le ((h d).mpr rfl)
      have hu := (unique_cap_iff hc hk hq.le hq').mp h
      exact Or.inl (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,(leadsBelow_iff hc hk).mpr
        (hu.separated (div_pos hq (sub_pos.mpr hq')) (capLog_strict c) hk)⟩,rfl⟩)
    · subst q
      obtain ⟨i⟩ := ‹Nonempty ι›
      have hm : Maximizes 1 c c := by
        refine ⟨⟨fun _ => le_rfl, mass_pos (hc i)⟩, ?_⟩
        intro e hfeas
        exact ((extract hc zero_le_one).1 e hfeas.2 hfeas.1).trans_eq (threshold_one hc).symm
      exact False.elim (he ((h c).mp hm).symm)
    exact Or.inr (mem_filter.mpr ⟨hpool,he,q,hq',h⟩)
  rintro (h | h)
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact leading_active hk
  exact upper_active h

theorem count_caps_upper (hc : ∀ i, 0 < c i) :
    (vertices c).card = (leadingCaps c).card + (properUpper c).card := by
  have hdis : Disjoint ((leadingCaps c).image (cap c)) (properUpper c) := by
    apply disjoint_left.mpr
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
    exact no_upper_cap hc (mem_filter.mp hk).1
  have hinj : Set.InjOn (cap c) (leadingCaps c : Set ℕ) := by
    intro i hi j hj hij
    exact (capLog_strict c).injOn (mem_filter.mp hi).1 (mem_filter.mp hj).1
      (congrArg (fun d => log (mass d)) hij)
  rw [count_active hc, active_split hc, card_union_of_disjoint hdis, card_image_of_injOn hinj]

end CoordinateLaws.Optimal
