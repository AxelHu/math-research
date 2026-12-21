import GaussianPins.OnePin.Length

/-! The locus of projections containing no nondegenerate interval
is also a Gδ. This is kept separate from zero Lebesgue measure. -/
noncomputable section
namespace OnePin
open MeasureTheory GaussianPins Metric Set

def HasInterval (E : Set ℝ) := ∃ a b : ℝ, a<b ∧ Icc a b ⊆ E
def emptySet (A : Set ℂ) := {v : Circle | ¬HasInterval (shadow A v)}

lemma interval_iff (E : Set ℝ) : HasInterval E ↔ (interior E).Nonempty := by
  constructor
  · rintro ⟨a,b,hab,h⟩
    exact (nonempty_Ioo.mpr hab).mono (interior_maximal (Ioo_subset_Icc_self.trans h) isOpen_Ioo)
  · intro h
    obtain ⟨a,b,hab,hs⟩ := isOpen_interior.exists_Ioo_subset h
    obtain ⟨x,hx,hxb⟩ := exists_between hab
    obtain ⟨y,hy,hyb⟩ := exists_between hxb
    exact ⟨x,y,hy,fun _ hz => interior_subset (hs ⟨hx.trans_le hz.1,hz.2.trans_lt hyb⟩)⟩

lemma interval_locus {A : Set ℂ} (hc : IsCompact A) (E : Set ℝ) :
    IsOpen {v : Circle | ¬ E ⊆ shadow A v} := by
  refine isOpen_iff_forall_mem_open.mpr fun v hv => ?_
  obtain ⟨x,hx,hv'⟩ := Set.not_subset.mp hv
  have he : shadow A v ⊆ {x}ᶜ := fun y hy hy' =>
    hv' ((show y=x from hy') ▸ hy)
  refine ⟨_,?_,shadow_open hc isClosed_singleton.isOpen_compl,he⟩
  exact fun w hw hf => hw (hf hx) (mem_singleton x)

abbrev Endpoints := {q : ℚ × ℚ // q.1<q.2}

theorem empty_gdelta {A : Set ℂ} (hc : IsCompact A) : IsGδ (emptySet A) := by
  let V (q : Endpoints) := {v : Circle | ¬Icc (q.val.1:ℝ) (q.val.2:ℝ) ⊆ shadow A v}
  have he : emptySet A=⋂ q, V q := by
    ext v
    rw [mem_iInter]
    constructor
    · intro h q hi
      exact h ⟨_,_,show (q.val.1:ℝ)<(q.val.2:ℝ) by exact_mod_cast q.2,hi⟩
    intro h
    rintro ⟨a,b,hab,hi⟩
    obtain ⟨x,hx,hxb⟩ := exists_rat_btwn hab
    obtain ⟨y,hy,hyb⟩ := exists_rat_btwn hxb
    let q : Endpoints := ⟨(x,y),by change x<y; exact_mod_cast hy⟩
    exact h q ((Icc_subset_Icc hx.le hyb.le).trans hi)
  rw [he]
  exact IsGδ.iInter fun _ => (interval_locus hc _).isGδ

lemma image_interval {E F : Set ℝ} {r : ℝ} (hr : 0<r) (a : ℝ)
    (h : ∀ x∈E, r*x+a ∈ F) {x y : ℝ} (he : Icc x y ⊆ E) :
    Icc (r*x+a) (r*y+a) ⊆ F := by
  intro t ht
  have hb : (t-a)/r ∈ Icc x y := by
    constructor
    · exact (le_div_iff₀ hr).mpr (by linarith only [ht.1])
    exact (div_le_iff₀ hr).mpr (by linarith only [ht.2])
  simpa only [mul_div_cancel₀ _ hr.ne',sub_add_cancel] using h _ (he hb)

lemma empty_step {m : ℕ} [NeZero m] (S : System m) {v : Circle} (hv : v∈emptySet S.attractor) :
    v*S.unit⁻¹∈emptySet S.attractor := by
  rintro ⟨x,y,hxy,he⟩
  have hr := inv_pos.mpr S.pos
  exact hv ⟨_,_,add_lt_add_left (mul_lt_mul_of_pos_left hxy hr) _,
    image_interval hr _ (one_branch S v 0) he⟩

end OnePin
