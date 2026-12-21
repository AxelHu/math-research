import TerminalDensity.Bridge
import TerminalDensity.Charge

/-! A single compact set records the entire gap sum. Its indicator
integrates to the length of the support plus min(l,r-l) on each
gap (l,r). This avoids an enumeration of the complementary intervals. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks
variable (s : Ranks)

def centres : Set ℝ := insert 0 (used s.m ∩ Icc 0 s.b)

theorem compact_centres : IsCompact s.centres :=
  IsCompact.insert (isCompact_Icc.inter_left (closed_used _)) 0

theorem in_centres : s.centres ⊆ Icc 0 s.b := by
  intro t ht
  rcases ht with he | h
  · exact (show t = 0 from he).symm ▸ ⟨le_rfl, s.pos.le⟩
  · exact h.2

theorem last : s.b ∈ s.centres := Or.inr ⟨s.live, s.pos.le, le_rfl⟩

def spread : Set ℝ :=
  Prod.snd '' ((s.centres ×ˢ Icc (0 : ℝ) s.b) ∩
               {z : ℝ × ℝ | z.1 ≤ z.2 ∧ z.2 ≤ 2*z.1})

theorem spread_compact : IsCompact s.spread := by
  have hc := (s.compact_centres.prod (isCompact_Icc (a := (0 : ℝ)) (b := s.b)))
  exact (hc.inter_right ((isClosed_le continuous_fst continuous_snd).inter
    (isClosed_le continuous_snd (continuous_const.mul continuous_fst)))).image continuous_snd

def covered : ℝ → ℝ := s.spread.indicator (fun _ => (1 : ℝ))

theorem covered_profile : Profile s.covered := by
  refine ⟨measurable_const.indicator s.spread_compact.isClosed.measurableSet, ?_, ?_⟩
  · intro u
    by_cases h : u ∈ s.spread <;> simp [covered, h]
  · intro u
    by_cases h : u ∈ s.spread <;> simp [covered, h]

theorem centre_full {t : ℝ} (ht : t ∈ s.centres) : s.covered t = 1 := by
  have hn := s.in_centres ht
  have hm : t ∈ s.spread :=
    ⟨(t,t), ⟨⟨ht, hn⟩, le_rfl, show t ≤ 2*t by linarith [hn.1]⟩, rfl⟩
  exact indicator_of_mem hm _

theorem covered_dom : ∀ᵐ x : ℝ, x ∈ Ioo 0 s.b → s.m x ≤ s.covered x := by
  filter_upwards [s.activity.used_ae] with x hx
  intro hx'
  rcases lt_or_ge 0 (s.m x) with hp | hp
  · rw [s.centre_full (Or.inr ⟨hx hx'.1 hp, hx'.1.le, hx'.2.le⟩)]
    exact s.activity.top x
  · exact hp.trans (s.covered_profile.nn _)

theorem credit_nn : 0 ≤ prim s.covered s.b - prim s.m s.b := by
  have he := diff_le s.activity s.covered_profile s.pos.le s.covered_dom
  rw [prim_zero, prim_zero, sub_zero, sub_zero] at he
  exact sub_nonneg.mpr he

namespace Gap
variable {s : Ranks} {l r : ℝ} (g : s.Gap l r)
include g

theorem start_mem : l ∈ s.centres := by
  rcases g.left with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, g.ln, g.lt.le.trans g.rb⟩

theorem on_front {x : ℝ} (hx : x ∈ Ioo l (min (2*l) r)) : s.covered x = 1 := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx.2
  have h : x ∈ s.spread := ⟨(l,x), ⟨⟨g.start_mem, g.ln.trans hx.1.le,
    h₂.le.trans g.rb⟩, hx.1.le, h₁.le⟩, rfl⟩
  exact indicator_of_mem h _

theorem on_back {x : ℝ} (hx : x ∈ Ioo (min (2*l) r) r) : s.covered x = 0 := by
  have hh : 2*l < x := (min_lt_iff.mp hx.1).resolve_right hx.2.not_gt
  apply indicator_of_notMem
  rintro ⟨⟨u,v⟩, ⟨⟨hu, _⟩, h₁, h₂⟩, rfl⟩
  have hl : l < u := by
    change v ≤ 2*u at h₂
    linarith
  rcases hu with h | h
  · exact (g.ln.trans_lt hl).ne (Eq.symm h)
  · exact g.hole u ⟨hl, h₁.trans_lt hx.2⟩ h.1

theorem coverage :
    prim s.covered r - prim s.covered l = min l (r-l) := by
  have h1 := flat (c := 1) s.covered_profile
    (le_min (by linarith [g.ln] : l ≤ 2*l) g.lt.le)
    (Eventually.of_forall fun _ h => g.on_front h)
  have h2 := flat (c := 0) s.covered_profile (min_le_right (2*l) r)
    (Eventually.of_forall fun _ h => g.on_back h)
  rcases le_total (2*l) r with h | h
  · rw [min_eq_left (by linarith : l ≤ r-l)]
    rw [min_eq_left h] at h1 h2
    linarith
  · rw [min_eq_right (by linarith : r-l ≤ l)]
    rw [min_eq_right h] at h1
    linarith

theorem m_flat : prim s.m r = prim s.m l := by
  have h := flat s.activity g.lt.le g.quiet
  linarith

theorem extra_flat : prim s.extra r = prim s.extra l := by
  have h := flat (c := 0) s.extra_profile g.lt.le
    (g.quiet.mono (fun _ hx hx' => s.extra_zero (hx hx')))
  linarith

end Gap
end TerminalDensity.Ranks
