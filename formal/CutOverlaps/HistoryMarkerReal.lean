import CutOverlaps.HistoryMarkerSeparate

/-! Actual markers from the original real analytic generators. The
only geometric alternative is a simultaneous projective coordinate. -/

noncomputable section
open Set Filter Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers
open Line
local notation "seg" => Line.segment

variable {A : Type*} {f : A → ℝ → ℝ}
open Pressure Pressure.Interval
open scoped Pointwise

variable (G : Generators A)

def Projective (f : A → ℝ → ℝ) : Prop :=
  ∃ H : ℝ → ℝ, AnalyticOnNhd ℝ H seg ∧ (∀ x ∈ seg, deriv H x ≠ 0) ∧
    ∀ i, ∃ a b c d : ℝ, a*d-b*c ≠ 0 ∧
      ∀ x ∈ seg, c * H x + d ≠ 0 ∧ H (f i x) = (a*H x+b) / (c*H x+d)

theorem projective (h : MarkerChart seg)
    (yes : ∀ i, ProjectiveOn (h.C '' seg) (h.conjugate f i)) : Projective f := by
  refine ⟨h.C,h.analytic,fun _ hx => h.regular hx,?_⟩
  intro i
  obtain ⟨a,b,c,d,nz,rule⟩ := yes i
  refine ⟨a,b,c,d,nz,?_⟩
  intro x hx
  rw [←h.conjugate_apply f i hx]
  exact rule _ (mem_image_of_mem _ hx)

variable [Fintype A] [Nonempty A]

theorem real_markers (an : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (moves : ¬ ∃ x ∈ seg, ∀ i, G.map i x = x)
    (np : ¬ Projective G.map) (i : A) :
    ∃ (z : ℝ) (h : MarkerChart seg), z ∈ seg ∧ G.map i z = z ∧ h.C z = 0 ∧
      (∀ x ∈ seg, h.C (G.map i x) = deriv (G.map i) z * h.C x) ∧
      ∀ d s : ℕ, ∀ᶠ n : ℕ in atTop, Family G h (n+1) s d := by
  have sys := interval G an
  obtain ⟨z,hz,fixed⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (an i).continuousOn zero_le_one (G.mapsTo i)
  obtain ⟨q⟩ := sys.linearizer i hz fixed.eq
  obtain ⟨h,he⟩ := chart q.analytic q.regular
  have center : h.C z = 0 := by rw [he,q.center]
  have rule : ∀ x ∈ seg, h.C (G.map i x) = deriv (G.map i) z * h.C x := by
    rw [he]
    exact q.linearizes
  refine ⟨z,h,hz,fixed.eq,center,rule,?_⟩
  obtain ⟨c,eq⟩ := letters sys
  have hm (j) : MapsTo (c j).C seg seg := by rw [eq]; exact G.mapsTo j
  have no (x) (hx : x ∈ seg) : ∃ j, (c j).C x ≠ x := by
    obtain ⟨j,ne⟩ := not_forall.mp fun all => moves ⟨x,hx,all⟩
    exact ⟨j,by rw [eq]; exact ne⟩
  have lin : ∃ j a, a ≠ 0 ∧ |a| < 1 ∧ ∀ x ∈ seg, h.C ((c j).C x) = a * h.C x :=
    ⟨i,_,abs_pos.mp (sys.slope i z hz).1,(sys.slope i z hz).2,by rw [eq]; exact rule⟩
  have nonproj : ¬ ∀ j, ProjectiveOn (h.C '' seg) (h.conjugate (fun k => (c k).C) j) := by
    rw [show (fun k => (c k).C) = G.map from funext eq]
    exact fun all => np (projective h all)
  intro d s
  filter_upwards [recognize c hm h no lin nonproj d s] with n hn
  obtain ⟨w,_,ind,jets⟩ := hn
  let C := fun j => wordChart h c hm n (w j)
  choose b read using fun j => support G c hm eq h n (w j)
  exact ⟨b,C,read,separate G h C b read ind,ind,jets⟩

end CutOverlaps.History.Markers
