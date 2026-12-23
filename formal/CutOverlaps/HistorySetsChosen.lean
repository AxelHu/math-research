import CutOverlaps.HistorySetsShape

/-! A retained family acts on the original domain. The curve
branch and compact containment pass to every nonempty system
of positive words. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

omit [Nonempty A]

theorem compact_image (ha : a ∈ level F n) (hn : 0 < n) :
    IsCompact (closure (act a '' Ω)) ∧ closure (act a '' Ω) ⊆ Ω := by
  obtain ⟨w,rfl,rfl⟩ := (mem_level F).mp ha
  obtain ⟨basic,comp⟩ := original_word F (List.ne_nil_of_length_pos hn)
  rw [Set.image_congr (read_word F w)]
  exact ⟨comp,basic.inner⟩

theorem Chosen.open_family (good : Chosen E D) (sub : E ⊆ level F n) (hn : 0 < n) :
    OpenFamily Ω (family E) := by
  refine ⟨F.op,F.conn,?_,?_,?_⟩
  · intro a
    have ha := sub a.property
    exact ⟨into _,inj F ha,hol F ha,(compact_image ha hn).2⟩
  · exact fun a => (compact_image (sub a.property) hn).1
  intro x hx
  obtain ⟨a,ha,ne⟩ := good.moves x hx
  exact ⟨⟨a,ha⟩,ne⟩

theorem invariant_family (sub : E ⊆ level F n) (curve : InvariantCurve Ω (range f)) :
    InvariantCurve Ω (range (family E)) := by
  obtain ⟨Γ,live,inside,closed,reg,inv⟩ := curve
  refine ⟨Γ,live,inside,closed,reg,?_⟩
  have stable (w : List A) : MapsTo (RealMultipliers.word f w) Γ Γ := by
    induction w with
    | nil => exact mapsTo_id _
    | cons i w ih => exact (inv _ (mem_range_self i)).comp ih
  rintro _ ⟨a,rfl⟩ x hx
  obtain ⟨w,_,eq⟩ := (mem_level F).mp (sub a.property)
  change act a.val x ∈ Γ
  rw [←eq,read_word F w (inside hx)]
  exact stable w hx

theorem Chosen.shape (good : Chosen E D) (sub : E ⊆ level F n)
    (geometry : Shape Ω f D) : Shape Ω (family E) D := by
  rcases geometry with ⟨rfl,curve⟩ | ⟨rfl,_⟩
  · exact Or.inl ⟨rfl,invariant_family sub curve⟩
  exact Or.inr ⟨rfl,good.nonreal rfl⟩

theorem Chosen.subset (good : Chosen E D) (sub : E ⊆ level F n)
    (hn : 0 < n) (c : Core F K) (ho : o ∈ Ω) : attractor (family E) o ⊆ K :=
  minimal (good.open_family sub hn) ho c.compact.isClosed c.sub c.live
    (fun i => c.maps (sub i.property))

end CutOverlaps.History.Sets
