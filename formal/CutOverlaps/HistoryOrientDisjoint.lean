import CutOverlaps.HistoryOrientGroup

/-! The first unequal separated factor distinguishes the images
once all bridge choices are fixed. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

namespace ShortGate

variable (s : Split.Draw A) {β α : ℝ}

variable (bridge : Bool × Fin J × Bool → List A)

include d in
theorem split_triple (sep : s.separated φ I) (b : Bool × Fin J × Bool)
    (v v' : s.X × s.X) (t t' : s.X) (hz : z ∈ I) (hw : w ∈ I)
    (h : W (triple s bridge b v t) z = W (triple s bridge b v' t') w) :
    v = v' ∧ t = t' := by
  obtain ⟨x,y⟩ := v
  obtain ⟨x',y'⟩ := v'
  simp only [triple,word_append,Function.comp_apply] at h
  have hz' := d.stays (s.word y) hz
  have hw' := d.stays (s.word y') hw
  have a := d.stays (s.word t) hz'
  have b' := d.stays (s.word t') hw'
  have c := d.stays (bridge b) a
  have e := d.stays (bridge b) b'
  obtain rfl := sep x x' _ c _ e h
  have eq := Sets.injective_word F (bridge b) (d.base.base a) (d.base.base b')
    (Sets.injective_word F (s.word x) (d.base.base c) (d.base.base e) h)
  obtain rfl := sep t t' _ hz' _ hw' eq
  have same := Sets.injective_word F (s.word t) (d.base.base hz') (d.base.base hw') eq
  exact ⟨Prod.ext rfl (sep y y' z hz w hw same),rfl⟩

private theorem recover {A : Type} {s t : Fin (M+1) → A}
    (head : s 0 = t 0) (tail : Fin.tail s = Fin.tail t) : s = t :=
  funext fun i => Fin.cases head (fun j => congrFun tail j) i

include d in
theorem apart (M : ℕ) (sep : s.separated φ I) :
    ∀ u v : Records s M J, idx s M J u = idx s M J v → ∀ z ∈ I, ∀ w ∈ I,
    W (word s bridge M u) z = W (word s bridge M v) w → u = v := by
  induction M with
  | zero => exact fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  | succ M ih =>
    intro u v eq z hz w hw h
    change u.1 = v.1 at eq
    rw [word_step,word_step,word_append,word_append,Function.comp_apply,Function.comp_apply,eq] at h
    have a := d.stays (word s bridge M (tail s u)) hz
    have b := d.stays (word s bridge M (tail s v)) hw
    obtain ⟨e,f⟩ := split_triple (d := d) s bridge sep _ _ _ _ _ a b h
    rw [e,f] at h
    have q := ih (tail s u) (tail s v) (congrArg Fin.tail eq) z hz w hw
      (Sets.injective_word F _ (d.base.base a) (d.base.base b) h)
    exact Prod.ext eq (Prod.ext
      (recover e (congrArg (fun z => z.2.1) q))
      (recover f (congrArg (fun z => z.2.2) q)))

end ShortGate

end CutOverlaps.History.Oriented
