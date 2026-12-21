import GaussianPins.OnePin.Common

/-! One replacement, with the symbol labels retained. The two
existential witnesses for length and interior need not coincide. -/
noncomputable section
namespace OnePin
open GaussianPins GaussianPins.Thin ExactPins MeasureTheory Measure Set
open scoped NNReal ENNReal

def DiffersOnce {M : ℕ} (d e : Fin M → ℂ) :=
  ∃ i, d i ≠ e i ∧ ∀ j, j ≠ i → d j=e j

def Switch (G : Set Circle) (z : ℂ) (M : ℕ) (s : ℝ≥0)
    (before after : Set ℂ → Prop) : Prop :=
  ∃ (r : ℝ) (u : Circle) (d e : Fin M → ℂ) (A B : Set ℂ) (μ ν : Measure ℂ),
    0<r ∧ r<1 ∧ DenseRange (fun k : ℕ => u^k) ∧
    (∀ i, lattice (d i)) ∧ (∀ i, lattice (e i)) ∧ lattice z ∧
    z⁻¹ = (r:ℂ)*(u:ℂ) ∧ DiffersOnce d e ∧
    Regular r u s d A μ ∧ Regular r u s e B ν ∧
    (∀ v∈G, μ.map (project v) ⟂ₘ volume ∧ ν.map (project v) ⟂ₘ volume) ∧
    before A ∧ after B

def ByLength (G : Set Circle) (z : ℂ) (M : ℕ) (s : ℝ≥0) :=
  Switch G z M s (fun A => ∀ v∈G, volume (project v '' A)=0) FullLength

def ByInterior (G : Set Circle) (z : ℂ) (M : ℕ) (s : ℝ≥0) :=
  Switch G z M s (fun A => ∀ v∈G, interior (project v '' A)=∅) FullInterval

namespace Family
variable (f : Family) {s : ℝ≥0}

theorem neighbors {before after : Set ℂ → Prop} (hs : 0<s) (he : f.p.N^(s:ℝ)=f.p.size)
    {j : ℕ} (hj : j<f.L) (hb : before (f.sys j).attractor)
    (ha : after (f.sys (j+1)).attractor) :
    Switch directions f.p.b f.p.size s before after := by
  let S := f.sys j
  let T := f.sys (j+1)
  exact ⟨S.N⁻¹,S.unit⁻¹,S.digit,T.digit,S.attractor,T.attractor,S.natural,T.natural,
    inv_pos.mpr S.pos,S.small,S.rotation_dense f.p.rot,f.lattice_digit j,
    f.lattice_digit (j+1),f.p.lat,S.linear_part,f.exchange hj,
    f.regular hs he j,f.regular hs he (j+1),fun _ hv =>
      ⟨f.singular j hv.1,f.singular (j+1) hv.1⟩,hb,ha⟩

theorem switches (hs : 0<s) (he : f.p.N^(s:ℝ)=f.p.size) :
    ByLength directions f.p.b f.p.size s ∧ ByInterior directions f.p.b f.p.size s := by
  constructor
  · obtain ⟨j,hj,h₀,h₁⟩ := transition (P:=fun j => FullLength (f.sys j).attractor)
      f.first_bad f.final_length
    exact f.neighbors hs he hj (fun _ hv => ((respects hv f j).1.resolve_left h₀)) h₁
  obtain ⟨j,hj,h₀,h₁⟩ := transition (P:=fun j => FullInterval (f.sys j).attractor)
    f.first_empty f.final_good
  refine f.neighbors hs he hj ?_ h₁
  intro v hv
  have h := (respects hv f j).2.resolve_left h₀
  exact Set.not_nonempty_iff_eq_empty.mp (fun hn => h ((interval_iff _).mpr hn))

end Family
end OnePin
