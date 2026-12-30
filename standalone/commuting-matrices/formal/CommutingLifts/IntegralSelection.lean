module
public import CommutingLifts.SelectionIndependence
public import CommutingLifts.IntegralCoordinates

/-!
# Integral interpolation on all ordered selections without replacement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

/-- Over the integers the distinguished coefficients can be prescribed
independently. This is proved before any assertion about base change. -/
def Coordinates (n l : ℕ) : Prop :=
  ∀ (d e : ℕ) (v : Probe n l d e → ℤ),
  ∃ T : Table n l ℤ, Realized T ∧ Graded d e T ∧ ∀ q, probe T q = v q

theorem next_coordinates {B : System n l ℤ} (hb : Triangular B) : Coordinates n (l+1) := by
  intro d e v
  let U : Index n l d e → Probe n (l+1) d e → ℤ :=
    fun p q => probe (candidateTable B p) q
  have h (p : ℕ) [Fact p.Prime] (c : Index n l d e → ZMod p)
      (hc : ∀ q : Probe n (l+1) d e, ∑ a, c a * (U a q : ZMod p) = 0) : c = 0 := by
    let f := Int.castRingHom (ZMod p)
    apply candidate_columns (hb.change f) c
    intro q
    have hU (a : Index n l d e) :
        probe (candidateTable (mapSystem f B) a) q = (U a q : ZMod p) := by
      rw [← candidate_change, probe, changeRing, coeff_map]
      rfl
    simp only [hU]
    exact hc q
  obtain ⟨c,hc⟩ := integral_coordinates (card_index n l d e) U h v
  exact ⟨combination B c, combination_realized hb c, combination_graded hb c,
    fun q => (probe_combination B c q).trans (hc q)⟩

theorem coordinates_pivot (h : Coordinates n l) (x : Powers n) (w : Word n l) :
    ∃ T : Table n l ℤ, Pivot x w T := by
  classical
  let v : Probe n l (weight x) (score x w) → ℤ := fun q =>
    if q.1.val = x ∧ q.2.1 = w then 1 else 0
  obtain ⟨T,ht,hg,he⟩ := h _ _ v
  have hx := mem_compositions.mpr (show weight x = weight x from rfl)
  have hm : (0 : YExp n) ∈ finish n (score x w) (score x w) := by simp
  have hu : (T x w).coeff (root x w) = 1 := by
    simpa [probe, v] using he ⟨⟨x,hx⟩,w,⟨0,hm⟩⟩
  have uniquePeak (y : Powers n) (z : Word n l) (hn : T y z ≠ 0) (hz : EarlierZero T y z) :
      y = x ∧ z = w := by
    obtain ⟨m,hmy,hcy⟩ := leading_probe hg (ht.compatible _) hz hn
    have hdy : weight y = weight x := Classical.byContradiction fun h => hn (hg.vanish _ _ h)
    let q : Probe n l (weight x) (score x w) :=
      ⟨⟨y,mem_compositions.mpr hdy⟩,z,⟨m,mem_finish.mpr hmy⟩⟩
    by_contra hh
    exact hcy ((he q).trans (ite_eq_right hh))
  refine ⟨T,ht,hg,hu,?_⟩
  intro y z hle hn
  have hT : T ≠ 0 := by intro hh; rw [hh] at hn; exact hn rfl
  obtain ⟨a,b,hab,hp⟩ := table_peak hg hT
  obtain ⟨rfl,rfl⟩ := uniquePeak a b hab hp
  exact uniquePeak y z hn (fun u r h => hp _ _ (hle.trans_lt h))

theorem integral_system (n l : ℕ) : ∃ B : System n l ℤ, Triangular B := by
  induction l with
  | zero => exact empty_system n ℤ
  | succ l ih =>
    obtain ⟨B,hb⟩ := ih
    choose C hc using coordinates_pivot (next_coordinates hb)
    exact ⟨C,hc⟩

/-- All integral compatible data of a fixed bidegree on nonempty ordered
selections can be realized by polynomial evaluation. -/
theorem interpolate_table {T : Table n (l+1) ℤ} (hg : Graded d e T) (hc : Compatible d T) :
    Realized T := by
  obtain ⟨B,hb⟩ := integral_system n l
  obtain ⟨U,hu,gu,hp⟩ := next_coordinates hb d e (probe T)
  have hEq : U - T = 0 := by
    apply probes_injective (gu.sub hg) ((hu.compatible _).sub hc)
    intro q
    have he := hp q
    simp only [probe] at he
    simp only [probe, Pi.sub_apply, AddMonoidAlgebra.coeff_sub_apply, he, sub_self]
  rwa [sub_eq_zero.mp hEq] at hu

end Plane

end
end CommutingLifts
