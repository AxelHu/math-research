import CutOverlaps.PeakCover
import CutOverlaps.ContrastAnchor
import CutOverlaps.DiscPrice

/-! The full single-difference assertion on a connected compact
inner domain. The same centers work for all sufficiently small
radii and for all cutoffs in the height. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Zeros
open Components Geometric

variable {A : Type*} [Nonempty A] {g : A → ℂ → ℂ} {I J : Set ℂ}
    [CompactSpace I] [CompactSpace J] {b a T : ℕ} {s : ℝ} {Y : Finset I}

theorem Layout.resolved (t : Layout I J s a Y) (r : RegularSystem g I J)
    (price : 16*(a:ℝ) ≤ magnitude T) (u v : Word A b) (pos : 0 < normGap r.inner u v) :
    ∃ S : Finset ℂ, (S.card:ℝ) ≤ ((2*Y.card*a+1:ℕ):ℝ) * pairHeight r u v ∧
      ∀ C N : ℕ, 1 ≤ N → tolerance ((C*N:ℕ):ℝ) ≤ s →
        ∀ z ∈ I, (∀ w ∈ S, tolerance ((C*N:ℕ):ℝ) < dist z w) →
          PointEstimate r C T N (16*(a:ℝ)*(C+1)) u v z := by
  obtain ⟨le,bounded⟩ := bounded_contrast r u v pos
  obtain ⟨one,n,hn,budget,cost⟩ := growth_rank pos le
  obtain ⟨x,hx,high⟩ := inner_peak r u v pos
  have rank := cost.trans (mul_le_mul_of_nonneg_left high.le (by positivity))
  obtain ⟨S,size,hit⟩ := t.discs bounded hn hx rank
  have nn := zero_le_one.trans one
  refine ⟨S,(Nat.cast_le.mpr size).trans (cardinal_rank budget nn),?_⟩
  intro C N positive small z hz away
  obtain ⟨lower,upper⟩ := hit z hz _ ⟨tolerance_pos _,small⟩ away
  refine ⟨modulus_price pos.le le (budget_rank budget C N) positive lower,slope_price ?_⟩
  have h := (price_rank (a := a) budget).trans (mul_le_mul_of_nonneg_right price nn)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  exact upper.trans h

theorem analytic_centers (r : RegularSystem g I J) (conn : IsPreconnected I)
    (live : I.Nonempty) :
    ∃ q T a D : ℕ, 0 < q ∧ ∀ b : ℕ, ∀ u v : Word A b, 0 < normGap r.inner u v →
      ∃ S : Finset ℂ, (S.card:ℝ) ≤ q * pairHeight r u v ∧
        ∀ C N : ℕ, D ≤ C → 1 ≤ N →
          ∀ z ∈ I, (∀ w ∈ S, tolerance ((C*N:ℕ):ℝ) < dist z w) →
            PointEstimate r C T N (16*(a:ℝ)*(C+1)) u v z := by
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace I)
  obtain ⟨s,a,Y,t⟩ := layout compact conn live r.inside
  obtain ⟨T,large⟩ := pow_unbounded_of_one_lt (16*(a:ℝ)) (by norm_num : (1:ℝ)<2)
  obtain ⟨D,cut⟩ := (Ball.periods_zero.eventually (gt_mem_nhds t.radius)).exists
  refine ⟨2*Y.card*a+1,T,a,D,Nat.succ_pos _,?_⟩
  intro b u v pos
  obtain ⟨S,card,est⟩ := t.resolved r (T := T) large.le u v pos
  refine ⟨S,card,?_⟩
  intro C N grow positive
  have ge : D ≤ C*N := grow.trans (Nat.le_mul_of_pos_right _ positive)
  exact est C N positive ((TestGeometry.mesh_mono ge).trans cut.le)

theorem off_discs (r : RegularSystem g I J) (conn : IsPreconnected I) (live : I.Nonempty) :
    ∃ q : ℕ, 0 < q ∧ ∀ B : ℕ, OffDiscs r B q := by
  obtain ⟨q,T,a,D,positive,control⟩ := analytic_centers r conn live
  refine ⟨q,positive,?_⟩
  intro B C₀
  let C := max C₀ D
  refine ⟨C,le_max_left _ _,T,16*(a:ℝ)*(C+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N large
  intro b _ u v relevant
  obtain ⟨S,card,est⟩ := control b u v relevant.1
  exact ⟨S,card,est C N (le_max_right _ _) large⟩

end CutOverlaps.Zeros
