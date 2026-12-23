import CutOverlaps.PlaceSelectWatchWidth

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield.Layout
open DistinctPressure DistinctPressure.PacketGain CollisionSum Cells Decision

variable {M L j l₀ u v h N T B E J : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ}
    {a : Target φ I M n X} {q : Pack A} {W : Plan φ I M} (s : Layout W a q μ l₀ L)
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {C t y ε θ : ℝ} {c : Locate.Atlas I V}

local notation "run" => RealMultipliers.word φ
variable [Nonempty X] {z x : ℝ} {w : ℕ}
local notation "Y" => (Subtype.val : K → ℂ)


variable {label : Cells (Word q.R j)}

theorem window (live : 1 ≤ M) (hn : 0 < n)
    (pay : Locate.Budget d c C (n*k) (M*(n*k)) ((d.P*(L+L))*(n*k)) v 0 T N)
    (gaps : Locate.Gaps (n*k) t y (depth z)) (lim : ⌈y⌉₊ ≤ 3*(n*k))
    (early : n*k+((d.P*(L+L))*(n*k))+(T+N) ≤ u)
    (short : l ≤ k)
    (thin : ∀ w : Word q.R l, Locate.attr φ (q.row w) ≤ period (v+(3+1)*(n*k)))
    (power : Locate.Power (q.roll l) (fun w => run (q.row w) 0) v
      (period ((3*M+3+1)*(n*k))))
    (a₀ : Lens.Precision D ε θ) (high : 2*d.data.maximum ≤ C)
    (gate : Lens.Gate φ I label N T C) (actual : gate.word = q.row)
    (budget : Lens.Budget d a₀ C 4 N T B (Fintype.card (Row X k)))
    (lists : Lens.Tails (q.seedLaw d.base) Y N B a₀.β)
    (rich : ∀ y, (D-a₀.η)*N ≤ Cells.entropy (q.roll j) univ
      (Lens.polar D N (gate.read Y y)) label) :
    (1-ε)*Cells.entropy q.paths univ (s.actual d.base k (depth t)) (s.reveal k u) ≤
      q.rowInfo d.base k (l+j) (s.reveal k u) z + 6 := by
  obtain ⟨bad,marked,rare,correct⟩ := s.locate d pay gaps lim thin power
  have pc : 0 < C := by linarith only [d.data.large,high]
  have two : 2 ≤ C := by linarith only [d.data.large,high]
  have inside (y : K) : (y:ℂ) ∈ I := interior_subset (d.base.sub y.property)
  let fresh := q.row_fresh d.base j _ (q.watch k l)
  refine Lens.observe d a₀ gate budget pc inside measurable_subtype_coe rich fresh
    (by norm_num) lists s.targets_known (s.known _ _) (s.decides d)
    (O := (q.later k (l+j)).pair (q.location d.base (depth z)))
    ((fst _ _).trans (q.later_read k l j)) marked rare ?_
  intro R cell
  by_cases h : R ⊆ bad
  · exact Or.inl h
  obtain ⟨w,hw,ok⟩ := Set.not_subset.mp h
  rw [← ((s.reveal k u).pair (q.later k l)).eq_of_mem cell hw]
  let S := (s.reveal k u).pair (q.later k l)
  let σ := Lens.prepare d a₀ gate budget pc inside measurable_subtype_coe rich fresh
  have ready := pay.ready gaps high (card a k) (s.array k w) (q.after k l w)
    (S := s.targets k '' S.atPoint w)
    (mem_image_of_mem (s.targets k) (S.mem w)) (Nat.le_mul_of_pos_left _ hn)
    early (fun x _ => s.width d short w x)
    (by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      exact s.together d live hu.1 hv.1)
    (correct w ok C two)
  have order : T+N ≤ depth y := by
    have a := Locate.Budget.stop gaps
    have b := pay.cap
    omega
  refine Or.inr ⟨ready.site (g := gate) (s := σ) le_rfl order ?_
    (s.seen d (σ := σ) gate actual rfl w)⟩
  exact fun _ hu _ hv => s.separated d live hu.1 hv.1

end Shield.Layout

end CutOverlaps.History.Sets
