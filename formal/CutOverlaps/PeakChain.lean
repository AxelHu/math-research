import CutOverlaps.CarryPeak

/-! A compact connected inner set gives a uniform loss factor
for moving a near-peak. The factor is independent of the function,
its norm and the initial growth budget. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Zeros

variable {J I : Set ℂ} {x y z : ℂ} {r : ℝ} {a b : ℕ}

structure Bounded (J : Set ℂ) (f : ℂ → ℂ) (M : ℝ) : Prop where
  pos : 0 < M
  smooth : DifferentiableOn ℂ f J
  bound : ∀ z ∈ J, ‖f z‖ ≤ M

def Transfer (J : Set ℂ) (r : ℝ) (x y : ℂ) (a : ℕ) : Prop :=
  ∀ f M, Bounded J f M → ∀ n, 0 < n → Peak f M r x n → Peak f M r y (a*n)

structure Chain (J : Set ℂ) (r : ℝ) (x y : ℂ) (a : ℕ) : Prop where
  pos : 0 < a
  forward : Transfer J r x y a
  reverse : Transfer J r y x a

theorem Chain.symm (h : Chain J r x y a) : Chain J r y x a :=
  ⟨h.pos,h.reverse,h.forward⟩

theorem Chain.more (h : Chain J r x y a) (le : a ≤ b) : Chain J r x y b :=
  ⟨h.pos.trans_le le,
    fun f M t n p peak => (h.forward f M t n p peak).more (Nat.mul_le_mul_right _ le),
    fun f M t n p peak => (h.reverse f M t n p peak).more (Nat.mul_le_mul_right _ le)⟩

theorem Chain.trans (h : Chain J r x y a) (k : Chain J r y z b) : Chain J r x z (a*b) := by
  refine ⟨Nat.mul_pos h.pos k.pos,?_,?_⟩
  · intro f M t n p peak
    rw [Nat.mul_comm a b,Nat.mul_assoc]
    exact k.forward f M t _ (Nat.mul_pos h.pos p) (h.forward f M t n p peak)
  intro f M t n p peak
  rw [Nat.mul_assoc]
  exact h.reverse f M t _ (Nat.mul_pos k.pos p) (k.reverse f M t n p peak)

theorem short (pos : 0 < r) (room : closedBall x (5*r) ⊆ J) (close : dist y x ≤ r) :
    Chain J r x y 4 := by
  have left : closedBall x (4*r) ⊆ J := fun z hz =>
    room (mem_closedBall.mpr ((mem_closedBall.mp hz).trans (by linarith only [pos])))
  have right : closedBall y (4*r) ⊆ J := by
    intro z hz
    apply room
    exact mem_closedBall.mpr ((dist_triangle _ y _).trans
      (by linarith only [mem_closedBall.mp hz,close]))
  exact ⟨by decide,
    fun _ _ h _ hn => carry pos h.pos (h.smooth.mono right)
      (fun _ hz => h.bound _ (right hz)) ((dist_comm _ _).le.trans close) hn,
    fun _ _ h _ hn => carry pos h.pos (h.smooth.mono left)
      (fun _ hz => h.bound _ (left hz)) close hn⟩

theorem connected (conn : IsPreconnected I) (hx : x ∈ I)
    (near : ∀ y ∈ I, ∀ᶠ z in 𝓝 y, Chain J r y z 4) :
    ∀ y ∈ I, ∃ a, Chain J r x y a := by
  let V := {y | ∃ a, Chain J r x y a}
  have self : x ∈ V := ⟨1,Nat.one_pos,fun _ _ _ _ _ h => by simpa using h,
    fun _ _ _ _ _ h => by simpa using h⟩
  have adj {w v : ℂ} (hw : w ∈ V) (ok : Chain J r w v 4) : v ∈ V := by
    obtain ⟨a,h⟩ := hw
    exact ⟨a*4,h.trans ok⟩
  have op (y) (hy : y ∈ I) (yes : y ∈ V) : y ∈ interior V :=
    mem_interior_iff_mem_nhds.mpr ((near _ hy).mono fun _ h => adj yes h)
  have cover : I ⊆ interior V ∪ interior Vᶜ := by
    intro y hy
    by_cases yes : y ∈ V
    · exact Or.inl (op y hy yes)
    refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [near y hy] with z h
    exact fun hz => yes (adj hz h.symm)
  have dis : Disjoint (interior V) (interior Vᶜ) :=
    (disjoint_compl_right (a := V)).mono interior_subset interior_subset
  exact (conn.subset_left_of_subset_union isOpen_interior isOpen_interior dis cover
    ⟨x,hx,op x hx self⟩).trans interior_subset

theorem uniform_chain (compact : IsCompact I) (conn : IsPreconnected I) (hx : x ∈ I)
    (pos : 0 < r) (room : ∀ y ∈ I, closedBall y (5*r) ⊆ J) :
    ∃ a, 0 < a ∧ ∀ y ∈ I, Chain J r x y a := by
  have near (y) (hy : y ∈ I) : ∀ᶠ z in 𝓝 y, Chain J r y z 4 := by
    filter_upwards [ball_mem_nhds y pos] with z hz
    exact short pos (room y hy) (mem_ball.mp hz).le
  have hit := connected conn hx near
  apply compact.induction_on (p := fun S => ∃ a, 0 < a ∧ ∀ y ∈ S, Chain J r x y a)
  · exact ⟨1,Nat.one_pos,by simp⟩
  · rintro _ _ sub ⟨a,h,k⟩
    exact ⟨a,h,fun _ hy => k _ (sub hy)⟩
  · rintro _ _ ⟨a,p,h⟩ ⟨b,_,k⟩
    refine ⟨max a b,p.trans_le (le_max_left _ _),?_⟩
    rintro y (hy|hy)
    · exact (h y hy).more (le_max_left _ _)
    exact (k y hy).more (le_max_right _ _)
  intro y hy
  obtain ⟨a,h⟩ := hit y hy
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (near y hy),a*4,Nat.mul_pos h.pos (by decide),
    fun _ hz => h.trans hz⟩

end CutOverlaps.Zeros
