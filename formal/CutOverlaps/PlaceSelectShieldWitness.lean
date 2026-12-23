import CutOverlaps.PlaceSelectShieldArmed

/-! The unconditional guard witness for two target rows with the
same revealed coarse data. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ

variable {d l k m : ℕ} {S : Deck A}
open CollisionSum
omit [Fintype A]
namespace Pattern
variable {r : Context φ I} (z : r.Reserve) (h : Pattern z.S d l)
    (a b : Fin d → List A) (w : Row (Word z.S.A l) d)
local notation "E" => z.positions d l

theorem motion (cap : (h.product a w).length ≤ m)
    (same : ∀ i, (a i).length = (b i).length)
    (i : Fin d) {j : Fin l} (t : Division z.S (h.guard i) j)
    (hk : 0 < k) (yes : h.armed a b w φ I k i) :
    Large φ I (z.fees.amplify m k) (h.next a w i t) (h.next b w i t) := by
  rcases yes with left | right
  · by_contra no
    let p := (t.pre (w i)) ++ (z.S.letter (w i j))
    have len : p.length ≤ m := by
      rw [h.split a w i t,next,past,List.length_append,List.length_append,List.length_append] at cap
      rw [show p = (t.pre (w i)) ++ (z.S.letter (w i j)) from rfl,List.length_append]
      omega
    have lo := z.fees.extend_back (h.sent_eq a b w same i) hk len (by
      intro x hx
      have near := test_small no x hx
      simp only [next,past,List.append_assoc,app] at near
      simpa only [p,app] using near)
    obtain ⟨x,hx,high⟩ := left
    exact high.not_ge (lo x hx)
  rw [h.stepAt a w i t,h.stepAt b w i t] at right
  obtain ⟨x,hx,high⟩ := joined r right
  refine ⟨x,hx,lt_of_le_of_lt (History.Jet.anti ?_) high⟩
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos z.fees.charge (Nat.succ_pos _))

omit [Nonempty A] in
theorem awake (i : Fin d) (yes : h.active a b w φ I k (i.val+1)) :
    h.armed a b w φ I k i := by
  obtain ⟨j,eq,hj⟩ := yes
  rwa [show j = i from Fin.ext (Nat.add_right_cancel eq)] at hj

omit [Nonempty A] in
theorem before_length (cap : (h.product a w).length ≤ m)
    (i : Fin d) {j : Fin l} (t : Division z.S (h.guard i) j) :
    (h.next a w i t).length ≤ m ∧ (h.future a w i t).length ≤ m := by
  rw [h.split a w i t,List.length_append] at cap
  omega

local notation "W" => Row (Word z.S.A l) d

theorem insertions {ε : ℝ} (nn : 0 ≤ ε) (hk : 0 < k)
    (cap : ∀ w, (h.product a w).length ≤ m)
    (cap' : ∀ w, (h.product b w).length ≤ m)
    (same : ∀ i, (a i).length = (b i).length)
    (near : ∀ i, ∀ x ∈ I, dist (run (a i) x) (run (b i) x) ≤ ε)
    (room : d*ε ≤ period (z.fees.need m))
    (success : W → Prop)
    (final : ∀ w, success w → ∀ x ∈ I,
      dist (run (h.product a w) x) (run (h.product b w) x) ≤
        period (z.fees.terminal m (z.M*(z.fees.amplify m k))))
    (i : Fin d) (yes : ∀ w, success w → h.active a b w φ I k (i.val+1))
    (j : Fin l) :
    ∃ p q u v, z.Hit E success (toLex (i,j)) m (z.fees.amplify m k) p q u v := by
  obtain ⟨t⟩ := divide (h.free i) j
  refine ⟨fun w => h.past a w i t, fun w => h.past b w i t,
    fun w => h.future a w i t, fun w => h.future b w i t,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Nat.mul_pos (Nat.mul_pos z.fees.charge (Nat.succ_pos _)) hk
  · intro w
    simp only [past,List.length_append,h.sent_eq a b w same i]
  · exact fun w => (h.before_length z b w (cap' w) i t).1
  · exact fun w => (h.before_length z a w (cap w) i t).2
  · exact fun w v eq =>
      ⟨h.past_read z a w i j t v eq,h.past_read z b w i j t v eq⟩
  · exact fun w v eq =>
      ⟨h.future_read z a w i j t v eq,h.future_read z b w i j t v eq⟩
  · intro w x hx
    rw [past,past,app,app]
    exact (h.sent_close a b w r nn near i _ (r.keep (t.pre (w i)) hx)).trans room
  · intro w hw x hx
    have f := final w hw x hx
    rw [h.split a w i t,h.split b w i t,app,app] at f
    exact f
  exact fun w hw => h.motion z a b w (cap w) same i t hk (h.awake z a b w i (yes w hw))

theorem witness {ε : ℝ} {X V B : Type*}
    (x y : Row X d) (v : X → V) (report : W → Row X d → B)
    (nn : 0 ≤ ε) (hk : 0 < k)
    (cap : ∀ w, (h.product a w).length ≤ m)
    (cap' : ∀ w, (h.product b w).length ≤ m)
    (same : ∀ i, (a i).length = (b i).length)
    (near : ∀ i, ∀ t ∈ I, dist (run (a i) t) (run (b i) t) ≤ ε)
    (room : d*ε ≤ period (z.fees.need m))
    (apart : ∀ i, v (x i) ≠ v (y i) → ∃ t ∈ I, 2*period k < dist (run (a i) t) (run (b i) t))
    (last : ∀ w, report w y = report w x → ∀ t ∈ I,
      dist (run (h.product a w) t) (run (h.product b w) t) ≤
        period (z.fees.terminal m (z.M*(z.fees.amplify m (z.fees.D*m+k))))) :
    guardWitness (wordLaw (Line.Iid.weight z.S.ν (n := l)) d) report v (z.factor^l) x y := by
  let u := z.fees.D*m+k
  refine ⟨fun j w => h.active a b w φ I u j,fun w _ i ne => h.fight a b w z (cap w) i (apart i ne),?_⟩
  intro s
  let hit (w : W) := report w y = report w x ∧ ∀ j ∈ s, h.active a b w φ I u j
  apply z.test_numbered (m := m) (k := z.fees.amplify m u) hit s
  · intro w hw j hj
    obtain ⟨i,eq,_⟩ := hw.2 j hj
    exact ⟨i,eq⟩
  intro i hi
  exact h.insertions z a b nn (Nat.add_pos_right _ hk) cap cap' same near room hit
    (fun w hw => last w hw.1) i (fun _ hw => hw.2 _ hi)

end Pattern

end CutOverlaps.History.Sets.Shield
