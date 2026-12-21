import CutOverlaps.AngleProducts

/-! Evaluation of the observed frame as the composition of
three given spellings at the coded tail. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Angles Grid Phase

variable {A 𝕜 K : Type*} [RCLike 𝕜] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {b m l M : ℕ} {θ : ℝ}

theorem frame_head (u : Word A b) (H : Word A m) (G : Word A l) (y : Path A) :
    block 0 b (frame u H (G,y)) = u := by
  rw [frame,place,before_attach,read_extend]

theorem frame_middle (u : Word A b) (H : Word A m) (G : Word A l) (y : Path A) :
    block b m (frame u H (G,y)) = H := by
  rw [frame,read_place]
  have eq : block 0 m (insertWord H (segment m (G,y))) = block 0 m (extend H) := by
    funext i
    have h : ((0:ℕ):ℤ)+i.val < m := by omega
    simp only [block,insertWord,splice,h,if_true]
  rw [eq,read_extend]

variable [MeasurableSpace A] (s : Presentation r.inner K)

theorem read_tail (n b : ℕ) (w : Path A) :
    product g (block b n w) (s.point (shift ((b+n:ℕ):ℤ) w)) = (s.point (shift b w):𝕜) := by
  have eq : shift ((b+n:ℕ):ℤ) w = shift n (shift b w) := by
    funext i
    simp [shift,add_assoc,add_comm]
  rw [eq,←shifted,read_product,←r.value,s.word]

theorem frame_value (u : Word A b) (H : Word A m) (G : Word A l) (y : Path A) :
    product g u (product g H (product g G (s.point y))) =
      (s.point (frame u H (G,y)):𝕜) := by
  let w := frame u H (G,y)
  have one := read_tail s b 0 w
  have two := read_tail s m b w
  have three := read_tail s l (b+m) w
  rw [show block 0 b w = u from frame_head _ _ _ _,zero_add,Nat.cast_zero] at one
  rw [show shift 0 w = w by funext i; simp [shift]] at one
  rw [show block b m w = H from frame_middle _ _ _ _] at two
  rw [show block (b+m) l w = G from frame_word _ _ _ _,
    point_future s _ y (frame_after _ _ _ _)] at three
  rw [three,two,one]

variable [Fintype K]

theorem match_accuracy {u v : Word A b} {H : Word A m} {G : Word A l} {y z : Path A}
    (fit : fits s θ M u H v y G z) :
    ‖product g u (product g H (product g G (s.point z))) -
      product g v (product g H (product g G (s.point y)))‖ ≤ 2*period M := by
  rw [frame_value,frame_value,←dist_eq_norm,dist_comm]
  exact s.lower _ _ _ (period_pos _).le (Coding.within_of_cell fit)

end CutOverlaps.TestGeometry
