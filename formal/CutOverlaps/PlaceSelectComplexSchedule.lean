import CutOverlaps.PlaceSelectComplexPair
import CutOverlaps.PlaceSelectStep

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

structure Schedule (G D : Finset Mat) : Prop where
  valid : ∀ X ∈ D, X ∈ words G
  consecutive : ∃ n : ℕ, ∃ X ∈ D, ∃ Y ∈ D, X ∈ Layer G n ∧ Y ∈ Layer G (n+1)
  window : ∃ k, Rich ((↑D : Set Mat) ∩ ↑(Layer G k))

variable {G D : Finset Mat} {X Y : Mat}

theorem Schedule.word (s : Schedule G D) (x : X ∈ words D) : X ∈ words G :=
  Submonoid.closure_le.mpr (fun _ h => s.valid _ h) x

theorem Schedule.change (s : Schedule G D) (ok : ∀ W ∈ D, Signed W)
    (x : X ∈ words D) (y : Y ∈ words D) :
    Schedule G ((insert 1 D).image (fun Z => X*Z*Y)) := by
  have mem (Z : Mat) (hz : Z ∈ D) :
      X*Z*Y ∈ ((insert 1 D).image (fun W => X*W*Y)) :=
    Finset.mem_image.mpr ⟨_,Finset.mem_insert_of_mem hz,rfl⟩
  obtain ⟨a,ha⟩ := find_layer (s.word x)
  obtain ⟨b,hb⟩ := find_layer (s.word y)
  constructor
  · intro W hw
    obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp hw
    have w : Z ∈ words D := by
      rcases Finset.mem_insert.mp hz with rfl|z
      · exact one_mem _
      exact Submonoid.subset_closure z
    exact s.word (mul_mem (mul_mem x w) y)
  · obtain ⟨n,U,u,V,v,m,k⟩ := s.consecutive
    refine ⟨a+n+b,_,mem _ u,_,mem _ v,plus (plus ha m) hb,?_⟩
    rw [show a+n+b+1 = a+(n+1)+b by omega]
    exact plus (plus ha k) hb
  obtain ⟨k,hk⟩ := s.window
  refine ⟨a+k+b,hk.moved (Signed.word ok x).ne (Signed.word ok y).ne ?_⟩
  exact fun Z hz => ⟨mem _ hz.1,plus (plus ha hz.2) hb⟩

theorem Schedule.padding (s : Schedule G D) :
    ∀ᶠ n : ℕ in atTop, ∃ W ∈ words D, W ∈ Layer G n := by
  obtain ⟨m,X,hx,Y,hy,l,r⟩ := s.consecutive
  have a : X ∈ words D := Submonoid.subset_closure hx
  have b : Y ∈ words D := Submonoid.subset_closure hy
  by_cases mz : m = 0
  · subst m
    exact Eventually.of_forall fun n => ⟨_,pow_mem b n,by simpa using times r n⟩
  filter_upwards [eventually_ge_atTop (m*m)] with n hn
  have p : 0 < m := Nat.pos_of_ne_zero mz
  have k : m ≤ n/m := (Nat.le_div_iff_mul_le p).mpr hn
  have e : m*(n/m-n%m) + (m+1)*(n%m) = n := by
    rw [Nat.mul_sub, add_mul, one_mul]
    have t := Nat.mul_le_mul_left m ((Nat.mod_lt n p).le.trans k)
    have z := Nat.mod_add_div n m
    omega
  refine ⟨_,mul_mem (pow_mem a (n/m-n%m)) (pow_mem b (n%m)), ?_⟩
  have z := plus (times l (n/m-n%m)) (times r (n%m))
  rw [e] at z
  exact z

theorem Schedule.long (s : Schedule G D) (ok : ∀ W ∈ D, Signed W) :
    ∀ᶠ n : ℕ in atTop, Rich ((↑(positive D) : Set Mat) ∩ ↑(Layer G n)) := by
  obtain ⟨k,r⟩ := s.window
  obtain ⟨N,h⟩ := eventually_atTop.mp s.padding
  filter_upwards [eventually_ge_atTop (k+N)] with n hn
  obtain ⟨W,w,l⟩ := h (n-k) (by omega)
  apply r.moved (L:=1) (by simp) (Signed.word ok w).ne
  intro Z hz
  rw [one_mul]
  have t := plus (show Z ∈ Layer G k from hz.2) l
  rw [Nat.add_sub_of_le (by omega : k ≤ n)] at t
  exact ⟨move_right (Subsemigroup.subset_closure hz.1) w,t⟩

end Twist

end CutOverlaps.PlaceSelect
