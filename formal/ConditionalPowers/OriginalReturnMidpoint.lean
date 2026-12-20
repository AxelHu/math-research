import ConditionalPowers.OriginalReturnSplit

/-! A bounded-step induction for the return group. In the notation
w = pr, x = ph, y = gh and z = gr the overlap y is synchronized.
Its duration is positive thanks to an extra fixed neutral word. -/

noncomputable section
open Set
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords ResonantClocks.Resonance

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Base F}

def Rectangle (w x y z : Block S) : Prop :=
  ∃ p r g h : Words S.A, w.letters = join p r ∧ x.letters = join p h ∧
    y.letters = join g h ∧ z.letters = join g r

variable (S) [Nonempty S.J] {Q : Type*} [Group Q] [Finite Q]

theorem midpoint (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q) :
    ∃ T : ℝ, 0 < T ∧ ∀ w : Block S, T < w.time →
      ∃ x y z : Block S, Rectangle w x y z ∧
        x ∈ neutral S χ ∧ z ∈ neutral S χ ∧
        x.time ≤ w.time-1 ∧ y.time ≤ w.time-1 ∧ z.time ≤ w.time-1 := by
  have hB := S.up_nonneg
  obtain ⟨C,hC,right⟩ := χ.connector
    (fun i a => S.lo_pos.trans_le (S.d_lo i a)) hc hB
  obtain ⟨D,hD,left⟩ := left_connector S hc χ
  obtain ⟨_,_,approx⟩ := narrow S hc χ
  obtain ⟨a,ha⟩ := point S
  obtain ⟨v,hv,hv',_,_⟩ := approx (S.up+1) (by linarith) a ha
  refine ⟨4*(C+D+v.time+S.up+1),by linarith,?_⟩
  intro w hw
  obtain ⟨p,r,e,hp,hr⟩ := split S w
  obtain ⟨h,s,hs,hs',hsync,hslabel⟩ := right p _ (half_pos w.pos) hp
  obtain ⟨g,u,hu,hu',hgsync,hglabel⟩ := left r _ (by linarith) hr
  let x : Block S :=
    ⟨join p (join h v.letters),s+v.time,by linarith,by
      rw [←join_assoc]
      exact hsync.joined v.sync⟩
  let z : Block S := ⟨join g r,u,by linarith,hgsync⟩
  have mid : Same S.d (join g (join h v.letters)) (s+v.time+u-w.time) := by
    intro i
    have hw' := w.sync i
    have hs' := hsync i
    have hu' := hgsync i
    rw [e,elapsed_join] at hw'
    rw [elapsed_join] at hs' hu'
    rw [elapsed_join,elapsed_join,v.sync]
    linarith
  let y : Block S := ⟨join g (join h v.letters),s+v.time+u-w.time,by linarith,mid⟩
  refine ⟨x,y,z,⟨p,r,g,join h v.letters,e,rfl,rfl,rfl⟩,?_,hglabel,?_,?_,?_⟩
  · change χ.read (join p (join h v.letters)) = 1
    rw [←join_assoc,χ.prod hsync v.sync,hslabel,hv,one_mul]
  · change s+v.time ≤ _
    linarith
  · change s+v.time+u-w.time ≤ _
    linarith
  · change u ≤ _
    linarith

end ConditionalPowers.OriginalReturnClass
