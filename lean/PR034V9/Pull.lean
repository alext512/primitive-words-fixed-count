import PR034V9.Grow
import PR034V9.Expand
import PR034V9.Format
import PR034V9.Inverse

/-! A consecutive weighted sum is implemented by inverse image of
the expanded language, restricted to canonical inputs. The forward
direction checks the individual signed sums even for groups whose
value is zero. -/

namespace PR034V9
variable {n m i j : Nat} {x y : Seq} {P : Test}

theorem Grow.segments {f g : Nat → Tape} (h : ∀ i, i < j → Grow m (f i) (g i)) :
    Grow m (segment f 0 j) (segment g 0 j) := by
  induction j with
  | zero => exact .eps
  | succ j ih =>
    rw [segment_step,segment_step,Nat.zero_add]
    exact (ih (fun i l => h _ (by omega))).append (h j (by omega))

namespace Grouping
variable (g : Grouping n m)

theorem part (r x : Seq) (h : j < m) (k : Nat) (l : k ≤ g.cut (j+1)-g.cut j) :
    let w := segment (fun i => (copies i (x i)).flatMap (g.expand r)) (g.cut j) k
    Mono j w ∧ amount w = win x (g.cut j) k * r j := by
  induction k with
  | zero => simp [win]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have e : g.owner (g.cut j+k) = j := g.owner_eq h (by omega) (by omega)
    obtain ⟨u,v⟩ := g.expanded r e (x (g.cut j+k))
    dsimp only
    rw [segment_step,mono_append,amount_append,b,v,win_succ,Int.add_mul]
    exact ⟨⟨a,u⟩,rfl⟩

theorem grow_tape (r x : Seq) :
    Grow m (enc m (g.apply r x)) ((enc n x).flatMap (g.expand r)) := by
  unfold enc
  rw [segment_flat,segment_group g]
  apply Grow.segments
  intro j l
  obtain ⟨a,b⟩ := g.part r x l _ (Nat.le_refl _)
  simp only [apply,wrap,Nat.mod_eq_of_lt l]
  rw [← b]
  exact Grow.mono l a

theorem grow_iff (r x : Seq) (pos : 0 < m) (per : Period m y) :
    Grow m (enc m y) ((enc n x).flatMap (g.expand r)) ↔ y = g.apply r x := by
  constructor
  · intro a
    apply per.initial (wrap_period _ _) pos
    intro i l
    have e := (a.charges i).symm.trans ((g.grow_tape r x).charges i)
    rw [enc_value y l,enc_value _ l] at e
    exact e
  · rintro rfl; exact g.grow_tape _ _

end Grouping

theorem CF.pull (mp : 0 < m) (h : CF m P) (g : Grouping n m) (r : Seq)
    (live : ∀ j, j < m → r j ≠ 0) : CF n (fun x => P (g.apply r x)) := by
  have t := (CFL.grow h m).inverse (alphabet n) (g.expand r) (g.nonempty r live)
  apply (t.filter (canonical n)).congr
  intro w
  constructor
  · rintro ⟨⟨_,_,⟨y,per,f,rfl⟩,u⟩,⟨x,cyc,_,rfl⟩⟩
    rw [(g.grow_iff _ _ mp per).mp u] at f
    exact ⟨x,cyc,f,rfl⟩
  · rintro ⟨x,cyc,f,rfl⟩
    exact ⟨⟨enc_alphabet _ _,_,⟨g.apply r x,wrap_period _ _,f,rfl⟩,g.grow_tape r x⟩,
      ⟨x,cyc,trivial,rfl⟩⟩

end PR034V9
