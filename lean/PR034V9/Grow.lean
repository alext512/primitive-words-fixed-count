import PR034V9.Balance
import PR034V9.Substitute

/-! Insertion of any number of zero-charge monochrome pieces.
This operation preserves every labelled sum. Within a single label
it reaches every word of the given signed value. -/

namespace PR034V9
inductive Grow (m : Nat) : Tape → Tape → Prop
  | eps : Grow m [] []
  | emit {a v w} (t : Grow m v w) : Grow m (a::v) (a::w)
  | insert {i u v w} (lt : i < m) (b : BalancedWord i u) (t : Grow m v w) :
      Grow m v (u++w)

namespace Grow
variable {i m : Nat} {b : Bool} {v w t z : Tape}

theorem append (h : Grow m v w) (a : Grow m t z) : Grow m (v++t) (w++z) := by
  induction h with
  | eps => exact a
  | emit _ ih => exact .emit ih
  | insert l u _ ih => rw [List.append_assoc]; exact .insert l u ih

theorem charges (h : Grow m v w) (j : Nat) : charge j w = charge j v := by
  induction h with
  | eps => rfl
  | emit _ ih => simp only [charge_cons,ih]
  | insert l u _ ih => simp [u.charge,ih]

theorem same (l : i < m) (local' : Mono i w) (n : Nat) (eq : amount w = (n : Int)*unit b) :
    Grow m (List.replicate n (i,b)) w := by
  induction n generalizing w with
  | zero =>
    have h : BalancedWord i w := ⟨local',by simpa using eq⟩
    simpa using Grow.insert l h Grow.eps
  | succ n ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at eq
    have pos : 0 < height b w := by
      cases b <;> simp [height,unit] at eq ⊢ <;> omega
    obtain ⟨u,v,e,x,y,a⟩ := first_unit local' pos
    rw [e,List.replicate_succ]
    exact .insert l x (.emit (ih y (by omega)))

theorem mono (l : i < m) (h : Mono i w) : Grow m (copies i (amount w)) w :=
  same l h _ (bit_value _).symm

def noise (m : Nat) : Lang Digit := Many (fun u => ∃ j : Fin m, BalancedWord j.val u)
def extra (m : Nat) (a : Digit) := joinL (fun u => u = [a]) (noise m)

theorem prepend (h : noise m t) (a : Grow m v w) : Grow m v (t++w) := by
  induction h with
  | nil => exact a
  | cons h _ ih =>
    obtain ⟨j,b⟩ := h
    rw [List.append_assoc]
    exact .insert j.isLt b ih

theorem of_subst (h : Subst (extra m) v w) : Grow m v w := by
  induction v generalizing w with
  | nil => rw [(Trace.nil_iff.mp h).2]; exact .eps
  | cons a v ih =>
    obtain ⟨_,z,⟨_,t,rfl,x,rfl⟩,s,rfl⟩ := h.head
    exact .emit (prepend x (ih s))

theorem split (h : Grow m v w) :
    ∃ t z, noise m t ∧ Subst (extra m) v z ∧ w = t++z := by
  induction h with
  | eps => exact ⟨[],[],Many.nil,.empty _,rfl⟩
  | @emit a v w _ ih =>
    obtain ⟨t,z,x,s,rfl⟩ := ih
    exact ⟨[],(a::t)++z,Many.nil,.cons ⟨[a],t,rfl,x,rfl⟩ s,rfl⟩
  | @insert i u v w l b _ ih =>
    obtain ⟨t,z,x,s,rfl⟩ := ih
    exact ⟨u++t,z,Many.cons ⟨⟨i,l⟩,b⟩ x,s,(List.append_assoc ..).symm⟩

end Grow

theorem CFL.grow {L : Lang Digit} (a : CFL L) (m : Nat) :
    CFL (fun w => ∃ v, L v ∧ Grow m v w) := by
  have b : CFL (Grow.noise m) :=
    (CFL.union (Enumerated.fin m) (fun i => balanced_cfl i.val)).many
  have e : ∀ i, CFL (Grow.extra m i) := fun i => (CFL.letter i).join b
  apply (b.join (a.subst e)).congr
  intro w
  constructor
  · rintro ⟨t,z,x,⟨v,h,s⟩,rfl⟩
    exact ⟨v,h,Grow.prepend x (Grow.of_subst s)⟩
  · rintro ⟨v,h,g⟩
    obtain ⟨t,z,x,s,rfl⟩ := g.split
    exact ⟨t,z,x,⟨v,h,s⟩,rfl⟩

end PR034V9
