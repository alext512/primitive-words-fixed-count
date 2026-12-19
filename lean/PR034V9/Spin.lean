import PR034V9.Format
import PR034V9.RotateG

/-! Move the cut in a canonical tape. Cyclic closure can also split
a run. The format filter and invariance of all charges ensure that
this never selects a different sequence. -/

namespace PR034V9
variable {n s : Nat} {x y : Seq} {P : Test}

def spinUnit (n s : Nat) (a : Digit) : Digit := ((a.1+s)%n,a.2)

theorem spinUnit_copies (n s i : Nat) (v : Int) :
    (copies i v).map (spinUnit n s) = copies ((i+s)%n) v := by
  simp only [copies,List.map_replicate,spinUnit]

theorem enc_split (cyc : Period n x) (l : s < n) :
    ∃ a b, (enc n (rot s x)).map (spinUnit n s) = a++b ∧ enc n x = b++a := by
  let f := fun i => copies i (x i)
  let g := fun i => (copies i (rot s x i)).map (spinUnit n s)
  refine ⟨segment f s (n-s),segment f 0 s,?_,?_⟩
  · rw [enc,segment_map]
    change segment g 0 n = _
    have join := segment_join g 0 (n-s) s
    rw [Nat.sub_add_cancel (Nat.le_of_lt l),Nat.zero_add] at join
    rw [join]
    congr 1
    · apply segment_ext
      intro i k
      simp only [g,f,rot,spinUnit_copies,Nat.zero_add,Nat.mod_eq_of_lt (by omega : s+i < n),
        Nat.add_comm i s]
    · apply segment_ext
      intro i k
      have e : n-s+i+s = i+n := by omega
      simp only [g,f,rot,spinUnit_copies,e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : i < n),
        cyc i,Nat.zero_add]
  · have join := segment_join f 0 s (n-s)
    rw [Nat.add_sub_of_le (Nat.le_of_lt l),Nat.zero_add] at join
    exact join

theorem enc_spin {a b : Tape} (p : Period n x) (q : Period n y) (l : s < n)
    (u : a++b = (enc n y).map (spinUnit n s)) (v : enc n x = b++a) : rot s x = y := by
  let z := rot (n-s) y
  have inv : rot s z = y := by
    funext j
    unfold z rot
    rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt l),q]
  have r : Period n z := q.offset _
  obtain ⟨c,d,t,h⟩ := enc_split r l
  rw [inv,← u] at t
  have eq : x = z := by
    apply p.initial r (by omega)
    intro i k
    have e := congrArg (charge i) t
    rw [charge_append,charge_append] at e
    rw [← enc_value x k,← enc_value z k,v,h,charge_append,charge_append]
    omega
  rw [eq,inv]

theorem CF.rotate (h : CF n P) (l : s < n) : CF n (fun x => P (rot s x)) := by
  apply (((CFL.map h (spinUnit n s)).cyclic).filter (canonical n)).congr
  intro w
  constructor
  · rintro ⟨⟨a,b,⟨_,⟨y,q,t,rfl⟩,u⟩,v⟩,⟨x,p,_,rfl⟩⟩
    exact ⟨x,p,by change P (rot s x); rw [enc_spin p q l u v]; exact t,rfl⟩
  · rintro ⟨x,p,t,rfl⟩
    obtain ⟨a,b,u,v⟩ := enc_split p l
    exact ⟨⟨a,b,⟨_,⟨rot s x,p.offset s,t,rfl⟩,u.symm⟩,v⟩,⟨x,p,trivial,rfl⟩⟩

end PR034V9
