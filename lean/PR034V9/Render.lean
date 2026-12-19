import PR034V9.Frame

/-! A fixed marker word per slot and a repeated magnitude symbol.
The erased middle position and the visible marker both belong to
the group whose sum is tested. -/

namespace PR034V9
variable {α : Type} {n i : Nat} {x : Seq} {P : Test} {R : Restrictions}

def render (n : Nat) (head : Nat → List α) (tick : α) (x : Seq) : List α :=
  segment (fun i => head i ++ List.replicate (x i).natAbs tick) 0 n

namespace Frame

def read (head : Nat → List α) (tick : α) (a : Digit) : List α :=
  if a.1%3 = 0 then head (a.1/3) else if a.1%3 = 1 then [] else [tick]

theorem flat_unit {f : Digit → List α} {a : Digit} {z : α} (e : f a = [z]) (k : Nat) :
    (List.replicate k a).flatMap f = List.replicate k z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.flatMap_cons,ih,e,List.replicate_succ]; rfl

theorem flat_empty {f : Digit → List α} {a : Digit} (e : f a = []) (k : Nat) :
    (List.replicate k a).flatMap f = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.flatMap_cons,ih,e]; rfl

theorem read_part (head : Nat → List α) (tick : α) (c : Int) (x : Seq) (l : i < n) :
    segment (fun j => (copies j (pad n c x j)).flatMap (read head tick)) (i*3) 3 =
      head i ++ List.replicate (x i).natAbs tick := by
  obtain ⟨e,u,v⟩ := pad_at c x l
  have a (b : Bool) : read head tick (i*3,b) = head i := by
    simp [read,show i*3/3 = i by omega]
  have d (b : Bool) : read head tick (i*3+1,b) = [] := by
    simp [read,show (i*3+1)%3 = 1 by omega]
  have z (b : Bool) : read head tick (i*3+2,b) = [tick] := by
    simp [read,show (i*3+2)%3 = 2 by omega]
  rw [segment_step,segment_step,segment_one,e,u,v]
  simp only [copies,flat_empty (d _),flat_unit (z _),List.append_nil]
  change ([(_,true)] : Tape).flatMap (read head tick) ++ _ = _
  rw [List.flatMap_cons,a,List.flatMap_nil,List.append_nil]

theorem read_all (head : Nat → List α) (tick : α) (c : Int) (x : Seq) (n : Nat) :
    (enc (n*3) (pad n c x)).flatMap (read head tick) = render n head tick x := by
  rw [enc,segment_flat,segment_group (groups n),render]
  apply segment_ext
  intro i l
  simp only [Nat.zero_add,groups,show (i+1)*3-i*3 = 3 by omega]
  exact read_part head tick c x l

end Frame

theorem CF.render (h : CF n P) (pos : 0 < n) (c : Int) (head : Nat → List α) (tick : α)
    (a : ∀ i j, i < n → Regular (slot j (R i))) :
    CFL (fun w => ∃ x, Period n x ∧ Meets n R x ∧
      P (fun i => c + x i) ∧ w = render n head tick x) := by
  have t := h.pull pos (Frame.groups n) ones (by simp [ones])
  have u := t.filter (by omega) (Frame.regular c a)
  apply (CFL.hom u (Frame.read head tick)).congr
  intro w
  constructor
  · rintro ⟨_,⟨y,p,⟨r,q⟩,rfl⟩,rfl⟩
    obtain ⟨x,b,d,rfl⟩ := Frame.recover pos p r
    rw [Frame.applied c pos b] at q
    exact ⟨x,b,d,q,Frame.read_all ..⟩
  · rintro ⟨x,b,d,q,rfl⟩
    refine ⟨_,⟨Frame.pad n c x,wrap_period _ _,⟨Frame.ok c d,?_⟩,rfl⟩,(Frame.read_all ..).symm⟩
    rwa [Frame.applied c pos b]

end PR034V9
