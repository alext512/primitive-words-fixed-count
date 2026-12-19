import PR034V9.Digits
import PR034V9.Laws

/-! Concatenation over a half-open interval of slots. Repeated cut
positions are permitted in the subdivision identity. -/

namespace PR034V9
variable {α β : Type} {s t k n m i j : Nat} {f g : Nat → List α} {x y : Seq}

def segment (f : Nat → List α) (s : Nat) : Nat → List α
  | 0 => []
  | k+1 => segment f s k ++ f (s+k)

@[simp] theorem segment_zero (f : Nat → List α) (s : Nat) : segment f s 0 = [] := rfl
@[simp] theorem segment_one (f : Nat → List α) (s : Nat) : segment f s 1 = f s :=
  List.nil_append _

theorem segment_step (f : Nat → List α) (s k : Nat) :
    segment f s (k+1) = segment f s k ++ f (s+k) := rfl

theorem segment_ext (h : ∀ i, i < k → f (s+i) = g (t+i)) :
    segment f s k = segment g t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [segment_step,segment_step,ih (fun _ l => h _ (Nat.lt_succ_of_lt l)),h k (by omega)]

theorem segment_join (f : Nat → List α) (s k n : Nat) :
    segment f s (k+n) = segment f s k ++ segment f (s+k) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,segment_step,ih,segment_step _ (s+k),List.append_assoc,Nat.add_assoc]

theorem segment_head (f : Nat → List α) (s k : Nat) :
    segment f s (k+1) = f s ++ segment f (s+1) k := by
  rw [Nat.add_comm k 1,segment_join,segment_one]

theorem segment_map (r : α → β) (f : Nat → List α) (s k : Nat) :
    (segment f s k).map r = segment (fun i => (f i).map r) s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [segment_step,List.map_append,ih,segment_step _ s k]

theorem segment_flat (r : α → List β) (f : Nat → List α) (s k : Nat) :
    (segment f s k).flatMap r = segment (fun i => (f i).flatMap r) s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [segment_step,List.flatMap_append,ih,segment_step _ s k]

theorem segment_all {P : α → Prop} (h : ∀ i, i < k → ∀ a ∈ f (s+i), P a) :
    ∀ a ∈ segment f s k, P a := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro a l
    rcases List.mem_append.mp l with u | u
    · exact ih (fun i p => h i (by omega)) a u
    · exact h k (by omega) a u

theorem segment_recut (c : Nat → Nat) (f : Nat → List α) (start : c 0 = 0)
    (mono : ∀ i, i < m → c i ≤ c (i+1)) :
    segment f 0 (c m) =
      segment (fun i => segment f (c i) (c (i+1)-c i)) 0 m := by
  induction m with
  | zero => simp [start]
  | succ m ih =>
    have e := Nat.add_sub_of_le (mono m (by omega))
    rw [segment_step,Nat.zero_add,← ih (fun i l => mono i (by omega))]
    simpa only [e,Nat.zero_add] using segment_join f 0 (c m) (c (m+1)-c m)

theorem segment_group (a : Grouping n m) (f : Nat → List α) :
    segment f 0 n =
      segment (fun i => segment f (a.cut i) (a.cut (i+1)-a.cut i)) 0 m := by
  have h := segment_recut (m := m) a.cut f a.start (fun i l => Nat.le_of_lt (a.grow i l))
  rw [a.stop] at h
  exact h

def enc (n : Nat) (x : Seq) : Tape := segment (fun i => copies i (x i)) 0 n

theorem segment_charge (j : Nat) (f : Nat → Tape) (n : Nat) :
    charge j (segment f 0 n) = total n (fun i => charge j (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [segment_step,charge_append,ih,Nat.zero_add,total_step]

theorem enc_value (x : Seq) (h : j < n) : charge j (enc n x) = x j := by
  rw [enc,segment_charge,← total_spike h (x j)]
  apply total_ext
  intro i _
  by_cases e : i = j <;> simp [e]

theorem enc_unique (pos : 0 < n) (a : Period n x) (b : Period n y)
    (eq : enc n x = enc n y) : x = y := by
  apply a.initial b pos
  intro j l
  rw [← enc_value x l,eq,enc_value y l]

def encoded (n : Nat) (P : Test) : Lang Digit := fun w =>
  ∃ x, Period n x ∧ P x ∧ w = enc n x

def CF (n : Nat) (P : Test) : Prop := CFL (encoded n P)

end PR034V9
