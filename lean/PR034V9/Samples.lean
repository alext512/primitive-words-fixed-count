import PR034V9.Segment

/-! The finite list of values, its periodic extension and powers.
All subscripts in a period witness lie in a single copy. -/

namespace PR034V9
variable {α β : Type} {n i k d : Nat} {f g : Nat → α}

@[simp] theorem sample_len (n : Nat) (f : Nat → α) : (sample n f).length = n := by
  simp [sample]

theorem sample_step (n : Nat) (f : Nat → α) :
    sample (n+1) f = sample n f ++ [f n] := by simp [sample,List.range_succ]

theorem sample_flat (n : Nat) (f : Nat → α) (r : α → List β) :
    (sample n f).flatMap r = segment (fun i => r (f i)) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sample_step,List.flatMap_append,ih,segment_step,Nat.zero_add]
    simp

theorem sample_sum (n : Nat) (x : Seq) : (sample n x).sum = total n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sample_step,sum_list_append,ih,total_step]; simp

theorem sample_get (f : Nat → α) (l : i < n) :
    (sample n f)[i]? = some (f i) := by
  simp [sample,l]

theorem Period.sample_initial (pos : 0 < n) (p : Period n f) (q : Period n g)
    (e : sample n f = sample n g) : f = g := p.initial q pos (fun _ l => sample_eq e l)

theorem Period.failed (p : Period n f) (pos : 0 < n) (k : Nat) :
    ¬ Period k f ↔ ∃ i, i < n ∧ (sample n f)[i]? ≠ (sample n f)[(i+k)%n]? := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    have e : (fun i => f (i+k)) = f := by
      apply (p.offset k).initial p pos
      intro i l
      apply Classical.byContradiction
      intro ne
      apply no
      exact ⟨i,l,by rw [sample_get _ l,sample_get _ (Nat.mod_lt _ pos),p.modulo]
                    exact fun e => ne (Option.some.inj e).symm⟩
    exact fun i => congrFun e i
  · rintro ⟨i,l,u⟩ t
    rw [sample_get _ l,sample_get _ (Nat.mod_lt _ pos),p.modulo,t] at u
    exact u rfl

def power (xs : List α) (k : Nat) := (List.replicate k xs).flatten

@[simp] theorem power_zero (xs : List α) : power xs 0 = [] := rfl
theorem power_succ (xs : List α) (k : Nat) :
    power xs (k+1) = xs ++ power xs k := by simp [power,List.replicate_succ]

theorem power_length (xs : List α) (k : Nat) : (power xs k).length = xs.length*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [power_succ,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem sample_mul (h : Period d f) (k : Nat) :
    sample (d*k) f = power (sample d f) k := by
  have one (m : Nat) : segment (fun i => [f i]) 0 m = sample m f := by
    induction m with
    | zero => rfl
    | succ m ih => rw [segment_step,Nat.zero_add,ih,sample_step]
  induction k with
  | zero => simp [sample]
  | succ k ih =>
    have e : segment (fun i => [f i]) (0+d) (d*k) = segment (fun i => [f i]) 0 (d*k) := by
      apply segment_ext
      intro i _
      simp only [Nat.zero_add,Nat.add_comm d i,h i]
    rw [Nat.mul_succ,Nat.add_comm,← one,segment_join,e,one,one,ih,power_succ]

variable [Inhabited α]
def fromCycle (xs : List α) : Nat → α :=
  fun i => xs[i%xs.length]?.getD default

theorem fromCycle_per (xs : List α) : Period xs.length (fromCycle xs) := by
  intro i
  simp [fromCycle]

theorem sample_fromCycle (xs : List α) : sample xs.length (fromCycle xs) = xs := by
  apply List.ext_getElem?
  intro i
  by_cases l : i < xs.length
  · rw [sample_get _ l]
    simp [fromCycle,Nat.mod_eq_of_lt l,List.getElem?_eq_getElem l]
  · rw [List.getElem?_eq_none (by rw [sample_len]; omega),
        List.getElem?_eq_none (by omega)]

theorem period_of_power {xs : List α} (pos : 0 < n) (p : Period n f)
    (e : sample n f = power xs k) :
    n = xs.length*k ∧ Period xs.length f := by
  have l := congrArg List.length e
  rw [sample_len,power_length] at l
  have q := (fromCycle_per xs).multiple k
  rw [← l] at q
  have u : f = fromCycle xs := by
    apply p.sample_initial pos q
    rw [e,l,sample_mul (fromCycle_per xs),sample_fromCycle]
  exact ⟨l,u.symm ▸ fromCycle_per xs⟩

end PR034V9
