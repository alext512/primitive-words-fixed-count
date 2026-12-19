import PR034V9.Weight

/-! Products of labels. A direction has step equal to the product
of all the other labels in a squarefree block index. -/

namespace PR034V9

def size : Labels → Nat
  | [] => 1
  | p::ps => p * size ps

def step (ps : Labels) (p : Nat) := size ps / p

def Rem (ps ss : Labels) : Labels := ps.filter (fun p => !(ss.contains p))

variable {p q n : Nat} {ps qs ss : Labels}

theorem size_perm (e : ps.Perm qs) : size ps = size qs := by
  induction e with
  | nil => rfl
  | cons p _ ih => rw [size,size,ih]
  | swap p q ps => rw [size,size,size,size,Nat.mul_left_comm]
  | trans _ _ a b => exact a.trans b

theorem size_append (ps qs : Labels) : size (ps++qs) = size ps * size qs := by
  induction ps with
  | nil => simp [size]
  | cons p ps ih => rw [List.cons_append,size,size,ih,Nat.mul_assoc]

theorem Primes.pos (h : Primes ps) : 0 < size ps := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih => exact Nat.mul_pos h.head.pos (ih h.tail)

theorem mem_divides (m : p ∈ ps) : p ∣ size ps :=
  ⟨_,(size_perm (List.perm_cons_erase m)).trans (by rw [size])⟩

theorem coprime_rest (a : Prime p) (b : Primes ps) (out : p ∉ ps) :
    Nat.Coprime p (size ps) := by
  induction ps with
  | nil => exact Nat.coprime_one_right _
  | cons q ps ih =>
    have ne : p ≠ q := fun e => out (List.mem_cons.mpr (.inl e))
    have o : p ∉ ps := fun m => out (List.mem_cons_of_mem _ m)
    have e : Nat.Coprime p q := a.coprime b.head ne
    exact e.mul_right (ih b.tail o)

theorem Primes.prod_dvd (a : Primes ps) (h : ∀ p ∈ ps, p ∣ n) : size ps ∣ n := by
  induction ps with
  | nil => exact Nat.one_dvd _
  | cons p ps ih =>
    exact (coprime_rest a.head a.tail a.fresh).mul_dvd_of_dvd_of_dvd
      (h p List.mem_cons_self) (ih a.tail (fun q m => h q (List.mem_cons_of_mem _ m)))

theorem Primes.size_dvd (a : Primes ps) (sub : ps ⊆ qs) : size ps ∣ size qs :=
  a.prod_dvd (fun _ m => mem_divides (sub m))

theorem step_eq (a : Primes ps) (m : p ∈ ps) : step ps p = size (ps.erase p) := by
  rw [step,size_perm (List.perm_cons_erase m),size,Nat.mul_div_cancel_left _ (a.each _ m).pos]

theorem step_coprime (a : Primes ps) (m : p ∈ ps) : Nat.Coprime p (step ps p) := by
  rw [step_eq a m]
  exact coprime_rest (a.each _ m) (a.erase _) a.unique.not_mem_erase

theorem step_factor (m : p ∈ ps) : p*step ps p = size ps :=
  Nat.mul_div_cancel' (mem_divides m)

theorem step_dvd (a : Primes ps) (m : p ∈ ps) (h : q ∈ ps) (ne : q ≠ p) :
    q ∣ step ps p := by
  rw [step_eq a m]
  exact mem_divides ((List.mem_erase_of_ne ne).mpr h)

theorem step_sub (a : Primes ps) (m : p ∈ ps) (pr : Primes ss) (sub : ss ⊆ ps)
    (out : p ∉ ss) : size ss ∣ step ps p :=
  pr.prod_dvd (fun _ h => step_dvd a m (sub h) (fun e => out (e ▸ h)))

theorem step_scale (m : p ∈ ps) (h : Nat) : size ps * h / p = step ps p * h := by
  rw [Nat.mul_comm,Nat.mul_div_assoc _ (mem_divides m),Nat.mul_comm h]
  rfl

@[simp] theorem mem_rem : p ∈ Rem ps ss ↔ p ∈ ps ∧ p ∉ ss := by
  simp [Rem]

theorem Primes.rem (a : Primes ps) (ss : Labels) : Primes (Rem ps ss) := a.filter _

theorem rem_sub (ps ss : Labels) : Rem ps ss ⊆ ps := fun _ h => (mem_rem.mp h).1

theorem rem_shorter (m : p ∈ ps) (r : p ∈ ss) : (Rem ps ss).length < ps.length := by
  have a : (Rem ps ss).Sublist ps := List.filter_sublist
  have ne : Rem ps ss ≠ ps := by
    intro e
    have h : p ∈ Rem ps ss := by rwa [e]
    exact (mem_rem.mp h).2 r
  exact Nat.lt_of_le_of_ne a.length_le (fun e => ne (a.eq_of_length e))

end PR034V9
