import PR034V9.Window

/-! Elementary sums on [0,n). All coefficients are integers. -/

namespace PR034V9
variable {n m i j : Nat} {f g : Seq}

def total (n : Nat) (f : Seq) : Int := win f 0 n

@[simp] theorem total_zero (f : Seq) : total 0 f = 0 := rfl
@[simp] theorem total_one (f : Seq) : total 1 f = f 0 := win_one _ _

theorem total_step (n : Nat) (f : Seq) : total (n+1) f = total n f + f n := by
  rw [total,win,Nat.zero_add]; rfl

theorem total_ext (h : ∀ i, i < n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_step,total_step,ih (fun i l => h i (by omega)),h n (by omega)]

theorem total_join (m n : Nat) (f : Seq) :
    total (m+n) f = total m f + total n (fun i => f (m+i)) := by
  rw [total,win_join,Nat.zero_add]
  have eq : win f m n = total n (fun i => f (m+i)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [win,ih,total_step]
  rw [eq]; rfl

theorem total_const (n : Nat) (a : Int) :
    total n (fun _ => a) = (n : Int)*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_step,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem total_vanish (h : ∀ i, i < n → f i = 0) : total n f = 0 := by
  rw [total_ext (g := fun _ => 0) h,total_const,Int.mul_zero]

theorem total_add (n : Nat) (f g : Seq) :
    total n (fun i => f i + g i) = total n f + total n g := win_add _ _ _ _

theorem total_sub (n : Nat) (f g : Seq) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_step,ih,total_step,total_step]; omega

theorem total_left (n : Nat) (a : Int) (f : Seq) :
    total n (fun i => a*f i) = a*total n f := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_step,ih,total_step,Int.mul_add]

theorem total_right (n : Nat) (f : Seq) (a : Int) :
    total n (fun i => f i*a) = total n f*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_step,ih,total_step,Int.add_mul]

theorem total_comm (m n : Nat) (a : Nat → Nat → Int) :
    total m (fun i => total n (a i)) = total n (fun j => total m (fun i => a i j)) := by
  induction m with
  | zero => simp [total_const]
  | succ m ih => rw [total_step,ih]; simp only [total_step m,total_add]

theorem total_le (le : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g :=
  win_le (by simpa using le)

theorem total_nonneg (le : ∀ i, i < n → 0 ≤ f i) : 0 ≤ total n f :=
  win_nonneg (by simpa using le)

theorem total_touch (le : ∀ i, i < n → f i ≤ g i) (eq : total n f = total n g)
    (l : i < n) : f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_step,total_step] at eq
    have old := fun j (a : j < n) => le j (by omega)
    have := total_le old
    have := le n (by omega)
    by_cases h : i = n
    · subst i; omega
    · exact ih old (by omega) (by omega)

theorem total_pos (p : 0 < total n f) : ∃ i, i < n ∧ 0 < f i := by
  simpa using win_positive_term p

theorem total_spike (hi : i < n) (a : Int) :
    total n (fun j => if j = i then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_step]
    by_cases e : n = i
    · subst i
      rw [total_vanish (fun j h => by simp [Nat.ne_of_lt h]),if_pos rfl,Int.zero_add]
    · rw [ih (by omega),if_neg e,Int.add_zero]

theorem total_shift (a : Period n f) (j : Nat) : total n (fun i => f (i+j)) = total n f := by
  rw [total,win_shift,Nat.zero_add,a.rotate]; rfl

end PR034V9
