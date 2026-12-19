import PR034V9.Period

/-! Sums over consecutive slots, including windows crossing a cyclic cut. -/

namespace PR034V9
variable {n p s k : Nat} {f g : Seq}

def win (f : Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => win f i k + f (i+k)

theorem win_succ (f : Seq) (i k : Nat) : win f i (k+1) = win f i k + f (i+k) := rfl

def Positive (f : Seq) (i n : Nat) := ∀ j, j < n → 0 < f (i+j)

@[simp] theorem win_one (f : Seq) (i : Nat) : win f i 1 = f i := by simp [win]
@[simp] theorem win_two (f : Seq) (i : Nat) : win f i 2 = f i + f (i+1) := by
  rw [win,win_one]

theorem win_join (f : Seq) (i m n : Nat) : win f i (m+n) = win f i m + win f (i+m) n := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    rw [Nat.add_succ,win,ih,win_succ f (i+m),Nat.add_assoc i,Int.add_assoc]

theorem win_head (f : Seq) (i m : Nat) : win f i (m+1) = f i + win f (i+1) m := by
  rw [Nat.add_comm m 1,win_join,win_one]

theorem slide (f : Seq) (i n : Nat) :
    win f (i+1) n + f i = win f i n + f (i+n) := by
  rw [Int.add_comm,← win_head,win]

theorem win_add (f g : Seq) (i n : Nat) :
    win (fun j => f j + g j) i n = win f i n + win g i n := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    rw [win,ih,win_succ f,win_succ g]
    omega

theorem win_shift (f : Seq) (i n d : Nat) :
    win (fun j => f (j+d)) i n = win f (i+d) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [win,ih,win,Nat.add_right_comm i n d]

theorem Period.window (h : Period p f) (n : Nat) : Period p (fun i => win f i n) := by
  intro i
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [win,ih,win,Nat.add_right_comm i p n,h]

theorem Period.rotate (h : Period p f) (i : Nat) : win f i p = win f 0 p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have t := slide f i p
    rw [h] at t
    omega

theorem Period.repeat_sum (h : Period p f) (i r : Nat) :
    win f i (p*r) = (r : Int) * win f i p := by
  induction r with
  | zero => simp [win]
  | succ r ih =>
    rw [Nat.mul_succ,win_join,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,
      h.rotate (i+p*r),h.rotate i]

theorem win_le (h : ∀ j, j < n → f (s+j) ≤ g (s+j)) : win f s n ≤ win g s n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [win,win]
    exact Int.add_le_add (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem win_nonneg (h : ∀ j, j < n → 0 ≤ f (s+j)) : 0 ≤ win f s n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [win]
    exact Int.add_nonneg (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem Positive.sum (h : Positive f s n) : 0 ≤ win f s n :=
  win_nonneg (fun j hj => Int.le_of_lt (h j hj))

theorem Positive.strict (h : Positive f s n) (pos : 0 < n) : 0 < win f s n := by
  cases n with
  | zero => omega
  | succ n =>
    have t : Positive f s n := fun j hj => h j (by omega)
    rw [win]
    have := t.sum
    have := h n (by omega)
    omega

theorem win_positive_term (h : 0 < win f s n) : ∃ j, j < n ∧ 0 < f (s+j) := by
  induction n with
  | zero => simp [win] at h
  | succ n ih =>
    rw [win] at h
    by_cases c : 0 < f (s+n)
    · exact ⟨n,by omega,c⟩
    obtain ⟨j,l,p⟩ := ih (by omega)
    exact ⟨j,by omega,p⟩

end PR034V9
