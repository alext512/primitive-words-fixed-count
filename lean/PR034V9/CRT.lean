import PR034V9.Size
import PR034V9.Grid

/-! The diagonal parametrizes the residue box. Distinct indices in
a single product period give different tuples. -/

namespace PR034V9

def diag (i : Nat) : Point := fun _ => i
def readBox {α : Sort u} (f : Point → α) : Nat → α := fun i => f (diag i)

variable {ps qs : Labels} {p q i j n : Nat} {α : Sort u} {f : Point → α} {x y : Point}

theorem Agrees.symm (h : Agrees ps x y) : Agrees ps y x := fun p m => (h p m).symm

theorem Agrees.trans {z : Point} (h : Agrees ps x y) (k : Agrees ps y z) : Agrees ps x z :=
  fun p m => (h p m).trans (k p m)

theorem agree_of_mod (e : i % size ps = j % size ps) : Agrees ps (diag i) (diag j) := by
  intro p m
  have d := mem_divides m
  exact (Nat.mod_mod_of_dvd i d).symm.trans
    ((congrArg (fun t => t%p) e).trans (Nat.mod_mod_of_dvd j d))

theorem mod_sub_dvd (l : i ≤ j) (e : i%p = j%p) : p ∣ j-i := by
  refine ⟨j/p-i/p,?_⟩
  rw [Nat.mul_sub]
  have := Nat.mod_add_div i p
  have := Nat.mod_add_div j p
  omega

theorem mod_of_agree (pr : Primes ps) (h : Agrees ps (diag i) (diag j)) :
    i % size ps = j % size ps := by
  have forward (r s : Nat) (l : r ≤ s) (a : Agrees ps (diag r) (diag s)) :
      r % size ps = s % size ps := by
    obtain ⟨d,k⟩ := pr.prod_dvd (n := s-r) (fun _ m => mod_sub_dvd l (a _ m))
    have z : r + size ps * d = s := by omega
    rw [← z,Nat.add_mul_mod_self_left]
  rcases Nat.le_total i j with l|l
  · exact forward _ _ l h
  · exact (forward _ _ l h.symm).symm

theorem diagonal (pr : Primes ps) (x : Point) :
    ∃ i, i < size ps ∧ Agrees ps (diag i) x := by
  induction ps with
  | nil => exact ⟨0,Nat.zero_lt_one,by intro p m; cases m⟩
  | cons p ps ih =>
    obtain ⟨j,_,a⟩ := ih pr.tail
    obtain ⟨i,l,u,v⟩ := crt pr.head.pos pr.tail.pos
      (coprime_rest pr.head pr.tail pr.fresh) (x p) j
    refine ⟨i,l,?_⟩
    intro r m
    rcases List.mem_cons.mp m with rfl|b
    · exact u
    · exact ((agree_of_mod v).trans a) r b

theorem Uses.period (u : Uses ps f) : Period (size ps) (readBox f) := by
  intro i
  exact u (agree_of_mod (Nat.add_mod_right _ _))

theorem Period.by_dvd {f : Nat → α} (per : Period p f) (dvd : p ∣ n) : Period n f := by
  obtain ⟨k,rfl⟩ := dvd
  exact per.multiple k

noncomputable def tab {β : Type u} (pr : Primes ps) (s : Nat → β) (x : Point) : β :=
  s (Classical.choose (diagonal pr x))

theorem tab_uses {β : Type u} (pr : Primes ps) {s : Nat → β} (cyc : Period (size ps) s) :
    Uses ps (tab pr s) := by
  intro x y h
  exact cyc.residue (mod_of_agree pr (((Classical.choose_spec (diagonal pr x)).2.trans h).trans
    (Classical.choose_spec (diagonal pr y)).2.symm))

theorem read_tab {β : Type u} (pr : Primes ps) {s : Nat → β} (cyc : Period (size ps) s) :
    readBox (tab pr s) = s := by
  funext i
  exact cyc.residue (mod_of_agree pr (Classical.choose_spec (diagonal pr (diag i))).2)

end PR034V9
