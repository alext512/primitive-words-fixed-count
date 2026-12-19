import PR034V9.CRT
import PR034V9.Active

/-! A coordinate changes exactly when its prescribed cyclic shift
fails. All such shifts together detect every nonconstant list. -/

namespace PR034V9
variable {ps qs : Labels} {p q i j : Nat} {f : Table} {s : Seq} {x y : Point}
  {α : Sort u} {g : Point → α}

theorem Uses.smaller (u : Uses ps g) (pr : Primes ps) (d : Primes qs) (sub : qs ⊆ ps)
    (per : Period (size qs) (readBox g)) : Uses qs g := by
  intro x y h
  obtain ⟨i,_,a⟩ := diagonal pr x
  obtain ⟨j,_,b⟩ := diagonal pr y
  have t := ((a.restrict sub).trans h).trans (b.restrict sub).symm
  exact (u a).symm.trans ((per.residue (mod_of_agree d t)).trans (u b))

theorem Uses.drop (u : Uses ps f) (h : ¬ Active p f) (pos : 0 < p) :
    Uses (ps.erase p) f := by
  intro x y a
  rw [← fixed_at u h pos x,← fixed_at u h pos y]
  apply u
  intro r m
  by_cases e : r = p
  · simp [e]
  · simp only [put_there e,a r ((List.mem_erase_of_ne e).mpr m)]

theorem active_iff (pr : Primes ps) (m : p ∈ ps) (u : Uses ps f) :
    Active p f ↔ ¬ Period (step ps p) (readBox f) := by
  rw [step_eq pr m]
  constructor
  · intro a h
    exact pr.unique.not_mem_erase (a.member (u.smaller pr (pr.erase _) List.erase_subset h))
  · intro k
    exact Classical.byContradiction (fun no => k (u.drop no (pr.each _ m).pos).period)

theorem tab_active_iff (pr : Primes ps) (m : p ∈ ps) (cyc : Period (size ps) s) :
    Active p (tab pr s) ↔ ¬ Period (step ps p) s := by
  rw [active_iff pr m (tab_uses pr cyc),read_tab pr cyc]

theorem inactive_equal (pr : Primes ps) (u : Uses ps f) (fixed : ∀ p ∈ ps, ¬ Active p f)
    (x y : Point) : f x = f y := by
  induction ps with
  | nil => exact u (by intro p m; cases m)
  | cons p ps ih =>
    exact ih pr.tail (by simpa using u.drop (fixed p List.mem_cons_self) pr.head.pos)
      (fun r m => fixed r (List.mem_cons_of_mem _ m))

theorem detects_variation (pr : Primes ps) (cyc : Period (size ps) s) (v : Varies s) :
    ∃ p ∈ ps, ¬ Period (step ps p) s := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,ne⟩ := v
  have h (p : Nat) (m : p ∈ ps) : ¬ Active p (tab pr s) :=
    fun a => no ⟨p,m,(tab_active_iff pr m cyc).mp a⟩
  have eq : readBox (tab pr s) i = readBox (tab pr s) j :=
    inactive_equal pr (tab_uses pr cyc) h _ _
  rw [read_tab pr cyc] at eq
  exact ne eq

theorem same_other_axes (pr : Primes ps) (m : p ∈ ps) (i t : Nat) :
    Agrees ps (diag (i + t*step ps p)) (put (diag i) p (i + t*step ps p)) := by
  intro r h
  by_cases e : r = p
  · subst r; rw [put_here]; rfl
  · rw [put_there e]
    obtain ⟨d,y⟩ := step_dvd pr m h e
    unfold diag
    rw [y,← Nat.mul_assoc,Nat.mul_right_comm t r d,Nat.add_mul_mod_self_right]

theorem shift_read (pr : Primes ps) (m : p ∈ ps) (u : Uses ps g) (i t : Nat) :
    readBox g (i+t*step ps p) = g (put (diag i) p (i+t*step ps p)) :=
  u (same_other_axes pr m i t)

end PR034V9
