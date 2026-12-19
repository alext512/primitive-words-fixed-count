import PR034V9.Five
import PR034V9.OddFive
import PR034V9.Stretch

/-! The integer weight lemma. No upper limit on the number, order
or size of the prime labels. The missing smaller prime is external. -/

namespace PR034V9
variable {ps qs : Labels} {p q l : Nat} {w : Table}

theorem Primes.perm (h : Primes ps) (e : ps.Perm qs) : Primes qs :=
  h.restrict e.symm.subset (e.nodup_iff.mp h.unique)

theorem Primes.erase (h : Primes ps) (p : Nat) : Primes (ps.erase p) :=
  h.restrict List.erase_subset (h.unique.erase _)

theorem Weights.perm (h : Weights ps w) (e : ps.Perm qs) : Weights qs w :=
  ⟨h.localize.enlarge e.subset,fun p m => h.lines p (e.mem_iff.mpr m),h.live⟩

theorem weight_head (good : Primes (q::ps)) (small : Prime l) (lt : l < q)
    (miss : l ∉ ps) :
    ∃ (K : Int) (f : Table), 0 < K ∧ K ≤ 48 + 4*(q : Int) ∧
      Weights (q::ps) f ∧ Peak q K f := by
  have two := small.two
  have four := good.head.not_four
  have six := good.head.not_six
  rcases (show q = 3 ∨ q = 5 ∨ 7 ≤ q by omega) with rfl|rfl|big
  · have eq : l = 2 := by omega
    subst l
    have ok (r : Nat) (m : r ∈ ps) : Mix tri 3 r := by
      have h := good.tail.each r m
      have := h.two
      have ne : r ≠ 2 := fun e => miss (e ▸ m)
      exact tri_mix3.three_five_seven tri_mix5 tri_mix7 (by omega) h.not_four
    obtain ⟨f,w,k⟩ := tri_rows.lift good ok
    exact ⟨2,f,by decide,by decide,w,k⟩
  · by_cases eq : l = 2
    · subst l
      have ok (r : Nat) (m : r ∈ ps) : Mix oddPent 5 r := by
        have h := good.tail.each r m
        have := h.two
        have ne : r ≠ 2 := fun e => miss (e ▸ m)
        exact oddPent_mix3.three_five_seven oddPent_mix5 oddPent_mix7 (by omega) h.not_four
      obtain ⟨f,w,k⟩ := oddPent_rows.lift good ok
      exact ⟨48,f,by decide,by decide,w,k⟩
    · have four' := small.not_four
      have e : l = 3 := by omega
      subst l
      have ok (r : Nat) (m : r ∈ ps) : Mix pent 5 r := by
        exact pent_mix2.two_five pent_mix5 (good.tail.each r m).two (fun e => miss (e ▸ m))
      obtain ⟨f,w,k⟩ := pent_rows.lift good ok
      exact ⟨2,f,by decide,by decide,w,k⟩
  · obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 6 ≤ q by omega)
    subst q
    have cp : 0 < c := by omega
    have rows := seven_rows.stretch seven_tail cp
    have ok (r : Nat) (m : r ∈ ps) : Mix (stretch 6 c seven) (6+c) r :=
      (seven_mix2.two_three seven_mix3 (good.tail.each r m).two).stretch c
    obtain ⟨f,w,k⟩ := rows.lift good ok
    exact ⟨_,f,rows.scale,by omega,w,k⟩

theorem weight_lemma (good : Primes ps) (mem : q ∈ ps) (small : Prime l)
    (lt : l < q) (miss : l ∉ ps) :
    ∃ (K : Int) (f : Table), 0 < K ∧ K ≤ 48 + 4*(q : Int) ∧
      Weights ps f ∧ Peak q K f := by
  have e := List.perm_cons_erase mem
  obtain ⟨K,f,k,b,w,a⟩ :=
    weight_head (good.perm e) small lt (fun m => miss (List.mem_of_mem_erase m))
  exact ⟨K,f,k,b,w.perm e.symm,a⟩

end PR034V9
