import PR034V9.CyclicChoice

/-! Mark one open block per q-orbit, periodically in the selected
support. Translate two earlier comparisons away from open blocks. -/

namespace PR034V9
abbrev Mask := Nat → Bool

def OnePer (ps : Labels) (q : Nat) (o : Mask) : Prop :=
  ∀ i, ∃ t, t < q ∧ o (i+t*step ps q) = true ∧
    ∀ j, j < q → o (i+j*step ps q) = true → j = t

def Shut : Mask := fun _ => false

variable {ps ss : Labels} {p q i j : Nat} {s w : Seq} {K : Int} {o : Mask}

theorem Index.inject {k : Nat → Nat} (a : Index p k) (l : i < p) (r : j < p)
    (e : k i = k j) : i = j := by
  let f : Seq := fun t => if t = i then 1 else 0
  let g : Seq := fun t => if k t = k i then 1 else 0
  have le (t : Nat) (_ : t < p) : f t ≤ g t := by
    unfold f g
    by_cases h : t = i
    · simp [h]
    · rw [if_neg h]; split <;> decide
  have s : total p f = total p g := by
    unfold f g
    rw [a.preserve (fun x => if x = k i then 1 else 0),total_spike l,total_spike (a.range _ l)]
  have t := total_touch le s r
  by_cases h : j = i
  · exact h.symm
  · simp [f,g,h,e] at t

theorem residue_marks (pr : Primes ps) (m : q ∈ ps) {code : Nat → Nat}
    (b : ∀ i, code i < q) (per : Period (step ps q) code) :
    OnePer ps q (fun i => decide (i%q = code i)) := by
  intro i
  have h (t : Nat) : code (i+t*step ps q) = code i := by
    rw [Nat.mul_comm t,per.multiple]
  obtain ⟨t,l,e⟩ := (orbit_index pr m i).onto (b i)
  refine ⟨t,l,by simp only [decide_eq_true_eq,h]; exact e,?_⟩
  intro j r a
  simp only [decide_eq_true_eq,h] at a
  exact (orbit_index pr m i).inject r l (a.trans (Eq.symm e))

theorem avoid_two (q i j : Nat) (lo : 3 ≤ q) :
    ∃ a : Nat, a < q ∧ a ≠ i ∧ a ≠ j := by
  by_cases h : 0 = i ∨ 0 = j
  · by_cases k : 1 = i ∨ 1 = j
    · exact ⟨2,by omega,by omega,by omega⟩
    · exact ⟨1,by omega,by omega,by omega⟩
  · exact ⟨0,by omega,by omega,by omega⟩

theorem OnePer.fit (a : OnePer ps q o) (lo : 3 ≤ q) (i j : Nat) :
    ∃ t, t < q ∧ o (i+t*step ps q) = false ∧ o (j+t*step ps q) = false := by
  obtain ⟨u,_,_,one⟩ := a i
  obtain ⟨v,_,_,two⟩ := a j
  obtain ⟨t,l,x,y⟩ := avoid_two q u v lo
  exact ⟨t,l,Bool.eq_false_iff.mpr (fun e => x (one _ l e)),
    Bool.eq_false_iff.mpr (fun e => y (two _ l e))⟩

theorem mark_avoid (pr : Primes ps) (m : q ∈ ps) (lo : 3 ≤ q) (i j : Nat) :
    ∃ o : Mask, Period q o ∧ OnePer ps q o ∧ o i = false ∧ o j = false := by
  obtain ⟨a,l,x,y⟩ := avoid_two q (i%q) (j%q) lo
  exact ⟨_,by intro k; simp,residue_marks (code := fun _ => a) pr m (fun _ => l)
    (fun _ => rfl),by simp [Ne.symm x],by simp [Ne.symm y]⟩

theorem mark_peak (pr : Primes ps) (d : Primes ss) (sub : ss ⊆ ps) (m : q ∈ ss)
    (cyc : Period (size ss) w) (pk : Maximum ps q K w) :
    ∃ o : Mask, Period (size ss) o ∧ OnePer ps q o ∧ ∀ i, o i = true → w i = K := by
  let D := step ps q
  let base := size (ss.erase q)
  have dvd : base ∣ D :=
    step_sub pr (sub m) (d.erase _) (fun _ r => sub (List.mem_of_mem_erase r))
      d.unique.not_mem_erase
  let pick := fun i => i + (Classical.choose (pk.2 i))*D
  let code := fun i => pick (i%base) % q
  have bound (i : Nat) : code i < q := Nat.mod_lt _ (d.each _ m).pos
  have per : Period base code := by
    intro i
    simp [code]
  have z : Period (size ss) code := per.by_dvd ((d.erase _).size_dvd List.erase_subset)
  refine ⟨_,?_,residue_marks pr (sub m) bound (per.by_dvd dvd),?_⟩
  · intro i
    dsimp only
    rw [z]
    obtain ⟨k,e⟩ := mem_divides m
    rw [e,Nat.add_mul_mod_self_left]
  · intro i a
    have eq : i%q = code i := of_decide_eq_true a
    have matchAll : Agrees ss (diag i) (diag (pick (i%base))) := by
      intro r h
      by_cases same : r = q
      · subst r; exact eq
      · have u : r ∣ base := mem_divides ((List.mem_erase_of_ne same).mpr h)
        have v := Nat.dvd_trans u dvd
        obtain ⟨k,t⟩ := v
        unfold diag pick
        rw [t,← Nat.mul_assoc,Nat.mul_right_comm _ r k,Nat.add_mul_mod_self_right,
          Nat.mod_mod_of_dvd _ u]
    exact (cyc.residue (mod_of_agree d matchAll)).trans (Classical.choose_spec (pk.2 (i%base))).2

end PR034V9
