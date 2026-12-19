import PR034V9.Bound

/-! The two weight selections stated solely on cyclic lists. -/

namespace PR034V9
variable {ps ss : Labels} {p q l : Nat} {s w : Seq} {u : Table} {K : Int}

def weighted (b : Nat) (s w : Seq) : Int := total b (fun i => s i * w i)

structure Balanced (ps ss : Labels) (w : Seq) : Prop where
  primes : Primes ss
  sub : ss ⊆ ps
  period : Period (size ss) w
  nz : ∀ i, w i ≠ 0
  finite : ∀ i, (w i).natAbs ≤ budget ps
  zero : ∀ p ∈ ss, ∀ i, total p (fun t => w (i+t*step ps p)) = 0

def Maximum (ps : Labels) (q : Nat) (K : Int) (w : Seq) :=
  (∀ i, w i ≤ K) ∧ (∀ i, ∃ t, t < q ∧ w (i+t*step ps q) = K)

structure Selection (ps : Labels) (q : Nat) (s : Seq) (ss : Labels) (w : Seq) : Prop where
  valid : Balanced ps ss w
  hit : q ∈ ss
  detected : ∀ p ∈ ss, ¬ Period (step ps p) s
  pos : 0 < weighted (size ps) s w

theorem selection_of_chosen (pr : Primes ps) (cyc : Period (size ps) s)
    (h : Chosen ps q (tab pr s) ss u) (bd : ∀ x, (u x).natAbs ≤ budget ps) :
    Selection ps q s ss (readBox u) := by
  have v := h.weights.localize.enlarge h.sub
  refine ⟨⟨h.primes,h.sub,h.weights.localize.period,fun _ => h.weights.live _,
    fun _ => bd _,?_⟩,h.hit,?_,?_⟩
  · intro p m i
    exact (orbit_sum pr (h.sub m) v i).trans (h.weights.lines p m _)
  · intro p m
    exact (tab_active_iff pr (h.sub m) cyc).mp (h.active _ m)
  · have eq := dot_box pr (tab_uses pr cyc) v
    rw [read_tab pr cyc] at eq
    unfold weighted
    rw [eq]
    exact h.pos

theorem choose_single (pr : Primes ps) (cyc : Period (size ps) s) (m : q ∈ ps)
    (h : ¬ Period (step ps q) s) :
    ∃ ss w, Selection ps q s ss w := by
  obtain ⟨ss,σ,_,d⟩ := choose_plain pr (tab_uses pr cyc) ((tab_active_iff pr m cyc).mpr h)
  exact ⟨ss,_,selection_of_chosen pr cyc d (tensor_budget pr d.primes d.sub σ)⟩

theorem choose_multi (pr : Primes ps) (cyc : Period (size ps) s) (m : q ∈ ps)
    (h : ¬ Period (step ps q) s) (small : Prime l) (lt : l < q)
    (miss : l ∈ ps → Period (step ps l) s) :
    ∃ ss w K, Selection ps q s ss w ∧ 0 < K ∧ K ≤ 48 + 4*(q : Int) ∧
      Maximum ps q K w := by
  have v := tab_uses pr cyc
  have no : ¬ Active l (tab pr s) := by
    intro a
    have e := a.member v
    exact (tab_active_iff pr e cyc).mp a (miss e)
  obtain ⟨ss,u,K,d,k,bd,high⟩ :=
    choose_peak pr v ((tab_active_iff pr m cyc).mpr h) small lt no
  have valid := selection_of_chosen pr cyc d
    (peak_budget pr d.primes d.sub d.hit d.weights high k bd)
  refine ⟨ss,_,K,valid,k,bd,fun _ => high.1 _,fun i => ?_⟩
  have ux := d.weights.localize.enlarge d.sub
  obtain ⟨j,l',e⟩ := high.2 (diag i)
  obtain ⟨t,a,b⟩ := (orbit_index pr m i).onto l'
  refine ⟨t,a,(shift_read pr m ux i t).trans (Eq.trans (ux ?_) e)⟩
  intro r _
  by_cases eq : r = q
  · subst r
    simp only [put_here,Nat.mod_eq_of_lt l']
    exact b
  · simp only [put_there eq]

end PR034V9
