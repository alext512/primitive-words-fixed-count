import PR034V9.Productions

/-! The finite list presentation generates precisely the original
language. Forward simulation uses any continuation. In the converse,
split a terminal output at the yield of the replaced right side. -/

namespace PR034V9
variable {α N : Type} {L : Lang α}

theorem Leftmost.prefix_letters {R : List (Production N α)} {s w}
    (p : Leftmost R s w) (v : List α) :
    Leftmost R (v.map Sum.inr ++ s) (v++w) := by
  induction v with
  | nil => exact p
  | cons a t ih => exact .emit ih

namespace Grammar
variable {G : Grammar α} {R : List (Production G.NT α)} {i : G.N} {s : List G.Atom}
  {v w : List α}

theorem prepend (a : G.Presents R) (h : Parse G.g i v) (p : Leftmost R s w) :
    Leftmost R (G.refN i::s) (v++w) := by
  induction h generalizing s w with
  | leaf h => exact .step ((a _ _).mpr (.leaf h)) (p.prefix_letters _)
  | unary h _ ih => exact .step ((a _ _).mpr (.unary h)) (ih p)
  | binary h _ _ l r =>
    rw [List.append_assoc]
    exact .step ((a _ _).mpr (.binary h)) (l (r p))

theorem generate (a : G.Presents R) (h : G.language w) : Leftmost R [.inl none] w := by
  obtain ⟨i,r,t⟩ := h
  have p := prepend a t Leftmost.done
  rw [List.append_nil] at p
  exact .step ((a _ _).mpr (.start r)) p

def piece (G : Grammar α) : G.Atom → Lang α
  | .inr c => fun z => z = [c]
  | .inl none => G.language
  | .inl (some j) => Parse G.g j

theorem leaf_eq (h : Subst G.piece (v.map Sum.inr) w) : w = v := by
  induction v generalizing w with
  | nil => exact (Trace.nil_iff.mp h).2
  | cons c v ih =>
    rw [List.map_cons] at h
    obtain ⟨u,z,t,p,rfl⟩ := h.head
    change u = [c] at t
    rw [t,ih p]
    rfl

theorem contract {j : G.NT} (a : G.Allowed j s) (h : Subst G.piece s w) :
    G.piece (.inl j) w := by
  cases a with
  | @start j r => exact ⟨j,r,Trace.one_iff.mp h⟩
  | leaf t => rw [leaf_eq h]; exact Parse.leaf t
  | unary t => exact Parse.unary t (Trace.one_iff.mp h)
  | binary t =>
    obtain ⟨u,z,x,y,rfl⟩ := h.head
    exact Parse.binary t x (Trace.one_iff.mp y)

theorem parse_path (a : G.Presents R) (p : Leftmost R s w) : Subst G.piece s w := by
  induction p with
  | done => exact .empty _
  | @emit c s w _ ih => exact Subst.cons (u := [c]) rfl ih
  | step t _ ih =>
    obtain ⟨q,u,v,x,y,rfl⟩ := Trace.split ih
    cases q
    exact Subst.cons (contract ((a _ _).mp t) x) y

theorem leftmost_iff (a : G.Presents R) (w : List α) :
    Leftmost R [.inl none] w ↔ G.language w :=
  ⟨fun p => Trace.one_iff.mp (parse_path a p),generate a⟩

end Grammar

theorem CFL.present (h : CFL L) :
    ∃ (M : Type) (_ : Enumerated M) (S : M) (R : List (Production M α)),
      (∀ r ∈ R, r.2.length ≤ 2) ∧ (∀ w, Leftmost R [.inl S] w ↔ L w) := by
  obtain ⟨G,t⟩ := h
  obtain ⟨R,a⟩ := G.listed
  exact ⟨G.NT,G.finite.option,none,R,fun r l => G.short_rhs a l,
    fun w => (Grammar.leftmost_iff a w).trans (t w)⟩

theorem CFL.listed (h : CFL L) : HasGrammar L := by
  obtain ⟨M,f,S,R,_,a⟩ := h.present
  exact ⟨M,f,S,R,a⟩

end PR034V9
