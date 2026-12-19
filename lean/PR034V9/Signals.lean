import PR034V9.Scale

/-! A finite sign record at each relevant level determines the
entire current-stage check, including the endpoint after wraparound. -/

namespace PR034V9

theorem profile_range (n : Nat) (x : Seq) : profile n x ∈ words [-1,0,1] n := by
  refine words_mem (by simp [profile,sample]) ?_
  intro r m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  change Int.sign (x j) ∈ ([-1,0,1] : List Int)
  cases x j with
  | ofNat a => cases a <;> simp [Int.sign]
  | negSucc a => simp [Int.sign]

namespace Branch
variable {T : Labels} {n i j d k : Nat} {e : Branch T n} {x y : Seq} {ds : List Nat}

noncomputable def signal (e : Branch T n) (d : Nat) (x : Seq) : List Int := by
  classical
  exact if a : Level e d then profile (e.slots d) (a.vector x) else []

def Same (e : Branch T n) (ds : List Nat) (x y : Seq) :=
  ∀ d ∈ ds, e.signal d x = e.signal d y

noncomputable def record (e : Branch T n) (x : Seq) :=
  (e.z.h::e.ds).map (fun d => e.signal d x)

theorem Level.signal_eq (a : Level e d) (x : Seq) :
    e.signal d x = profile (e.slots d) (a.vector x) := by
  unfold signal
  rw [dif_pos a]

theorem same_record (e : Branch T n) (x y : Seq) :
    e.record x = e.record y ↔ e.Same (e.z.h::e.ds) x y := by
  have t (ds : List Nat) :
      ds.map (fun d => e.signal d x) = ds.map (fun d => e.signal d y) ↔ e.Same ds x y := by
    induction ds with
    | nil => simp [Same]
    | cons d ds ih => simp only [List.map_cons,List.cons.injEq,ih,Same,List.forall_mem_cons]
  exact t _

theorem Level.read (a : Level e d) (cx : Period n x) (cy : Period n y)
    (h : e.signal d x = e.signal d y) (i : Nat)
    (closed : e.z.a.mark (i/(e.z.h/d)) = false) :
    signs (block x d e.z.s) i = signs (block y d e.z.s) i := by
  rw [a.signal_eq,a.signal_eq] at h
  have eq := profile_eq (a.cycle cx) (a.cycle cy) a.length h
  unfold signs
  rw [← a.observed x i closed,← a.observed y i closed]
  exact congrFun eq _

theorem transfer_tests (e : Branch T n) (cx : Period n x) (cy : Period n y)
    (h : e.Same (e.z.h::e.ds) x y) (ok : e.test x) : e.test y := by
  have topEq (i : Nat) (cl : e.z.a.mark i = false) :
      signs (e.z.view x) i = signs (e.z.view y) i :=
    e.top.read cx cy (h _ List.mem_cons_self) i (by simpa [Nat.div_self e.shape.hp] using cl)
  obtain ⟨early,current⟩ := ok
  constructor
  · intro p m out
    obtain ⟨d,r,div,i,l,cl,cr,ne⟩ := early p m out
    have a : Level e d := ⟨(e.shape.levels.1 d r).1,(e.shape.levels.1 d r).2⟩
    have read := a.read cx cy (h _ (List.mem_cons_of_mem _ r))
    exact ⟨d,r,div,i,l,cl,cr,by rw [← read _ cl,← read _ cr]; exact ne⟩
  · rcases current with ⟨q,eq,w,i,l,a,b,ne⟩|⟨z,pos,bd⟩
    · exact .inl ⟨q,eq,w,i,l,a,b,by rw [← topEq _ a,← topEq _ b]; exact ne⟩
    · refine .inr ⟨z,fun i l a => ?_,bd⟩
      exact Int.pos_of_sign_eq_one ((topEq i a).symm.trans (Int.sign_eq_one_of_pos (pos _ l a)))

end Branch

end PR034V9
