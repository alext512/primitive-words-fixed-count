import PR034V9.Records
import PR034V9.Raw
import PR034V9.Merge

/-! The precise reduction to language closure. One sign record at
a time, group the slots in the order dictated by divisibility. -/

namespace PR034V9
variable {T : Labels} {n i d : Nat} {e : Branch T n} {F : ClassOf} {P : Test}

namespace Branch

theorem levels_available (laws : Laws F) (e : Branch T n) (v : Seq) (out : F e.count P)
    (ds : List Nat) (nest : Nested ds e.z.h) :
    ∃ k ∈ e.z.h::ds, ∃ a : Level e k,
      Along F n (e.slots k) a.vector (fun x => e.Same (e.z.h::ds) x v ∧ P (e.emit x)) := by
  induction ds with
  | nil =>
    have t := (e.scaled laws out).observe laws e.top.length v
    refine ⟨_,List.mem_cons_self,e.top,t.congr ?_⟩
    intro x _
    simp [Same,e.top.signal_eq]
  | cons d ds ih =>
    obtain ⟨divs,ord⟩ := List.pairwise_cons.mp nest.2
    have low : Level e d :=
      ⟨(nest.1 _ List.mem_cons_self).1,(nest.1 _ List.mem_cons_self).2⟩
    obtain ⟨k,m,high,u⟩ := ih ⟨fun _ h => nest.1 _ (List.mem_cons_of_mem _ h),ord⟩
    have div : d ∣ k := by
      rcases List.mem_cons.mp m with rfl|b
      · exact low.divides
      · exact divs _ b
    have t := (Level.descend laws low high div u).observe laws low.length v
    refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,low,t.congr ?_⟩
    intro x _
    simp only [Same,List.forall_mem_cons,low.signal_eq]
    exact ⟨fun ⟨a,⟨b,c⟩,f⟩ => ⟨⟨b,a,c⟩,f⟩,fun ⟨⟨a,b,c⟩,f⟩ => ⟨b,⟨a,c⟩,f⟩⟩

theorem implement (laws : Laws F) (e : Branch T n) (out : F e.count P) :
    F n (fun x => e.test x ∧ P (e.emit x)) := by
  let R : e.Record → Test := fun p x => e.Same (e.z.h::e.ds) x p.witness ∧ P (e.emit x)
  have each (p : e.Record) : F n (R p) := by
    obtain ⟨_,_,a,u⟩ := e.levels_available laws p.witness out _ e.shape.levels
    exact a.to_initial laws u
  refine laws.congr ?_ (laws.union e.pos e.finite_records each)
  intro x cyc
  rw [e.via_record cyc]
  exact ⟨fun ⟨p,h,a⟩ => ⟨⟨p,h⟩,a⟩,fun ⟨⟨p,h⟩,a⟩ => ⟨p,h,a⟩⟩

end Branch

theorem Certificate.implement (laws : Laws F) (c : Certificate T n) (pos : 0 < n) :
    F n c.accepts := by
  induction c with
  | finish => exact laws.positive pos
  | step e _ ih =>
    have p : 0 < e.count := e.z.a.len_pos e.shape.primes.pos e.ordered.pos
    exact e.implement laws (ih p)

/-- Theorem 2 for any class of signed tests satisfying the displayed rules. -/
theorem signed_of_laws (laws : Laws F) (pr : Primes T) (pos : 0 < n)
    (div : ∀ p ∈ T, p ∣ n) : F n (Qualifies T n) := by
  have t := laws.union pos (Certificate.finite T n) (fun c => c.implement laws pos)
  refine laws.congr ?_ t
  intro x cyc
  exact ⟨fun ⟨c,h⟩ => c.sound cyc h,Certificate.complete ⟨pr,pos,div,cyc⟩⟩

end PR034V9
