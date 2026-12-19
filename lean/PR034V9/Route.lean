import PR034V9.Stage

/-! Induction through all repeated lifts and sign-comparison levels.
At each return from recursion append all the newly available pairs. -/

namespace PR034V9
namespace Stage
variable {ps qs : Labels} {n h s q p L u : Nat} {C B ds : List Nat}
  {x : Seq} {z : Stage} {a : Plan}

theorem extend (pr : Primes ps) (cyc : Period n x) (hp : 0 < h) (eq : n = size ps*h)
    (step' : Pruned ps x h s qs L B u) (route : Route qs n x z ds C q)
    (align : Aligned (L*h) u z ds) :
    Route ps n x z (h::ds) C q ∧ Aligned h s z (h::ds) := by
  have old := route.structural
  have dv := Nat.dvd_mul_left h L
  have div := Nat.dvd_trans dv align.1
  have point : z.s % h = s := by
    rw [← Nat.mod_mod_of_dvd z.s dv,align.2.1,step'.aligned]
  have nest : ∀ d ∈ ds, h ∣ d := fun d m => Nat.dvd_trans dv (align.2.2 d m)
  have fine : Nested (h::ds) z.h := by
    refine ⟨?_,List.pairwise_cons.mpr ⟨nest,old.levels.2⟩⟩
    intro d m
    rcases List.mem_cons.mp m with rfl|a
    · exact ⟨hp,div⟩
    · exact old.levels.1 _ a
  have sizeBound : (h::ds).length ≤ ps.length :=
    Nat.lt_of_le_of_lt old.bound step'.shorter
  refine ⟨⟨⟨old.primes,fun _ m => step'.sub (old.sub m),old.hp,old.length,old.anchor,
    old.valid,fine,sizeBound⟩,?_,route.last⟩,div,point,?_⟩
  · intro r m out
    by_cases still : r ∈ qs
    · obtain ⟨d,l,test⟩ := route.earlier _ still out
      exact ⟨d,List.mem_cons_of_mem _ l,test⟩
    · have kept := old.sub route.last.mem
      have quiet := (step'.retained _ (step'.sub kept)).mp kept
      have diff := fun per => still ((step'.retained _ m).mpr per)
      refine ⟨h,List.mem_cons_self,?_⟩
      subst n
      exact fit_probe pr cyc hp point m route.last.mem div old.length old.valid.ocycle
        route.last.fit diff quiet
  · intro d m
    rcases List.mem_cons.mp m with rfl|a
    · exact Nat.dvd_refl _
    · exact nest d a

theorem reach (pr : Primes ps) (non : ps ≠ []) (eq : n = size ps*h)
    (hp : 0 < h) (cyc : Period n x) (pos : 0 < total n x)
    (fam : Family ps x h C) (choice : Focus ps x h C s) :
    ∃ z ds B q, Route ps n x z ds B q ∧ Aligned h s z ds := by
  generalize len : ps.length = k
  induction k using Nat.strongRecOn generalizing ps h s C with
  | ind k ih =>
    subst k
    have cycle : Period (size ps*h) x := eq ▸ cyc
    have per := block_period cycle s
    have above : 0 < total (size ps) (block x h s) :=
      by rw [block_total cycle,← eq]; exact pos
    rcases choice.option with only|⟨q,own,small⟩
    · have seen (p : Nat) (m : p ∈ ps) : ¬ Period (step ps p) (block x h s) := by
        obtain ⟨t,l,r⟩ := fam.cover p m
        rw [only t l] at r
        exact r
      obtain ⟨q,a,r,shut⟩ := Plan.single pr non per above seen
      have done : EndAt x ⟨ps,h,s,a⟩ C q :=
        ⟨fam,choice.mem,r,.inl ⟨only,shut⟩⟩
      exact ⟨_,_,_,_,done.base pr hp eq⟩
    · by_cases stop : ¬ Period (step ps q) (signs (block x h s)) ∨
          ¬ Varies (signs (block x h s))
      · obtain ⟨l,d,lt,skip⟩ := small
        obtain ⟨a,r,one⟩ := Plan.multi pr per above own.mem own.hit d lt skip stop
        have := d.two
        have done : EndAt x ⟨ps,h,s,a⟩ C q :=
          ⟨fam,choice.mem,r,.inr ⟨own,by omega,one⟩⟩
        exact ⟨_,_,_,_,done.base pr hp eq⟩
      · obtain ⟨qs,L,B,u,k⟩ := prune pr cycle fam own small
          (Classical.byContradiction (fun no => stop (.inr no)))
          (Classical.byContradiction (fun no => stop (.inl no)))
        have e : n = size qs * (L*h) := by rw [eq,k.size_eq,Nat.mul_assoc]
        obtain ⟨z,ds,D,r,v,align⟩ := ih _ k.shorter k.primes k.non e
          (Nat.mul_pos k.pos hp) k.family k.focus rfl
        exact ⟨z,h::ds,D,r,extend pr cyc hp eq k v align⟩

theorem route_exists (d : Data ps n x) (non : ps ≠ []) (ok : Qualifies ps n x) :
    ∃ z ds B q, Route ps n x z ds B q := by
  obtain ⟨h,hp,eq⟩ := d.scale
  obtain ⟨C,fam⟩ := starting_family d eq hp ok
  obtain ⟨s,a⟩ := fam.initial d.primes non
  obtain ⟨z,ds,B,q,r,_⟩ := reach d.primes non eq hp d.cycle ok.1 fam a
  exact ⟨z,ds,B,q,r⟩

end Stage

end PR034V9
