import PR034V9.Relabel

/-! A pair of aligned swaps isolates a difference of two sections.
Iterating proves the non-orthogonality statement over integers. -/

namespace PR034V9
variable {p a b i j : Nat} {ps : Labels} {f g : Table} {σ : MapAxes} {k : Nat → Nat}

theorem isolate (la : a < p) (lb : b < p) (diff : a ≠ b) (A : k a = i) (B : k b = j)
    (ps : Labels) (f g : Table) (σ : MapAxes) :
    dot (p::ps) f (relabel (install σ p k) g) -
    dot (p::ps) f (relabel (install σ p (fun r => k (flipAt a b r))) g) =
    dot ps (gap p a b f) (relabel σ (gap p i j g)) := by
  let c (r s : Nat) := dot ps (face p r f) (relabel σ (face p s g))
  have d := two_changes (f := fun r => c r (k r)) (g := fun r => c r (k (flipAt a b r)))
    la lb diff (fun _ _ x y => by simp only [flip_out x y])
  simp only [flip_left,flip_right,A,B] at d
  rw [install_dot,install_dot,d]
  simp only [c,dot,relabel,gap,Int.sub_mul,Int.mul_sub,vol_sub]
  omega

theorem Exposed.separate (a : Exposed ps f) (b : Exposed ps g)
    (u : Uses ps f) (v : Uses ps g) :
    ∃ σ, Permutes σ ∧ dot ps f (relabel σ g) ≠ 0 := by
  induction ps generalizing f g with
  | nil =>
    obtain ⟨x,hx⟩ := (show Nonzero f from a)
    obtain ⟨y,hy⟩ := (show Nonzero g from b)
    refine ⟨fun _ => id,Index.identity,?_⟩
    change f origin * g (act (fun _ => id) origin) ≠ 0
    rw [u (x := origin) (y := x) (by intro r h; cases h),
      v (x := act (fun _ => id) origin) (y := y) (by intro r h; cases h)]
    exact Int.mul_ne_zero hx hy
  | cons p ps ih =>
    rw [Exposed] at a b
    obtain ⟨a,b',la,lb,d,hf⟩ := a
    obtain ⟨i,j,li,lj,e,hg⟩ := b
    obtain ⟨σ,perm,pos⟩ := ih hf hg (u.tail_gap a b') (v.tail_gap i j)
    obtain ⟨k,bij,A,B⟩ := align la lb li lj d e
    have ne := isolate la lb d A B ps f g σ
    by_cases zero : dot (p::ps) f (relabel (install σ p k) g) = 0
    · exact ⟨_,perm.install (bij.comp (Index.flip la lb)),fun hz => pos (by omega)⟩
    · exact ⟨_,perm.install bij,zero⟩

end PR034V9
