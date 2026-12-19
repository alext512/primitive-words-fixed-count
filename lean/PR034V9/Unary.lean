import PR034V9.Render

/-! The sign-and-magnitude notation of Section 3. No slot label
appears in this alphabet. A zero is one zero sign with no strokes. -/

namespace PR034V9
inductive Symbol
  | minus | zero | plus | stroke
  deriving DecidableEq, Repr

def markSign (z : Int) : Symbol :=
  if z.sign = -1 then .minus else if z.sign = 0 then .zero else .plus

def unary (z : Int) := markSign z :: List.replicate z.natAbs Symbol.stroke
def notationWord (n : Nat) (x : Seq) := segment (fun i => unary (x i)) 0 n

def signedLanguage (n : Nat) (P : Test) : Lang Symbol :=
  fun w => ∃ x, Period n x ∧ P x ∧ w = notationWord n x

variable {n : Nat} {T : Labels} {P : Test} {x v : Seq}

theorem unary_zero : unary 0 = [.zero] := rfl
theorem unary_positive (z : Int) (p : 0 < z) :
    unary z = .plus :: List.replicate z.natAbs Symbol.stroke := by
  simp [unary,markSign,Int.sign_eq_one_iff_pos.mpr p]

theorem unary_negative (z : Int) (p : z < 0) :
    unary z = .minus :: List.replicate z.natAbs Symbol.stroke := by
  simp [unary,markSign,Int.sign_eq_neg_one_iff_neg.mpr p]

theorem rendered_sign (e : profile n x = profile n v) :
    render n (fun i => [markSign (v i)]) Symbol.stroke x = notationWord n x := by
  apply segment_ext
  intro i l
  have t : (x i).sign = (v i).sign := sample_eq e l
  simp [unary,markSign,t]

def Profiles (n : Nat) := {u : List Int // ∃ v, profile n v = u}

theorem Profiles.finite (n : Nat) : Enumerated (Profiles n) := by
  apply Enumerated.image (words [-1,0,1] n)
  rintro _ ⟨v,rfl⟩
  exact profile_range n v

theorem CF.signed (h : CF n P) (pos : 0 < n) : CFL (signedLanguage n P) := by
  let L : Profiles n → Lang Symbol := fun s w =>
    ∃ x, Period n x ∧ profile n x = s.val ∧ P x ∧ w = notationWord n x
  have part (s : Profiles n) : CFL (L s) := by
    obtain ⟨v,t⟩ := s.property
    apply ((CF.restrict pos h v).render (R := fun _ _ => True) pos 0
      (fun i => [markSign (v i)]) Symbol.stroke (fun _ j _ => Regular.any j)).congr
    intro w
    simp only [Int.zero_add]
    constructor
    · rintro ⟨x,p,_,⟨e,a⟩,rfl⟩
      exact ⟨x,p,e.trans t,a,rendered_sign e⟩
    · rintro ⟨x,p,e,a,rfl⟩
      have u := e.trans t.symm
      exact ⟨x,p,fun _ _ => trivial,⟨u,a⟩,(rendered_sign u).symm⟩
  apply (CFL.union (Profiles.finite n) part).congr
  intro w
  exact ⟨fun ⟨_,x,p,_,a,e⟩ => ⟨x,p,a,e⟩,
    fun ⟨x,p,a,e⟩ => ⟨⟨_,x,rfl⟩,x,p,rfl,a,e⟩⟩

/-- Theorem 2, in unary notation on four actual letters. -/
theorem signed (pr : Primes T) (pos : 0 < n) (div : ∀ p ∈ T, p ∣ n) :
    CFL (signedLanguage n (Qualifies T n)) :=
  CF.signed (signed_slots pr pos div) pos

end PR034V9
