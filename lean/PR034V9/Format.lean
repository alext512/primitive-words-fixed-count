import PR034V9.Slot

/-! The canonical format with independent tests on each integer. -/

namespace PR034V9
variable {n : Nat} {P Q : Test} {R : Nat → Int → Prop} {α : Type}

def Meets (n : Nat) (R : Nat → Int → Prop) (x : Seq) : Prop :=
  ∀ i, i < n → R i (x i)

theorem enc_step (n : Nat) (x : Seq) : enc (n+1) x = enc n x ++ copies n (x n) := by
  rw [enc,segment_step,Nat.zero_add]
  rfl

theorem enc_ext {x y : Seq} (h : ∀ i, i < n → x i = y i) : enc n x = enc n y := by
  apply segment_ext
  intro i l
  simp only [Nat.zero_add,h i l]

theorem Regular.prefixes (n : Nat) (reg : ∀ i, i < n → Regular (slot i (R i))) :
    Regular (fun w => ∃ x, Meets n R x ∧ w = enc n x) := by
  induction n with
  | zero =>
    apply (Regular.eps _).congr
    exact fun w => ⟨fun h => ⟨fun _ => 0,by simp [Meets],h⟩,fun ⟨_,_,e⟩ => e⟩
  | succ n ih =>
    apply ((ih (fun i l => reg i (by omega))).join (reg n (by omega))).congr
    intro w
    constructor
    · rintro ⟨_,_,⟨x,a,rfl⟩,⟨z,b,rfl⟩,rfl⟩
      let y : Seq := fun i => if i = n then z else x i
      have e : enc n x = enc n y := enc_ext (by
        intro i l; simp [y,Nat.ne_of_lt l])
      refine ⟨y,?_,by rw [enc_step,e]; simp [y]⟩
      intro i l
      by_cases h : i = n
      · subst i; simpa [y] using b
      · simpa [y,h] using a i (by omega)
    · rintro ⟨x,a,rfl⟩
      exact ⟨_,_,⟨x,fun i l => a i (by omega),rfl⟩,⟨x n,a n (by omega),rfl⟩,enc_step n x⟩

theorem Regular.format (n : Nat) (reg : ∀ i, i < n → Regular (slot i (R i))) :
    Regular (encoded n (Meets n R)) := by
  apply (Regular.prefixes n reg).congr
  intro w
  constructor
  · rintro ⟨x,a,rfl⟩
    exact ⟨wrap n x,wrap_period _ _,fun i l => by simpa [wrap,Nat.mod_eq_of_lt l] using a i l,
      enc_ext (fun _ l => by simp [wrap,Nat.mod_eq_of_lt l])⟩
  · exact fun ⟨x,_,a,e⟩ => ⟨x,a,e⟩

theorem canonical (n : Nat) : Regular (encoded n (fun _ => True)) := by
  apply (Regular.format (R := fun _ _ => True) n (fun i _ => Regular.any i)).congr
  simp [encoded,Meets]

theorem CF.congr (eq : ∀ x, Period n x → (P x ↔ Q x)) (h : CF n P) : CF n Q := by
  refine CFL.congr h ?_
  intro w
  exact exists_congr fun x => and_congr_right (fun per => and_congr_left (fun _ => eq x per))

theorem CF.union {F : α → Test} (finite : Enumerated α) (h : ∀ i, CF n (F i)) :
    CF n (fun x => ∃ i, F i x) := by
  apply (CFL.union (L := fun i => encoded n (F i)) finite h).congr
  intro w
  exact ⟨fun ⟨i,x,p,q,e⟩ => ⟨x,p,⟨i,q⟩,e⟩,fun ⟨x,p,⟨i,q⟩,e⟩ => ⟨i,x,p,q,e⟩⟩

theorem CF.filter (h : CF n P) (pos : 0 < n) (reg : ∀ i, i < n → Regular (slot i (R i))) :
    CF n (fun x => Meets n R x ∧ P x) := by
  apply (CFL.filter h (Regular.format n reg)).congr
  intro w
  constructor
  · rintro ⟨⟨x,p,q,rfl⟩,⟨y,t,u,e⟩⟩
    obtain rfl := enc_unique pos p t e
    exact ⟨x,p,⟨u,q⟩,rfl⟩
  · rintro ⟨x,p,⟨u,q⟩,rfl⟩
    exact ⟨⟨x,p,q,rfl⟩,⟨x,p,u,rfl⟩⟩

theorem CF.restrict (pos : 0 < n) (h : CF n P) (v : Seq) :
    CF n (fun x => profile n x = profile n v ∧ P x) := by
  apply CF.congr _ (h.filter (R := fun i z => z.sign = (v i).sign) pos
    (fun i _ => Regular.sign i (v i)))
  intro x _
  apply and_congr_left
  intro _
  constructor
  · intro a
    exact List.map_congr_left (fun i m => a _ (List.mem_range.mp m))
  · intro e i l
    exact sample_eq (f := signs x) (g := signs v) e l

end PR034V9
