import PR034V9.Certificate

/-! A small language interface. All vector operations are indexed by
fixed positive lengths. Extensional equality is on actual periodic
representatives. The pullback uses successive nonempty intervals and
a single nonzero multiplier for each output slot. -/

namespace PR034V9

abbrev Test := Seq → Prop
abbrev ClassOf := Nat → Test → Prop

def wrap {α : Sort u} (n : Nat) (f : Nat → α) := fun i => f (i%n)
def rot (s : Nat) (x : Seq) : Seq := fun i => x (i+s)

def profile (n : Nat) (x : Seq) := sample n (signs x)

structure Grouping (n m : Nat) where
  cut : Nat → Nat
  start : cut 0 = 0
  stop : cut m = n
  grow : ∀ i, i < m → cut i < cut (i+1)

def Grouping.apply {n m : Nat} (g : Grouping n m) (w : Seq) (x : Seq) : Seq :=
  wrap m (fun i => win x (g.cut i) (g.cut (i+1)-g.cut i) * w i)

structure Laws (F : ClassOf) : Prop where
  congr : ∀ {n} {P Q : Test}, (∀ x, Period n x → (P x ↔ Q x)) → F n P → F n Q
  positive : ∀ {n}, 0 < n → F n (fun x => 0 < total n x)
  union : ∀ {α : Type} {n} {P : α → Test}, 0 < n → Enumerated α →
    (∀ i, F n (P i)) → F n (fun x => ∃ i, P i x)
  restrict : ∀ {n P}, 0 < n → F n P → ∀ v, F n (fun x => profile n x = profile n v ∧ P x)
  rotate : ∀ {n P}, 0 < n → F n P → ∀ s, s < n → F n (fun x => P (rot s x))
  pull : ∀ {n m P}, 0 < n → 0 < m → F m P → ∀ (g : Grouping n m) (w : Seq),
    (∀ i, i < m → w i ≠ 0) → F n (fun x => P (g.apply w x))

variable {n m k i : Nat} {x y : Seq} {α : Sort u} {f g : Nat → α}

theorem wrap_period (n : Nat) (f : Nat → α) : Period n (wrap n f) := by
  intro i
  simp [wrap]

theorem Period.initial (a : Period n f) (b : Period n g)
    (pos : 0 < n) (eq : ∀ i, i < n → f i = g i) : f = g := by
  funext i
  exact (a.modulo i).symm.trans ((eq _ (Nat.mod_lt i pos)).trans (b.modulo i))

theorem profile_eq (a : Period n x) (b : Period n y) (pos : 0 < n)
    (h : profile n x = profile n y) : signs x = signs y :=
  a.signs.initial b.signs pos (fun _ l => sample_eq h l)

theorem Grouping.eq_out (g : Grouping n m) (w : Seq)
    (pos : 0 < m) (cyc : Period m y)
    (h : ∀ i, i < m → y i = win x (g.cut i) (g.cut (i+1)-g.cut i) * w i) :
    g.apply w x = y := by
  apply (wrap_period _ _).initial cyc pos
  intro i l
  simp only [wrap,Nat.mod_eq_of_lt l,h i l]

def Along (F : ClassOf) (n m : Nat) (Y : Seq → Seq) (P : Test) : Prop :=
  ∃ R, F m R ∧ ∀ x, Period n x → (P x ↔ R (Y x))

namespace Along
variable {F : ClassOf} {P : Test} {Y Z : Seq → Seq}

theorem pull (laws : Laws F) (a : Along F n m Y P) (kp : 0 < k) (mp : 0 < m)
    (e : Grouping k m) (w : Seq) (live : ∀ i, i < m → w i ≠ 0)
    (eq : ∀ x, Period n x → e.apply w (Z x) = Y x) : Along F n k Z P := by
  obtain ⟨R,r,h⟩ := a
  exact ⟨_,laws.pull kp mp r e w live,fun x c => by rw [eq x c]; exact h x c⟩

theorem observe (laws : Laws F) (a : Along F n m Y P) (mp : 0 < m) (v : Seq) :
    Along F n m Y (fun x => profile m (Y x) = profile m (Y v) ∧ P x) := by
  obtain ⟨R,r,h⟩ := a
  exact ⟨_,laws.restrict mp r (Y v),fun _ c => and_congr_right (fun _ => h _ c)⟩

theorem congr (a : Along F n m Y P) {Q : Test} (eq : ∀ x, Period n x → (P x ↔ Q x)) :
    Along F n m Y Q := by
  obtain ⟨R,r,h⟩ := a
  exact ⟨R,r,fun x c => (eq x c).symm.trans (h x c)⟩

theorem start (laws : Laws F) {s : Nat} (a : Along F n n (rot s) P)
    (np : 0 < n) (l : s < n) : F n P := by
  obtain ⟨R,r,h⟩ := a
  exact laws.congr (fun x c => (h x c).symm) (laws.rotate np r s l)

end Along

end PR034V9
