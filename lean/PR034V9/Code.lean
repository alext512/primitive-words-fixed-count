import PR034V9.Branch
import PR034V9.Enumeration

/-! A bounded natural code for every structural branch at a fixed
length. Branches include functions, so the proof checks that the
bounded samples determine those functions at every index. -/

namespace PR034V9
namespace Branch
variable {T : Labels} {n i p : Nat}

def cap (T : Labels) (n : Nat) := n + T.length + n*(48+4*n) + 2

def code (e : Branch T n) : List (List Nat) :=
  [e.z.ps,[e.z.h,e.z.s],e.ds,e.js,e.z.a.chosen,
   sample n (fun i => (e.z.a.w i).toNat),
   sample n (fun i => (-e.z.a.w i).toNat),
   sample n (fun i => (e.z.a.mark i).toNat)]

theorem size_le (e : Branch T n) : size e.z.ps ≤ n :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ e.shape.hp) (Nat.le_of_eq e.shape.length.symm)

theorem height_le (e : Branch T n) : e.z.h ≤ n :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ e.shape.primes.pos)
    (Nat.le_of_eq e.shape.length.symm)

theorem budget_le (e : Branch T n) : budget e.z.ps ≤ cap T n := by
  have t := e.size_le
  have b : budget e.z.ps ≤ n*(48+4*n) :=
    Nat.mul_le_mul t (by omega)
  unfold cap
  omega

theorem code_bound (e : Branch T n) :
    code e ∈ words (words (List.range (cap T n + 1)) (cap T n)) 8 := by
  let k := cap T n
  let U := words (List.range (k+1)) k
  have kn : n ≤ k := by unfold k cap; omega
  have t : T.length ≤ k := by unfold k cap; omega
  have two : 2 ≤ k := by unfold k cap; omega
  have ps := e.shape
  have h := e.height_le
  have l := ps.anchor
  have a := Stage.label_length ps.primes.unique ps.sub
  have b := Stage.label_length ps.valid.primes.unique ps.valid.sub
  have label (p : Nat) (m : p ∈ e.z.ps) : p ∈ List.range (k+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans
      (Nat.le_of_dvd ps.primes.pos (mem_divides m)) (Nat.le_trans e.size_le kn)))
  have one : e.z.ps ∈ U := words_mem (by omega) label
  have dims : [e.z.h,e.z.s] ∈ U := by
    refine words_mem two ?_
    intro r m
    simp at m
    apply List.mem_range.mpr
    omega
  have levels : e.ds ∈ U := by
    refine words_mem (Nat.le_trans ps.bound t) ?_
    intro r m
    have := Nat.le_of_dvd ps.hp (ps.levels.1 _ m).2
    exact List.mem_range.mpr (by omega)
  have gaps' : e.js ∈ U := by
    have := e.ordered.limit
    refine words_mem (by omega) ?_
    intro r m
    have := e.ordered.bound _ m
    exact List.mem_range.mpr (by omega)
  have selected : e.z.a.chosen ∈ U :=
    words_mem (by omega) (fun _ m => label _ (ps.valid.sub m))
  have bd (i : Nat) : (e.z.a.w i).natAbs ≤ k := Nat.le_trans (ps.valid.finite i) e.budget_le
  have plus : sample n (fun i => (e.z.a.w i).toNat) ∈ U :=
    sample_mem kn (fun i => by have := bd i; omega)
  have minus : sample n (fun i => (-e.z.a.w i).toNat) ∈ U :=
    sample_mem kn (fun i => by have := bd i; omega)
  have bit : sample n (fun i => (e.z.a.mark i).toNat) ∈ U :=
    sample_mem kn (fun i => by cases e.z.a.mark i <;> simp [Bool.toNat] <;> omega)
  apply words_mem (Nat.le_refl 8)
  intro x m
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at m
  change x ∈ U
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem determine (e g : Branch T n) (eq : code e = code g) : e = g := by
  simp only [code,List.cons.injEq,and_true] at eq
  obtain ⟨same,⟨he,se⟩,ds,js,ch,pl,mi,op⟩ := eq
  have ww : e.z.a.w = g.z.a.w := by
    funext j
    have l := Nat.lt_of_lt_of_le (Nat.mod_lt j e.shape.primes.pos) e.size_le
    have u := sample_eq pl l
    have v := sample_eq mi l
    have r := g.shape.valid.wcycle
    rw [← same] at r
    simp only [e.shape.valid.wcycle.modulo j,r.modulo j] at u v
    omega
  have oo : e.z.a.mark = g.z.a.mark := by
    funext j
    have l := Nat.lt_of_lt_of_le (Nat.mod_lt j e.shape.primes.pos) e.size_le
    have u := sample_eq op l
    have r := g.shape.valid.ocycle
    rw [← same] at r
    simp only [e.shape.valid.ocycle.modulo j,r.modulo j] at u
    cases a : e.z.a.mark j <;> cases b : g.z.a.mark j <;> simp [a,b] at u ⊢
  cases e with
  | mk z d j _ _ =>
    cases g with
    | mk z' d' j' _ _ =>
      rcases z with ⟨_,_,_,⟨_,_,_⟩⟩
      rcases z' with ⟨_,_,_,⟨_,_,_⟩⟩
      dsimp only at same he se ds js ch ww oo
      subst_vars
      rfl

theorem finite (T : Labels) (n : Nat) : Enumerated (Branch T n) :=
  Enumerated.of_code _ code code_bound determine

end Branch

end PR034V9
