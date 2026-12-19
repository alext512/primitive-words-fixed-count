import PR034V9.Seed

/-! Reduce the checks for periodic seed families to bounded ranges. -/

namespace PR034V9

def auditRows (w : Seed) (q t : Nat) (K : Int) : Bool :=
  (List.range t).all fun n =>
    decide (total q (w n) = 0) &&
    (List.range q).all (fun j => decide (w n j ≠ 0 ∧ w n j ≤ K)) &&
    (List.range q).any (fun j => decide (w n j = K))

def auditMix (w : Seed) (q t r d : Nat) : Bool :=
  (List.range t).all fun n =>
    (List.range q).all fun j => decide (total r (fun i => w (n+i*d) j) = 0)

variable {w : Seed} {q t r d : Nat} {K : Int}

theorem rows_of_check (cyc : Period t w) (pos : 0 < t) (scale : 0 < K)
    (test : auditRows w q t K = true) : Rows w q K := by
  simp only [auditRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true] at test
  have h (n : Nat) := test (n%t) (Nat.mod_lt n pos)
  simp only [cyc.modulo] at h
  exact ⟨scale,fun a => (h a).1.1,fun a => (h a).1.2,fun a => (h a).2⟩

theorem mix_of_check (cyc : Period t w) (pos : 0 < t)
    (test : auditMix w q t r d = true) : Mix w q r := by
  simp only [auditMix,List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  refine ⟨fun i => i*d,fun n j hj => ?_⟩
  have h := test (n%t) (Nat.mod_lt n pos) j hj
  refine (total_ext (g := fun i => w (n%t+i*d) j) ?_).trans h
  intro i _
  dsimp only
  rw [show w (n%t+i*d) = w (n+i*d) from (cyc.offset (i*d)).modulo n]

end PR034V9
