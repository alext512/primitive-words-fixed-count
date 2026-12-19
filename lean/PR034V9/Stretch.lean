import PR034V9.Seven

/-! Split the last column of a balanced seed family, preserving
its maximum when the last column is strictly below that maximum. -/

namespace PR034V9
variable {w : Seed} {s c p : Nat} {K : Int}

def stretch (s c : Nat) (w : Seed) : Seed :=
  fun n j => if j < s then (c : Int)*w n j else w n s

theorem Mix.stretch (h : Mix w (s+1) p) (c : Nat) : Mix (PR034V9.stretch s c w) (s+c) p := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,fun n j _ => ?_⟩
  by_cases a : j < s
  · simp only [PR034V9.stretch,if_pos a,total_left,hg n j (by omega),Int.mul_zero]
  · simp only [PR034V9.stretch,if_neg a,hg n s (by omega)]

theorem Rows.stretch (h : Rows w (s+1) K) (small : ∀ n, w n s < K) (cp : 0 < c) :
    Rows (PR034V9.stretch s c w) (s+c) ((c : Int)*K) := by
  have pos : 0 < (c : Int) := by omega
  have nn := Int.le_of_lt pos
  constructor
  · exact Int.mul_pos pos h.scale
  · intro n
    have e := h.sum n
    rw [total_step] at e
    have first : total s (PR034V9.stretch s c w n) = (c : Int)*total s (w n) := by
      rw [← total_left]
      exact total_ext (fun j l => by simp [PR034V9.stretch,l])
    have rest : total c (fun j => PR034V9.stretch s c w n (s+j)) = (c : Int)*w n s := by
      rw [← total_const]
      exact total_ext (fun j _ => by simp [PR034V9.stretch,show ¬ s+j < s by omega])
    rw [total_join,first,rest,← Int.mul_add,e,Int.mul_zero]
  · intro n j _
    unfold PR034V9.stretch
    split
    next hj =>
      obtain ⟨live,le⟩ := h.bounds n j (by omega)
      exact ⟨Int.mul_ne_zero (by omega) live,Int.mul_le_mul_of_nonneg_left le nn⟩
    next =>
      have le : 1*K ≤ (c : Int)*K :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt h.scale)
      rw [Int.one_mul] at le
      exact ⟨(h.bounds n s (by omega)).1,Int.le_trans (Int.le_of_lt (small n)) le⟩
  · intro n
    obtain ⟨j,l,e⟩ := h.high n
    have short : j < s := by
      have := small n
      by_cases a : j = s
      · subst j; omega
      omega
    exact ⟨j,by omega,by rw [PR034V9.stretch,if_pos short,e]⟩

end PR034V9
