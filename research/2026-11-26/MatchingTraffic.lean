import MatchingDialogue

namespace Alexrollo64.MatchingTraffic
open MatchingDialogue

def capacity : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^n

theorem ceiling (s : List Turn) : slots s ≤ capacity s.length := by
  induction s with
  | nil => exact Nat.le_refl 0
  | cons t s ih =>
    cases h : s.length with
    | zero =>
      have hs : s = [] := List.length_eq_zero_iff.mp h
      subst s
      cases t <;> decide
    | succ n =>
      rw [h] at ih
      change slots s ≤ 2^n at ih
      have pos : 0 < 2^n := Nat.pow_pos (by decide)
      cases t <;> simp only [List.length_cons,h,capacity,pow_succ,slots] <;> omega

/-- All address bits first; the last bit gives the answer. -/
def optimal : ℕ → List Turn
  | 0 => []
  | n+1 => List.replicate n .toBlock ++ [.fromBlock]

theorem attain (n : ℕ) : slots (List.replicate n .toBlock ++ [.fromBlock]) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,slots,ih,pow_succ,Nat.mul_comm 2]

theorem exact_traffic {k l pad bits : ℕ} :
    (∃ s, s.length = bits ∧ Solves k l pad s) ↔ k*l ≤ capacity bits := by
  constructor
  · rintro ⟨s,rfl,solves⟩
    exact (necessary solves).trans (ceiling s)
  · intro h
    refine ⟨optimal bits,?_,sufficient ?_⟩
    · cases bits <;> simp [optimal]
    · cases bits with
      | zero => exact h
      | succ n => simpa only [optimal,attain,capacity] using h

/-- A 64-cell block can be queried with seven one-bit transmissions.
No fixed schedule of six transmissions suffices for this family of tests. -/
theorem example64 (pad : ℕ) :
    (∃ s, s.length = 7 ∧ Solves 8 8 pad s) ∧ ¬∃ s, s.length = 6 ∧ Solves 8 8 pad s := by
  rw [exact_traffic,exact_traffic]
  decide

end Alexrollo64.MatchingTraffic
#print axioms Alexrollo64.MatchingTraffic.exact_traffic
