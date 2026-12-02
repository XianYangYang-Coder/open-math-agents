import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2

open CollatzConjecture

-- Compute a witness for each starting value, then check it in Lean's kernel.
private def stoppingCount : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 1 then 0 else stoppingCount fuel (collatzStep n) + 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2.H1 := by
  have verified : ∀ i : Fin 1000, 0 < i.val →
      (collatzStep^[stoppingCount 178 i.val]) i.val = 1 := by decide +kernel
  intro n hn hmax
  exact ⟨stoppingCount 178 n, verified ⟨n, hmax⟩ hn⟩
