import Mathlib

def wishpool_target_prop : Prop := (
∀ n : ℕ, 1 ≤ n → (Nat.IsCarmichael (2^n * 3^6 + 1) ↔ n = 6)
)
