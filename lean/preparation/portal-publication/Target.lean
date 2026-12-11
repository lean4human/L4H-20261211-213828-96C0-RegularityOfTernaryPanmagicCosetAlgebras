import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p), 5 < p →
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ a : ZMod p, a ^ 2 = -1 →
      let permMatrix : (ZMod p → ZMod p) → Matrix (ZMod p) (ZMod p) ℝ :=
        fun f i j => if i = f j then 1 else 0
      let flip := permMatrix (fun j => 1 - j)
      let shift := permMatrix (fun j => j + 1)
      let allOnes : Matrix (ZMod p) (ZMod p) ℝ := fun _ _ => 1
      let generators : Set (Matrix (ZMod p) (ZMod p) ℝ) :=
        {P | ∃ b : ZMod p,
          P = permMatrix (fun j => a * j + b) ∨
          P = permMatrix (fun j => -a * j + b)}
      ∃ Q QInv : Matrix (ZMod p) (ZMod p) ℝ,
        Q * QInv = 1 ∧ QInv * Q = 1 ∧
        Q * flip = flip * Q ∧ Q * shift = shift * Q ∧
        ∀ A : Matrix (ZMod p) (ZMod p) ℝ,
          A ∈ Submodule.span ℝ generators ↔
            ∃ c : ℝ, A * Q + Q * A = c • allOnes
