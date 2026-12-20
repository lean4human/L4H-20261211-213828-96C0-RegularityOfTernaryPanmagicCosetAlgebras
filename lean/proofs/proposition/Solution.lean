import Target
import Proof

open Panmagic96C0

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro p hp hp5
  let _ : Fact p.Prime := ⟨hp⟩
  intro a ha
  refine ⟨rMat (realEig a), rMat (fun t => (realEig a t)⁻¹),
    real_eig_inv a, mul_eq_one_comm.mp (real_eig_inv a), real_flip a, real_shift a, ?_⟩
  intro A
  exact real_reg a ha hp5 A
