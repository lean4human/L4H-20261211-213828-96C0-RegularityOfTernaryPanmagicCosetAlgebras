import Mathlib


namespace Panmagic96C0

variable {p : ℕ} [Fact p.Prime]

noncomputable def pairCode (t : ZMod p) : ℕ := min t.val (-t).val

theorem pairCode_neg (t : ZMod p) : pairCode (-t) = pairCode t := by
  simp [pairCode, min_comm]

theorem pairCode_eq_iff (s t : ZMod p) : pairCode s = pairCode t ↔ s = t ∨ s = -t := by
  constructor
  · intro h
    unfold pairCode at h
    rcases min_choice s.val (-s).val with hs | hs <;>
      rcases min_choice t.val (-t).val with ht | ht <;> rw [hs, ht] at h
    · exact Or.inl (ZMod.val_injective p h)
    · exact Or.inr (ZMod.val_injective p h)
    · exact Or.inr (by have h' := ZMod.val_injective p h; rw [← h', neg_neg])
    · exact Or.inl (neg_injective (ZMod.val_injective p h))
  · rintro (rfl | rfl)
    · rfl
    · exact pairCode_neg _

noncomputable def eigenvalue (a t : ZMod p) : ℤ :=
  if t = 0 then (p : ℤ) + 1
  else if pairCode t < pairCode (a*t) then (pairCode t : ℤ) + 1
  else -((pairCode (a*t) : ℤ) + 1)

theorem eigenvalue_neg (a t : ZMod p) : eigenvalue a (-t) = eigenvalue a t := by
  simp [eigenvalue, pairCode_neg, mul_neg]

theorem eigenvalue_ne_zero (a t : ZMod p) : eigenvalue a t ≠ 0 := by
  unfold eigenvalue
  split_ifs <;> omega

theorem eigenvalue_mul (a t : ZMod p) (ha : a^2 = -1) (hp : 5 < p) (ht : t ≠ 0) :
    eigenvalue a (a*t) = -eigenvalue a t := by
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at ha; exact one_ne_zero (neg_eq_zero.mp ha.symm)
  have hat : a*t ≠ 0 := mul_ne_zero ha0 ht
  have haa : a*(a*t) = -t := by rw [← mul_assoc, ← pow_two, ha, neg_one_mul]
  have hn : pairCode t ≠ pairCode (a*t) := by
    intro h
    rcases (pairCode_eq_iff _ _).mp h with h | h
    · have h1 : a = 1 := by apply (mul_right_cancel₀ ht); simpa using h.symm
      rw [h1, one_pow] at ha
      have h2 : (2 : ZMod p) = 0 := by linear_combination ha
      have h3 := congrArg ZMod.val h2
      rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h3
      omega
    · have h1 : a = -1 := by apply (mul_right_cancel₀ ht); simpa [neg_mul] using congrArg Neg.neg h.symm
      rw [h1] at ha
      have h2 : (2 : ZMod p) = 0 := by linear_combination ha
      have h3 := congrArg ZMod.val h2
      rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h3
      omega
  unfold eigenvalue
  rw [ite_eq_right ht, ite_eq_right hat, haa, pairCode_neg]
  rcases lt_or_gt_of_ne hn with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h)]
  · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, neg_neg]

theorem pairCode_lt (t : ZMod p) : pairCode t < p := by
  exact lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt t)

theorem eigenvalue_abs (a t : ZMod p) (ht : t ≠ 0) :
    (eigenvalue a t).natAbs = min (pairCode t) (pairCode (a*t)) + 1 := by
  unfold eigenvalue
  rw [ite_eq_right ht]
  split_ifs with h
  · rw [min_eq_left (le_of_lt h)]
    omega
  · rw [min_eq_right (le_of_not_gt h)]
    omega

theorem eigenvalue_opposite (a s t : ZMod p) (ha : a^2 = -1) (hp : 5 < p) :
    eigenvalue a s + eigenvalue a t = 0 ↔ t ≠ 0 ∧ (s = a*t ∨ s = -(a*t)) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at ha; exact one_ne_zero (neg_eq_zero.mp ha.symm)
  constructor
  · intro h
    have habs : (eigenvalue a s).natAbs = (eigenvalue a t).natAbs := by omega
    have hbound (u : ZMod p) (hu : u ≠ 0) : (eigenvalue a u).natAbs ≤ p := by
      rw [eigenvalue_abs a u hu]
      have hh := pairCode_lt u
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (min_le_left _ _) hh)
    have hzero : (eigenvalue a 0).natAbs = p+1 := by simp [eigenvalue]; omega
    have ht : t ≠ 0 := by
      intro ht
      subst t
      by_cases hs : s = 0
      · subst s; have := eigenvalue_ne_zero a (0 : ZMod p); omega
      · have hb := hbound s hs; rw [hzero] at habs; omega
    have hs : s ≠ 0 := by
      intro hs; subst s; have hb := hbound t ht; rw [hzero] at habs; omega
    rw [eigenvalue_abs a s hs, eigenvalue_abs a t ht] at habs
    have hm : min (pairCode s) (pairCode (a*s)) = min (pairCode t) (pairCode (a*t)) := by omega
    have haa (u : ZMod p) : a*(a*u) = -u := by rw [← mul_assoc, ← pow_two, ha, neg_one_mul]
    have hsame : s = t ∨ s = -t ∨ s = a*t ∨ s = -(a*t) := by
      rcases min_choice (pairCode s) (pairCode (a*s)) with h1 | h1 <;>
        rcases min_choice (pairCode t) (pairCode (a*t)) with h2 | h2 <;> rw [h1,h2] at hm
      · rcases (pairCode_eq_iff _ _).mp hm with h' | h' <;> tauto
      · rcases (pairCode_eq_iff _ _).mp hm with h' | h' <;> tauto
      · rcases (pairCode_eq_iff _ _).mp hm with h' | h'
        · have hh := congrArg (a * ·) h'; rw [haa] at hh; exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.mp hh)))
        · have hh := congrArg (a * ·) h'; rw [haa, mul_neg] at hh; exact Or.inr (Or.inr (Or.inl (neg_injective hh)))
      · rcases (pairCode_eq_iff _ _).mp hm with h' | h'
        · exact Or.inl (mul_left_cancel₀ ha0 h')
        · exact Or.inr (Or.inl (mul_left_cancel₀ ha0 (by simpa [mul_neg] using h')))
    refine ⟨ht, ?_⟩
    rcases hsame with h' | h' | h' | h'
    · subst s; have := eigenvalue_ne_zero a t; omega
    · subst s; rw [eigenvalue_neg] at h; have := eigenvalue_ne_zero a t; omega
    · exact Or.inl h'
    · exact Or.inr h'
  · rintro ⟨ht, rfl | rfl⟩
    · rw [eigenvalue_mul a t ha hp ht]; omega
    · rw [eigenvalue_neg, eigenvalue_mul a t ha hp ht]; omega

end Panmagic96C0


namespace Panmagic96C0

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

noncomputable def F : Matrix (ZMod p) (ZMod p) ℂ := fun i j => ZMod.stdAddChar (i*j)

noncomputable def G : Matrix (ZMod p) (ZMod p) ℂ := fun i j => (p : ℂ)⁻¹ * ZMod.stdAddChar (-(i*j))

theorem char_sum (a : ZMod p) : ∑ j : ZMod p, ZMod.stdAddChar (a*j) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

theorem F_G : F * (G : Matrix (ZMod p) (ZMod p) ℂ) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, F, G]
  have hsum : (∑ k : ZMod p, ZMod.stdAddChar (i*k) * ((p : ℂ)⁻¹ * ZMod.stdAddChar (-(k*j)))) =
      (p : ℂ)⁻¹ * ∑ k : ZMod p, ZMod.stdAddChar ((i-j)*k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← mul_assoc, mul_comm (ZMod.stdAddChar (i*k)) _, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [hsum, char_sum]
  split_ifs with h
  · have hij : i = j := by linear_combination h
    subst j; simp [NeZero.ne p]
  · have hij : i ≠ j := by intro h'; subst j; simp at h
    simp [hij]

theorem G_F : G * (F : Matrix (ZMod p) (ZMod p) ℂ) = 1 := mul_eq_one_comm.mp F_G

theorem char_conj (t : ZMod p) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle t)).symm

end Panmagic96C0


namespace Panmagic96C0

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

noncomputable def qMat (v : ZMod p → ℂ) : Matrix (ZMod p) (ZMod p) ℂ := F * diagonal v * G

theorem qMat_apply (v : ZMod p → ℂ) (i j : ZMod p) :
    qMat v i j = (p : ℂ)⁻¹ * ∑ t : ZMod p, v t * ZMod.stdAddChar ((i-j)*t) := by
  unfold qMat
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, F, G]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h : (i-j)*k = i*k + -(k*j) := by ring
  rw [h, AddChar.map_add_eq_mul]
  ring

theorem qMat_conj (v : ZMod p → ℝ) (hev : ∀ t, v (-t) = v t) (i j : ZMod p) :
    star (qMat (fun t => (v t : ℂ)) i j) = qMat (fun t => (v t : ℂ)) i j := by
  simp only [qMat_apply]
  change (starRingEnd ℂ) _ = _
  simp only [map_mul, map_inv₀, map_natCast, map_sum, Complex.conj_ofReal]
  simp only [← Complex.star_def, char_conj]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ ?_
  intro t
  simp [hev, mul_neg]

noncomputable def rMat (v : ZMod p → ℝ) : Matrix (ZMod p) (ZMod p) ℝ :=
  fun i j => (qMat (fun t => (v t : ℂ)) i j).re

theorem rMat_cast (v : ZMod p → ℝ) (hev : ∀ t, v (-t) = v t) :
    (rMat v).map Complex.ofReal = qMat (fun t => (v t : ℂ)) := by
  ext i j
  have h := qMat_conj v hev i j
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext <;> simp [rMat]
  linarith

theorem qMat_mul (v w : ZMod p → ℂ) : qMat v * qMat w = qMat (fun t => v t * w t) := by
  simp only [qMat, mul_assoc]
  rw [← mul_assoc G F, G_F, one_mul, ← mul_assoc (diagonal v), diagonal_mul_diagonal]

theorem qMat_one : qMat (fun _ : ZMod p => (1 : ℂ)) = 1 := by
  simp [qMat, F_G]

theorem qMat_inv (v : ZMod p → ℂ) (hv : ∀ t, v t ≠ 0) :
    qMat v * qMat (fun t => (v t)⁻¹) = 1 := by
  rw [qMat_mul]
  simp [hv, qMat_one]

end Panmagic96C0


namespace Panmagic96C0

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

noncomputable def pm (f : ZMod p → ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun i j => if i = f j then 1 else 0

theorem mul_pm (M : Matrix (ZMod p) (ZMod p) ℂ) (f : ZMod p → ZMod p) (i j : ZMod p) :
    (M * pm f) i j = M i (f j) := by
  simp [Matrix.mul_apply, pm, mul_ite]

theorem pm_mul (M : Matrix (ZMod p) (ZMod p) ℂ) (f : ZMod p ≃ ZMod p) (i j : ZMod p) :
    (pm f * M) i j = M (f.symm i) j := by
  simp only [Matrix.mul_apply, pm, ite_mul, one_mul, zero_mul]
  have h (k : ZMod p) : i = f k ↔ k = f.symm i := by
    constructor
    · intro h; rw [h, f.symm_apply_apply]
    · intro h; rw [h, f.apply_symm_apply]
  simp [h]

theorem qMat_shift (v : ZMod p → ℂ) : qMat v * pm (fun j => j+1) = pm (fun j => j+1) * qMat v := by
  ext i j
  let e : ZMod p ≃ ZMod p := Equiv.addRight 1
  change (qMat v * pm e) i j = (pm e * qMat v) i j
  rw [mul_pm, pm_mul, qMat_apply, qMat_apply]
  have h : i-e j = e.symm i-j := by
    simp only [e, Equiv.addRight_symm_apply]
    change i-(j+1) = i + -1 - j
    ring
  rw [h]

theorem qMat_flip (v : ZMod p → ℂ) (hev : ∀ t, v (-t) = v t) :
    qMat v * pm (fun j => 1-j) = pm (fun j => 1-j) * qMat v := by
  ext i j
  let e : ZMod p ≃ ZMod p := ⟨fun j => 1-j, fun j => 1-j, by intro x; ring, by intro x; ring⟩
  change (qMat v * pm e) i j = (pm e * qMat v) i j
  rw [mul_pm, pm_mul, qMat_apply, qMat_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ ?_
  intro t
  rw [Equiv.neg_apply, hev]
  congr 2
  change (i-(1-j))*t = (1-i-j)*(-t)
  ring

noncomputable def spectral (M : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (ZMod p) (ZMod p) ℂ := G * M * F

theorem spectral_affine (a b i j : ZMod p) :
    spectral (pm (fun t => a*t+b)) i j = if j = i*a then ZMod.stdAddChar (-(i*b)) else 0 := by
  unfold spectral
  rw [Matrix.mul_apply]
  simp only [mul_pm, F, G]
  have hsum : (∑ k : ZMod p, ((p : ℂ)⁻¹ * ZMod.stdAddChar (-(i*(a*k+b)))) * ZMod.stdAddChar (k*j)) =
      ((p : ℂ)⁻¹ * ZMod.stdAddChar (-(i*b))) * ∑ k : ZMod p, ZMod.stdAddChar ((j-i*a)*k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [hsum, char_sum]
  by_cases h : j = i*a
  · simp [h, NeZero.ne p, mul_comm]
  · have h' : j-i*a ≠ 0 := sub_ne_zero.mpr h
    simp [h,h']

end Panmagic96C0


namespace Panmagic96C0

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

noncomputable def spectralLin : Matrix (ZMod p) (ZMod p) ℂ →ₗ[ℂ] Matrix (ZMod p) (ZMod p) ℂ where
  toFun := spectral
  map_add' A B := by simp [spectral, mul_add, add_mul]
  map_smul' c A := by simp [spectral]

theorem spectral_injective : Function.Injective (spectral : Matrix (ZMod p) (ZMod p) ℂ → _) := by
  intro A B h
  have h' := congrArg (fun X => F*X*G) h
  have hs (X : Matrix (ZMod p) (ZMod p) ℂ) : F * spectral X * G = X := by
    unfold spectral
    rw [← mul_assoc F (G*X) F, ← mul_assoc F G X,
      F_G, one_mul, mul_assoc, F_G, mul_one]
  simpa only [hs] using h'

noncomputable def coeff (U : ZMod p → ℂ) (b : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ t : ZMod p, U t * ZMod.stdAddChar (t*b)

theorem coeff_sum (U : ZMod p → ℂ) (i : ZMod p) :
    ∑ b : ZMod p, coeff U b * ZMod.stdAddChar (-(i*b)) = U i := by
  have h := congrArg (fun M : Matrix (ZMod p) (ZMod p) ℂ => M.mulVec U) G_F
  have h' := congrFun h i
  simp only [← Matrix.mulVec_mulVec, one_mulVec] at h'
  change (G.mulVec (F.mulVec U)) i = U i at h'
  simpa [coeff, Matrix.mulVec, dotProduct, G, F, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h'

theorem spectral_sum_affine (a : ZMod p) (U : ZMod p → ℂ) (i j : ZMod p) :
    spectral (∑ b : ZMod p, coeff U b • pm (fun t => a*t+b)) i j =
      if j = i*a then U i else 0 := by
  change spectralLin (∑ b : ZMod p, coeff U b • pm (fun t => a*t+b)) i j = _
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ b : ZMod p, coeff U b * spectral (pm (fun t => a*t+b)) i j) = _
  simp only [spectral_affine]
  by_cases h : j = i*a
  · simpa [h] using coeff_sum U i
  · simp [h]

theorem span_repr (a : ZMod p) (A : Matrix (ZMod p) (ZMod p) ℂ)
    (hs : ∀ i j, j ≠ i*a → j ≠ i*(-a) → spectral A i j = 0)
    (ha : a ≠ 0) (hp : 5 < p) :
    ∃ c d : ZMod p → ℂ, A = (∑ b : ZMod p, c b • pm (fun t => a*t+b)) +
      (∑ b : ZMod p, d b • pm (fun t => -a*t+b)) := by
  let U : ZMod p → ℂ := fun i => spectral A i (i*a)
  let V : ZMod p → ℂ := fun i => if i = 0 then 0 else spectral A i (i*(-a))
  refine ⟨coeff U, coeff V, spectral_injective ?_⟩
  ext i j
  change spectral A i j = spectralLin (_ + _) i j
  simp only [map_add, Matrix.add_apply]
  change spectral A i j = spectral _ i j + spectral _ i j
  rw [spectral_sum_affine, spectral_sum_affine]
  by_cases h1 : j = i*a
  · by_cases h2 : j = i*(-a)
    · have hzero : i = 0 := by
        have h2a : (2 : ZMod p) ≠ 0 := by
          intro h; have h' := congrArg ZMod.val h
          rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h'
          omega
        have hprod : i*a*2 = 0 := by linear_combination h2-h1
        exact (mul_eq_zero.mp (mul_eq_zero.mp hprod |>.resolve_right h2a)).resolve_right ha
      rw [ite_eq_left h1, ite_eq_left h2]
      simp [U,V,hzero,h1]
    · rw [ite_eq_left h1, ite_eq_right h2]
      simp [U,h1]
  · by_cases h2 : j = i*(-a)
    · have hi : i ≠ 0 := by intro hi; simp [hi] at h1 h2; contradiction
      rw [ite_eq_right h1, ite_eq_left h2]
      simp [V,hi,h2]
    · rw [ite_eq_right h1, ite_eq_right h2, hs i j h1 h2, zero_add]

end Panmagic96C0


namespace Panmagic96C0

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

noncomputable def ones : Matrix (ZMod p) (ZMod p) ℂ := fun _ _ => 1

theorem spectral_ones (i j : ZMod p) : spectral ones i j = if i = 0 ∧ j = 0 then (p : ℂ) else 0 := by
  unfold spectral
  rw [Matrix.mul_apply]
  have h (k : ZMod p) : ((G * ones : Matrix (ZMod p) (ZMod p) ℂ)) i k = if i = 0 then 1 else 0 := by
    simp only [Matrix.mul_apply, ones, G, mul_one]
    rw [← Finset.mul_sum]
    simp only [← neg_mul, char_sum, neg_eq_zero]
    split_ifs <;> simp [NeZero.ne p]
  simp_rw [h, F, ite_mul, one_mul, zero_mul]
  by_cases hi : i = 0
  · simp [hi, mul_comm, char_sum]
  · simp [hi]

theorem spectral_qright (A : Matrix (ZMod p) (ZMod p) ℂ) (v : ZMod p → ℂ) :
    spectral (A * qMat v) = spectral A * diagonal v := by
  simp only [spectral, qMat]
  simp only [mul_assoc]
  rw [G_F, mul_one]

theorem spectral_qleft (A : Matrix (ZMod p) (ZMod p) ℂ) (v : ZMod p → ℂ) :
    spectral (qMat v * A) = diagonal v * spectral A := by
  simp only [spectral, qMat, ← mul_assoc]
  rw [G_F, one_mul]

theorem spectral_anti (A : Matrix (ZMod p) (ZMod p) ℂ) (v : ZMod p → ℂ) (i j : ZMod p) :
    spectral (A*qMat v+qMat v*A) i j = (v i + v j) * spectral A i j := by
  change spectralLin (_+_) i j = _
  rw [map_add, Matrix.add_apply]
  change spectral (A*qMat v) i j + spectral (qMat v*A) i j = _
  rw [spectral_qright, spectral_qleft, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

noncomputable def eig (a t : ZMod p) : ℂ := (eigenvalue a t : ℂ)

theorem eig_add_zero (a i j : ZMod p) (ha : a^2 = -1) (hp : 5 < p) :
    eig a i + eig a j = 0 ↔ i ≠ 0 ∧ (j = i*a ∨ j = i*(-a)) := by
  rw [add_comm]
  unfold eig
  rw [← Int.cast_add, Int.cast_eq_zero, eigenvalue_opposite a j i ha hp]
  simp [mul_comm]

theorem anti_support (a : ZMod p) (ha : a^2 = -1) (hp : 5 < p)
    (A : Matrix (ZMod p) (ZMod p) ℂ) :
    (∃ c : ℂ, A*qMat (eig a) + qMat (eig a)*A = c • ones) ↔
    (∀ i j, j ≠ i*a → j ≠ i*(-a) → spectral A i j = 0) := by
  constructor
  · rintro ⟨c,hc⟩ i j h1 h2
    have h := congrArg (fun X => spectral X i j) hc
    rw [spectral_anti] at h
    change (eig a i + eig a j) * spectral A i j = spectralLin (c • ones) i j at h
    rw [map_smul, Matrix.smul_apply] at h
    change (eig a i + eig a j) * spectral A i j = c * spectral ones i j at h
    rw [spectral_ones, ite_eq_right (by rintro ⟨rfl,rfl⟩; simp at h1), mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by intro h'; exact ((eig_add_zero a i j ha hp).mp h').2.elim h1 h2)
  · intro hs
    refine ⟨(eig a 0 + eig a 0)*spectral A 0 0 / (p : ℂ), spectral_injective ?_⟩
    ext i j
    rw [spectral_anti]
    change _ = spectralLin (_ • ones) i j
    rw [map_smul, Matrix.smul_apply]
    change _ = _ * spectral ones i j
    rw [spectral_ones]
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl,rfl⟩
      simp [NeZero.ne p]
    · rw [ite_eq_right h, mul_zero]
      by_cases h1 : j = i*a
      · have hi : i ≠ 0 := by intro hi; apply h; simp [hi,h1]
        rw [(eig_add_zero a i j ha hp).mpr ⟨hi,Or.inl h1⟩, zero_mul]
      · by_cases h2 : j = i*(-a)
        · have hi : i ≠ 0 := by intro hi; apply h; simp [hi,h2]
          rw [(eig_add_zero a i j ha hp).mpr ⟨hi,Or.inr h2⟩, zero_mul]
        · rw [hs i j h1 h2, mul_zero]

end Panmagic96C0


namespace Panmagic96C0

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

noncomputable def rPM (f : ZMod p → ZMod p) : Matrix (ZMod p) (ZMod p) ℝ :=
  fun i j => if i = f j then 1 else 0

noncomputable def rGen (a : ZMod p) : Set (Matrix (ZMod p) (ZMod p) ℝ) :=
  {P | ∃ b : ZMod p, P = rPM (fun j => a*j+b) ∨ P = rPM (fun j => -a*j+b)}

noncomputable def castMat : Matrix (ZMod p) (ZMod p) ℝ →+* Matrix (ZMod p) (ZMod p) ℂ :=
  Complex.ofRealHom.mapMatrix

theorem castMat_apply (A : Matrix (ZMod p) (ZMod p) ℝ) (i j : ZMod p) : castMat A i j = (A i j : ℂ) := rfl

theorem castMat_injective : Function.Injective (castMat : Matrix (ZMod p) (ZMod p) ℝ → _) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M => M i j) h)

theorem cast_rPM (f : ZMod p → ZMod p) : castMat (rPM f) = pm f := by
  ext i j
  by_cases h : i = f j <;> simp [castMat_apply, rPM, pm, h]

theorem cast_rMat (v : ZMod p → ℝ) (hev : ∀ t, v (-t) = v t) :
    castMat (rMat v) = qMat (fun t => (v t : ℂ)) := rMat_cast v hev

noncomputable def reMat : Matrix (ZMod p) (ZMod p) ℂ →ₗ[ℝ] Matrix (ZMod p) (ZMod p) ℝ where
  toFun A := A.map Complex.re
  map_add' A B := by ext i j; simp
  map_smul' c A := by ext i j; simp

theorem re_cast (A : Matrix (ZMod p) (ZMod p) ℝ) : reMat (castMat A) = A := by
  ext i j; simp [reMat, castMat_apply]

omit [Fact p.Prime] in
theorem re_scalar_pm (c : ℂ) (f : ZMod p → ZMod p) : reMat (c • pm f) = c.re • rPM f := by
  ext i j
  by_cases h : i = f j <;> simp [reMat, pm, rPM, h]

theorem support_span (a : ZMod p) (hp : 5 < p) (ha : a ≠ 0) (A : Matrix (ZMod p) (ZMod p) ℝ) :
    A ∈ Submodule.span ℝ (rGen a) ↔
      ∀ i j, j ≠ i*a → j ≠ i*(-a) → spectral (castMat A) i j = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem B hB =>
      rintro i j h1 h2
      rcases hB with ⟨b, rfl | rfl⟩ <;> rw [cast_rPM, spectral_affine]
      · exact ite_eq_right h1
      · exact ite_eq_right h2
    | zero => simp [spectral]
    | add B C _ _ hB hC =>
      intro i j h1 h2
      rw [map_add]
      change spectralLin (_ + _) i j = _
      rw [map_add, Matrix.add_apply]
      change spectral (castMat B) i j + spectral (castMat C) i j = _
      rw [hB i j h1 h2, hC i j h1 h2, zero_add]
    | smul c B _ hB =>
      intro i j h1 h2
      have hc : castMat (c • B) = (c : ℂ) • castMat B := by
        ext i j; simp [castMat_apply]
      rw [hc]
      change spectralLin (_ • _) i j = _
      rw [map_smul, Matrix.smul_apply]
      change _ • spectral (castMat B) i j = _
      rw [hB i j h1 h2, smul_zero]
  · intro h
    obtain ⟨c,d,hcd⟩ := span_repr a (castMat A) h ha hp
    have h' := congrArg reMat hcd
    rw [re_cast, map_add, map_sum, map_sum] at h'
    simp only [re_scalar_pm] at h'
    rw [h']
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro b _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,Or.inl rfl⟩)
    · apply Submodule.sum_mem
      intro b _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,Or.inr rfl⟩)

noncomputable def realEig (a t : ZMod p) : ℝ := (eigenvalue a t : ℝ)

theorem cast_eig (a : ZMod p) : castMat (rMat (realEig a)) = qMat (eig a) := by
  rw [cast_rMat]
  · congr 1
  · intro t; simp [realEig,eigenvalue_neg]

theorem cast_eig_inv (a : ZMod p) : castMat (rMat (fun t => (realEig a t)⁻¹)) = qMat (fun t => (eig a t)⁻¹) := by
  rw [cast_rMat]
  · congr 1
    funext t
    simp [realEig,eig]
  · intro t; simp [realEig,eigenvalue_neg]

theorem real_eig_inv (a : ZMod p) : rMat (realEig a) * rMat (fun t => (realEig a t)⁻¹) = 1 := by
  apply castMat_injective
  rw [map_mul, cast_eig, cast_eig_inv, map_one, qMat_inv]
  intro t
  unfold eig
  exact_mod_cast eigenvalue_ne_zero a t

theorem cast_ones (c : ℝ) : castMat (c • (fun _ _ : ZMod p => (1 : ℝ) : Matrix (ZMod p) (ZMod p) ℝ)) = (c : ℂ) • ones := by
  ext i j
  change ((c * 1 : ℝ) : ℂ) = c * 1
  simp

theorem real_reg (a : ZMod p) (ha : a^2 = -1) (hp : 5 < p) (A : Matrix (ZMod p) (ZMod p) ℝ) :
    A ∈ Submodule.span ℝ (rGen a) ↔ ∃ c : ℝ,
      A * rMat (realEig a) + rMat (realEig a) * A = c • (fun _ _ => 1) := by
  change _ ↔ ∃ c : ℝ, _ = c • (fun _ _ => 1 : Matrix (ZMod p) (ZMod p) ℝ)
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at ha; exact one_ne_zero (neg_eq_zero.mp ha.symm)
  rw [support_span a hp ha0, ← anti_support a ha hp]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c.re, castMat_injective ?_⟩
    rw [map_add, map_mul, map_mul, cast_eig, cast_ones, hc]
    have hh : castMat (A * rMat (realEig a) + rMat (realEig a) * A) = c • ones := by
      rw [map_add,map_mul,map_mul,cast_eig,hc]
    have hi := congrArg (fun M : Matrix (ZMod p) (ZMod p) ℂ => (M 0 0).im) hh
    simp [castMat_apply,ones] at hi
    have hc' : (c.re : ℂ) = c := by apply Complex.ext <;> simp [hi]
    rw [hc']
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    have h := congrArg castMat hc
    rw [map_add,map_mul,map_mul,cast_eig,cast_ones] at h
    exact h

theorem real_shift (a : ZMod p) : rMat (realEig a) * rPM (fun j => j+1) = rPM (fun j => j+1) * rMat (realEig a) := by
  apply castMat_injective
  simp only [map_mul, cast_eig, cast_rPM]
  exact qMat_shift _

theorem real_flip (a : ZMod p) : rMat (realEig a) * rPM (fun j => 1-j) = rPM (fun j => 1-j) * rMat (realEig a) := by
  apply castMat_injective
  simp only [map_mul, cast_eig, cast_rPM]
  apply qMat_flip
  intro t; simp [eig,eigenvalue_neg]

end Panmagic96C0
