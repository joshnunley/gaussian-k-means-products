import FiveTrio
/-! **The inequality for four centers.** On the first half of the interval the slope is bounded below by its value at zero, on the second half by the first face term. -/
open Set Filter
open scoped Topology
noncomputable section
namespace GaussianCenters
variable {s : ℝ}

theorem tip_bounds : 2.026 ≤ tip ∧ tip ≤ 2.027 := by
  have a := arcs_eq (z := 1 / 3) (by norm_num)
  have l := arcsin_low (x := 1 / 3) (by norm_num) (by norm_num)
  have u := arcsin_high (x := 1 / 3) (by norm_num) (by norm_num)
  have p := Real.pi_gt_d4; have p' := Real.pi_lt_d4
  have c1 : (0.9428:ℝ) ≤ √(1 - (1 / 3) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have c2 : √(1 - (1 / 3) ^ 2) ≤ (0.94281:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have t0 := arcs_pos (z := 1 / 3) (by norm_num)
  norm_num at l u
  rw [tip]
  constructor <;> nlinarith

theorem disk_low (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : 1 - s ^ 2 / 2 - s ^ 4 / 6 ≤ √(1 - s ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have : ((1 - s^2/2 - s^4/6)^2) ≤ (1 - s^2) := by
    have e : (1 - s^2) - ((1 - s^2/2 - s^4/6)^2) = 4/3*(s - 0)^4*(1/2 - s)^4 + 16/3*(s - 0)^5*(1/2 - s)^3 + 22/3*(s - 0)^6*(1/2 - s)^2 + 4*(s - 0)^7*(1/2 - s)^1 + 23/36*(s - 0)^8*(1/2 - s)^0 := by ring
    have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 4/3*u^4*v^4 + 16/3*u^5*v^3 + 22/3*u^6*v^2 + 4*u^7*v^1 + 23/36*u^8*v^0 := fun u v hu hv => by positivity
    have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
    rw [← e] at g; linarith
  linarith
theorem disk_high (h1 : s ^ 2 ≤ 1) : √(1 - s ^ 2) ≤ 1 - s ^ 2 / 2 := by
  refine (Real.sqrt_le_left (by linarith)).mpr ?_
  nlinarith [sq_nonneg (s ^ 2)]

theorem disk_bounds (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : 1.57 + s - 0.79 * s ^ 2 - 0.6 * s ^ 3 ≤ (1 - s ^ 2) * arcs s ∧ (1 - s ^ 2) * arcs s ≤ 1.571 + s - 0.78 * s ^ 2 - 0.3 * s ^ 3 := by
  have a := arcs_eq (z := s) ⟨by linarith, by linarith⟩
  have q : 0 ≤ 1 - s ^ 2 := by nlinarith
  have e : (1 - s ^ 2) * arcs s = √(1 - s ^ 2) * (Real.pi / 2 + Real.arcsin s) := by rw [← a, ← mul_assoc, Real.mul_self_sqrt q]
  have l := arcsin_low h0 h1
  have u := arcsin_high h0 h1
  have p := Real.pi_gt_d4; have p' := Real.pi_lt_d4
  have c1 := disk_low h0 h1
  have c2 := disk_high (s := s) (by nlinarith)
  have s2 : 0 ≤ 1 - s ^ 2 / 2 - s ^ 4 / 6 := by nlinarith [pow_nonneg h0 4, pow_nonneg h0 2, pow_le_pow_left₀ h0 h1 4, pow_le_pow_left₀ h0 h1 2]
  rw [e]
  constructor
  · refine le_trans ?_ (mul_le_mul c1 (by linarith : 1.57075 + (s + s ^ 3 / 6) ≤ Real.pi / 2 + Real.arcsin s) (by positivity) (Real.sqrt_nonneg _))
    have : (157/100 + s - 79/100*s^2 - 6/10*s^3) ≤ ((1 - s^2/2 - s^4/6)*(157075/100000 + (s + s^3/6))) := by
      have e : ((1 - s^2/2 - s^4/6)*(157075/100000 + (s + s^3/6))) - (157/100 + s - 79/100*s^2 - 6/10*s^3) = 12/125*(s - 0)^0*(1/2 - s)^7 + 84/125*(s - 0)^1*(1/2 - s)^6 + 541/250*(s - 0)^2*(1/2 - s)^5 + 251/30*(s - 0)^3*(1/2 - s)^4 + 59437/3000*(s - 0)^4*(1/2 - s)^3 + 21813/1000*(s - 0)^5*(1/2 - s)^2 + 30587/3000*(s - 0)^6*(1/2 - s)^1 + 12497/9000*(s - 0)^7*(1/2 - s)^0 := by ring
      have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 12/125*u^0*v^7 + 84/125*u^1*v^6 + 541/250*u^2*v^5 + 251/30*u^3*v^4 + 59437/3000*u^4*v^3 + 21813/1000*u^5*v^2 + 30587/3000*u^6*v^1 + 12497/9000*u^7*v^0 := fun u v hu hv => by positivity
      have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
      rw [← e] at g; linarith
    norm_num at this ⊢; linarith
  · refine (mul_le_mul c2 (by linarith : Real.pi / 2 + Real.arcsin s ≤ 1.5708 + (s + s ^ 3 / 6 + s ^ 5 / 10)) (by have := Real.arcsin_nonneg.mpr h0; positivity) (by nlinarith)).trans ?_
    have : ((1 - s^2/2)*(15708/10000 + (s + s^3/6 + s^5/10))) ≤ (1571/1000 + s - 78/100*s^2 - 3/10*s^3) := by
      have e : (1571/1000 + s - 78/100*s^2 - 3/10*s^3) - ((1 - s^2/2)*(15708/10000 + (s + s^3/6 + s^5/10))) = 16/625*(s - 0)^0*(1/2 - s)^7 + 112/625*(s - 0)^1*(1/2 - s)^6 + 444/625*(s - 0)^2*(1/2 - s)^5 + 172/75*(s - 0)^3*(1/2 - s)^4 + 1784/375*(s - 0)^4*(1/2 - s)^3 + 10123/1875*(s - 0)^5*(1/2 - s)^2 + 1902/625*(s - 0)^6*(1/2 - s)^1 + 5363/7500*(s - 0)^7*(1/2 - s)^0 := by ring
      have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 16/625*u^0*v^7 + 112/625*u^1*v^6 + 444/625*u^2*v^5 + 172/75*u^3*v^4 + 1784/375*u^4*v^3 + 10123/1875*u^5*v^2 + 1902/625*u^6*v^1 + 5363/7500*u^7*v^0 := fun u v hu hv => by positivity
      have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
      rw [← e] at g; linarith
    norm_num at this ⊢; linarith

theorem side_eq (h0 : 0 ≤ s) (h1 : s < 1) : √(1 - (s / 3) ^ 2) * side s = Real.pi / 2 - Real.arcsin (s / 3) := by
  have a := arcs_eq (z := -(s / 3)) ⟨by linarith, by linarith⟩
  rw [Real.arcsin_neg, neg_sq] at a
  rw [side, a]; ring

theorem side_bounds (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : 1.569 - s / 3 ≤ side s ∧ side s ≤ 1.571 - 0.29 * s := by
  have a := side_eq h0 (by linarith)
  have q0 : 0 < side s := arcs_pos ⟨by linarith, by linarith⟩
  have l := arcsin_low (x := s / 3) (by linarith) (by linarith)
  have u := arcsin_high (x := s / 3) (by linarith) (by linarith)
  have p := Real.pi_gt_d4; have p' := Real.pi_lt_d4
  have c1 := disk_low (s := s / 3) (by linarith) (by linarith)
  have c2 : √(1 - (s / 3) ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (s / 3)])
  constructor
  · have : ((s/3)^3/6 + (s/3)^5/10) ≤ (1/1000) := by
      have e : (1/1000) - ((s/3)^3/6 + (s/3)^5/10) = 4/125*(s - 0)^0*(1/2 - s)^5 + 4/25*(s - 0)^1*(1/2 - s)^4 + 8/25*(s - 0)^2*(1/2 - s)^3 + 598/2025*(s - 0)^3*(1/2 - s)^2 + 224/2025*(s - 0)^4*(1/2 - s)^1 + 419/60750*(s - 0)^5*(1/2 - s)^0 := by ring
      have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 4/125*u^0*v^5 + 4/25*u^1*v^4 + 8/25*u^2*v^3 + 598/2025*u^3*v^2 + 224/2025*u^4*v^1 + 419/60750*u^5*v^0 := fun u v hu hv => by positivity
      have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
      rw [← e] at g; linarith
    nlinarith
  · have k : (1 - (s / 3) ^ 2 / 2 - (s / 3) ^ 4 / 6) * side s ≤ 1.5708 - s / 3 := by
      have := mul_le_mul_of_nonneg_right c1 q0.le
      have : 0 ≤ (s / 3) ^ 3 / 6 := by positivity
      linarith
    have m : (15708/10000 - s/3) ≤ ((1 - (s/3)^2/2 - (s/3)^4/6)*(1571/1000 - 29/100*s)) := by
      have e : ((1 - (s/3)^2/2 - (s/3)^4/6)*(1571/1000 - 29/100*s)) - (15708/10000 - s/3) = 4/625*(s - 0)^0*(1/2 - s)^5 + 272/375*(s - 0)^1*(1/2 - s)^4 + 4813/2250*(s - 0)^2*(1/2 - s)^3 + 2468/1125*(s - 0)^3*(1/2 - s)^2 + 202441/243000*(s - 0)^4*(1/2 - s)^1 + 36503/607500*(s - 0)^5*(1/2 - s)^0 := by ring
      have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 4/625*u^0*v^5 + 272/375*u^1*v^4 + 4813/2250*u^2*v^3 + 2468/1125*u^3*v^2 + 202441/243000*u^4*v^1 + 36503/607500*u^5*v^0 := fun u v hu hv => by positivity
      have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
      rw [← e] at g; linarith
    have c0 : 0 < 1 - (s / 3) ^ 2 / 2 - (s / 3) ^ 4 / 6 := by nlinarith [pow_nonneg h0 4, pow_nonneg h0 2, pow_le_pow_left₀ h0 h1 4, pow_le_pow_left₀ h0 h1 2]
    refine le_of_mul_le_mul_left (k.trans ?_) c0
    norm_num at m ⊢; linarith

theorem fore_eq (h0 : 0 ≤ s) (h1 : s < 1) : fore s = tip ^ 2 + 9 / 8 * ((Real.arcsin s + Real.arcsin (s / 3)) * (Real.pi + (Real.arcsin s - Real.arcsin (s / 3)))) := by
  have a := arcs_eq (z := s) ⟨by linarith, h1⟩
  have b := side_eq h0 h1
  have q : 0 ≤ 1 - s ^ 2 := by nlinarith
  have q' : 0 ≤ 1 - (s / 3) ^ 2 := by nlinarith
  have a2 := congrArg (· ^ 2) a
  have b2 := congrArg (· ^ 2) b
  simp only [mul_pow, Real.sq_sqrt q, Real.sq_sqrt q'] at a2 b2
  rw [fore, a2, show 1 - s ^ 2 / 9 = 1 - (s / 3) ^ 2 by ring, b2]; ring

theorem fore_bounds (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : 4.10 + 4.71 * s + 1.1 * s ^ 2 ≤ fore s ∧ fore s ≤ 4.11 + 4.72 * s + 1.5 * s ^ 2 := by
  rw [fore_eq h0 (by linarith)]
  have l := arcsin_low h0 h1
  have u := arcsin_high h0 h1
  have l' := arcsin_low (x := s / 3) (by linarith) (by linarith)
  have u' := arcsin_high (x := s / 3) (by linarith) (by linarith)
  have p := Real.pi_gt_d4; have p' := Real.pi_lt_d4
  obtain ⟨t1, t2⟩ := tip_bounds
  have m : Real.arcsin (s / 3) ≤ s / 3 + s ^ 3 / 6 := by nlinarith [pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg (pow_nonneg h0 3) h0) (sub_nonneg.mpr h1)]
  have t3 : 4.1046 ≤ tip ^ 2 := by nlinarith
  have t4 : tip ^ 2 ≤ 4.1088 := by nlinarith
  have s3 := pow_nonneg h0 3
  have s5 := pow_nonneg h0 5
  constructor
  · have a := mul_le_mul (show s + s ^ 3 / 6 + s / 3 ≤ Real.arcsin s + Real.arcsin (s / 3) by nlinarith) (show 3.1415 + 2 / 3 * s ≤ Real.pi + (Real.arcsin s - Real.arcsin (s / 3)) by linarith) (by positivity) (by linarith [Real.arcsin_nonneg.mpr h0, Real.arcsin_nonneg.mpr (show 0 ≤ s / 3 by linarith)])
    have : (410/100 + 471/100*s + 11/10*s^2) ≤ (41046/10000 + 9/8*((s + s^3/6 + s/3)*(31415/10000 + 2/3*s))) := by
      have e : (41046/10000 + 9/8*((s + s^3/6 + s/3)*(31415/10000 + 2/3*s))) - (410/100 + 471/100*s + 11/10*s^2) = 46/625*(s - 0)^0*(1/2 - s)^4 + 781/2500*(s - 0)^1*(1/2 - s)^3 + 239/2500*(s - 0)^2*(1/2 - s)^2 + 58117/80000*(s - 0)^3*(1/2 - s)^1 + 79573/80000*(s - 0)^4*(1/2 - s)^0 := by ring
      have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 46/625*u^0*v^4 + 781/2500*u^1*v^3 + 239/2500*u^2*v^2 + 58117/80000*u^3*v^1 + 79573/80000*u^4*v^0 := fun u v hu hv => by positivity
      have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
      rw [← e] at g; linarith
    norm_num at this a ⊢; linarith
  · have a := mul_le_mul (show Real.arcsin s + Real.arcsin (s / 3) ≤ s + s ^ 3 / 6 + s ^ 5 / 10 + (s / 3 + (s / 3) ^ 3 / 6 + (s / 3) ^ 5 / 10) by linarith) (show Real.pi + (Real.arcsin s - Real.arcsin (s / 3)) ≤ 3.1416 + (s + s ^ 3 / 6 + s ^ 5 / 10 - s / 3) by nlinarith) (by linarith [Real.arcsin_nonneg.mpr h0]) (by positivity)
    have : (41088/10000 + 9/8*((s + s^3/6 + s^5/10 + (s/3 + (s/3)^3/6 + (s/3)^5/10))*(31416/10000 + (s + s^3/6 + s^5/10 - s/3)))) ≤ (411/100 + 472/100*s + 3/2*s^2) := by
      have e : (411/100 + 472/100*s + 3/2*s^2) - (41088/10000 + 9/8*((s + s^3/6 + s^5/10 + (s/3 + (s/3)^3/6 + (s/3)^5/10))*(31416/10000 + (s + s^3/6 + s^5/10 - s/3)))) = 768/625*(s - 0)^0*(1/2 - s)^10 + 10112/625*(s - 0)^1*(1/2 - s)^9 + 136448/625*(s - 0)^2*(1/2 - s)^8 + 2312528/1875*(s - 0)^3*(1/2 - s)^7 + 60704032/16875*(s - 0)^4*(1/2 - s)^6 + 19277516/3125*(s - 0)^5*(1/2 - s)^5 + 331406798/50625*(s - 0)^6*(1/2 - s)^4 + 8686544/2025*(s - 0)^7*(1/2 - s)^3 + 82744958/50625*(s - 0)^8*(1/2 - s)^2 + 1713448/5625*(s - 0)^9*(1/2 - s)^1 + 30351973/2025000*(s - 0)^10*(1/2 - s)^0 := by ring
      have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 768/625*u^0*v^10 + 10112/625*u^1*v^9 + 136448/625*u^2*v^8 + 2312528/1875*u^3*v^7 + 60704032/16875*u^4*v^6 + 19277516/3125*u^5*v^5 + 331406798/50625*u^6*v^4 + 8686544/2025*u^7*v^3 + 82744958/50625*u^8*v^2 + 1713448/5625*u^9*v^1 + 30351973/2025000*u^10*v^0 := fun u v hu hv => by positivity
      have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
      rw [← e] at g; linarith
    norm_num at this a ⊢; linarith

theorem push_high (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : push s ≤ 18.9 + 13.4 * s + 7.5 * s ^ 2 := by
  obtain ⟨_, a⟩ := fore_bounds h0 h1
  obtain ⟨_, b⟩ := disk_bounds h0 h1
  obtain ⟨c0, c⟩ := side_bounds h0 h1
  obtain ⟨t1, t2⟩ := tip_bounds
  have D : 0 < 3 - s ^ 2 := by nlinarith
  have m : moon s ≤ 3 / 4 * (21 + s ^ 2) * (1.571 - 0.29 * s) - 12.156 * s := by
    rw [moon]; nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ 3 / 4 * (21 + s ^ 2) by positivity), mul_le_mul_of_nonneg_left t1 h0]
  have m0 : 0 ≤ 3 / 4 * (21 + s ^ 2) * (1.571 - 0.29 * s) - 12.156 * s := by nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) (sub_nonneg.mpr h1)]
  have k : (1 - s ^ 2) * (moon s / (3 - s ^ 2)) ≤ (1 / 3 - 2 / 9 * s ^ 2) * (3 / 4 * (21 + s ^ 2) * (1.571 - 0.29 * s) - 12.156 * s) := by
    have g : (1 - s ^ 2) / (3 - s ^ 2) ≤ 1 / 3 - 2 / 9 * s ^ 2 := by rw [div_le_iff₀ D]; nlinarith [sq_nonneg (s ^ 2)]
    have g0 : 0 ≤ (1 - s ^ 2) / (3 - s ^ 2) := div_nonneg (by nlinarith) D.le
    calc _ = (1 - s ^ 2) / (3 - s ^ 2) * moon s := by ring
      _ ≤ (1 - s ^ 2) / (3 - s ^ 2) * _ := mul_le_mul_of_nonneg_left m g0
      _ ≤ _ := mul_le_mul_of_nonneg_right g m0
  have f := mul_le_mul_of_nonneg_left a (show 0 ≤ 3 * s by linarith)
  have : (3*s*(411/100 + 472/100*s + 3/2*s^2) + 27/4*(1571/1000 + s - 78/100*s^2 - 3/10*s^3) + (1/3 - 2/9*s^2)*(3/4*(21 + s^2)*(1571/1000 - 29/100*s) - 12156/1000*s)) ≤ (189/10 + 134/10*s + 75/10*s^2) := by
    have e : (189/10 + 134/10*s + 75/10*s^2) - (3*s*(411/100 + 472/100*s + 3/2*s^2) + 27/4*(1571/1000 + s - 78/100*s^2 - 3/10*s^3) + (1/3 - 2/9*s^2)*(3/4*(21 + s^2)*(1571/1000 - 29/100*s) - 12156/1000*s)) = 192/125*(s - 0)^0*(1/2 - s)^5 + 749/125*(s - 0)^1*(1/2 - s)^4 + 19147/500*(s - 0)^2*(1/2 - s)^3 + 52361/750*(s - 0)^3*(1/2 - s)^2 + 41559/1000*(s - 0)^4*(1/2 - s)^1 + 2767/500*(s - 0)^5*(1/2 - s)^0 := by ring
    have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 192/125*u^0*v^5 + 749/125*u^1*v^4 + 19147/500*u^2*v^3 + 52361/750*u^3*v^2 + 41559/1000*u^4*v^1 + 2767/500*u^5*v^0 := fun u v hu hv => by positivity
    have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
    rw [← e] at g; linarith
  rw [push, mul_add]
  norm_num at this f k b ⊢; linarith

theorem moon_nonneg (h0 : 0 ≤ s) (h1 : s < 1) : 0 ≤ moon s := by
  have a := side_eq h0 h1
  have q0 : 0 < side s := arcs_pos ⟨by linarith, by linarith⟩
  have c2 : √(1 - (s / 3) ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (s / 3)])
  have u := Real.monotone_arcsin (show s / 3 ≤ 1 / 3 by linarith)
  have v := arcsin_high (x := 1 / 3) (by norm_num) (by norm_num)
  have p := Real.pi_gt_d4
  obtain ⟨t1, t2⟩ := tip_bounds
  norm_num at v
  have b : 1.2 ≤ side s := by nlinarith
  rw [moon]
  nlinarith [mul_le_mul_of_nonneg_left t2 h0, mul_nonneg (sq_nonneg s) q0.le]

theorem moon'_low (h0 : 0 ≤ s) (h1 : s < 1) : -18.4 ≤ moon' s := by
  have q0 : 0 < side s := arcs_pos ⟨by linarith, by linarith⟩
  obtain ⟨t1, t2⟩ := tip_bounds
  have D : 0 < 9 - s ^ 2 := by nlinarith
  have k : -(1 / 8 * 3) ≤ (s * side s - 3) / (9 - s ^ 2) := by
    rw [le_div_iff₀ D]; nlinarith [mul_nonneg h0 q0.le]
  rw [moon']
  nlinarith [mul_nonneg h0 q0.le, mul_le_mul_of_nonneg_left k (show 0 ≤ 3 / 4 * (21 + s ^ 2) by positivity)]

theorem moon'_first (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : -17.42 ≤ moon' s := by
  obtain ⟨c, _⟩ := side_bounds h0 h1
  obtain ⟨t1, t2⟩ := tip_bounds
  have D : 0 < 9 - s ^ 2 := by nlinarith
  have q0 : 1.4 ≤ side s := by linarith
  have k : -(3 / 4 * (21 + s ^ 2)) * (3 / (9 - s ^ 2)) ≤ 3 / 4 * (21 + s ^ 2) * ((s * side s - 3) / (9 - s ^ 2)) := by
    rw [neg_mul, ← mul_neg, ← neg_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith) D.le) (by positivity)
  have m : 3 / 4 * (21 + s ^ 2) * (3 / (9 - s ^ 2)) ≤ 5.25 + 0.9 * s ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ D]; nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) (show 0 ≤ 1 / 4 - s ^ 2 by nlinarith)]
  rw [moon']; nlinarith [mul_le_mul_of_nonneg_left q0 h0]

theorem gust_low (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : 13.2 + 45.9 * s + 50 * s ^ 2 ≤ gust s := by
  obtain ⟨a, _⟩ := fore_bounds h0 h1
  obtain ⟨b, _⟩ := disk_bounds h0 h1
  obtain ⟨c, _⟩ := side_bounds h0 h1
  have D : 0 < 3 - s ^ 2 := by nlinarith
  have q : 0 ≤ 1 - s ^ 2 := by nlinarith
  have m0 := moon_nonneg h0 (by linarith)
  have m1 := moon'_first h0 h1
  have g : (1 - s ^ 2) / (3 - s ^ 2) ≤ 1 / 3 := by rw [div_le_iff₀ D]; nlinarith [sq_nonneg s]
  have g0 : 0 ≤ (1 - s ^ 2) / (3 - s ^ 2) := div_nonneg q D.le
  have k : -(17.42 / 3) * (1 - s ^ 2) ≤ (1 - s ^ 2) * ((1 - s ^ 2) * (moon' s / (3 - s ^ 2))) := by
    calc _ ≤ (1 - s ^ 2) * ((1 - s ^ 2) / (3 - s ^ 2) * (-17.42)) := by nlinarith
      _ ≤ (1 - s ^ 2) * ((1 - s ^ 2) / (3 - s ^ 2) * moon' s) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m1 g0) q
      _ = _ := by ring
  have r1 : 0 ≤ (1 - s ^ 2) * (9 / 4 * s * side s) := mul_nonneg q (mul_nonneg (by linarith) (by linarith))
  have r2 : 0 ≤ (1 - s ^ 2) * (s * moon s / (3 - s ^ 2)) := mul_nonneg q (div_nonneg (mul_nonneg h0 m0) D.le)
  have r3 : 0 ≤ (1 - s ^ 2) * ((1 - s ^ 2) * (2 * s * moon s / (3 - s ^ 2) ^ 2)) := mul_nonneg q (mul_nonneg q (div_nonneg (mul_nonneg (by linarith) m0) (sq_nonneg _)))
  have f := mul_le_mul_of_nonneg_left a (show 0 ≤ 3 * (1 + 2 * s ^ 2) by positivity)
  have f' := mul_le_mul_of_nonneg_left b (show 0 ≤ 81 / 4 * s by linarith)
  have : (132/10 + 459/10*s + 50*s^2) ≤ (3*(1 + 2*s^2)*(410/100 + 471/100*s + 11/10*s^2) + 81/4*s*(157/100 + s - 79/100*s^2 - 6/10*s^3) + (27/4 - 1742/300)*(1 - s^2)) := by
    have e : (3*(1 + 2*s^2)*(410/100 + 471/100*s + 11/10*s^2) + 81/4*s*(157/100 + s - 79/100*s^2 - 6/10*s^3) + (27/4 - 1742/300)*(1 - s^2)) - (132/10 + 459/10*s + 50*s^2) = 832/75*(s - 0)^0*(1/2 - s)^8 + 6872/75*(s - 0)^1*(1/2 - s)^7 + 152*(s - 0)^2*(1/2 - s)^6 + 22/15*(s - 0)^3*(1/2 - s)^5 + 1034/15*(s - 0)^4*(1/2 - s)^4 + 17884/25*(s - 0)^5*(1/2 - s)^3 + 81052/75*(s - 0)^6*(1/2 - s)^2 + 9646/15*(s - 0)^7*(1/2 - s)^1 + 694/5*(s - 0)^8*(1/2 - s)^0 := by ring
    have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 832/75*u^0*v^8 + 6872/75*u^1*v^7 + 152*u^2*v^6 + 22/15*u^3*v^5 + 1034/15*u^4*v^4 + 17884/25*u^5*v^3 + 81052/75*u^6*v^2 + 9646/15*u^7*v^1 + 694/5*u^8*v^0 := fun u v hu hv => by positivity
    have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
    rw [← e] at g; linarith
  have e : gust s = 3 * (1 + 2 * s ^ 2) * fore s + 81 / 4 * s * ((1 - s ^ 2) * arcs s) + (1 - s ^ 2) * (9 / 4 * s * side s) + 27 / 4 * (1 - s ^ 2) + (1 - s ^ 2) * (s * moon s / (3 - s ^ 2))
      + (1 - s ^ 2) * ((1 - s ^ 2) * (moon' s / (3 - s ^ 2))) + (1 - s ^ 2) * ((1 - s ^ 2) * (2 * s * moon s / (3 - s ^ 2) ^ 2)) := by rw [gust]; ring
  rw [e]
  norm_num at this f f' k ⊢; linarith

/-- The first half of the interval. -/
theorem region_one (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) {H : ℝ} (hH : 2 * tip ^ 2 ≤ H) : 3 * push s ^ 2 ≤ (8 + s ^ 2) * (1 - s ^ 2) ^ 3 * H ^ 2 + 2 * (4 - s ^ 2) * gust s * (√(1 - s ^ 2) * H) := by
  obtain ⟨t1, _⟩ := tip_bounds
  have a := push_high h0 h1
  have b := gust_low h0 h1
  have c1 := disk_low h0 h1
  have h : 8.209 ≤ H := by nlinarith
  have q : 0 ≤ 1 - s ^ 2 := by nlinarith
  have s2 : 0 ≤ 1 - s ^ 2 / 2 - s ^ 4 / 6 := by nlinarith [pow_nonneg h0 4, pow_nonneg h0 2, pow_le_pow_left₀ h0 h1 4, pow_le_pow_left₀ h0 h1 2]
  have p0 : 0 ≤ push s := by
    rw [push]
    have x := (fore_bounds h0 h1).1
    have y := moon_nonneg h0 (by linarith)
    have z := arcs_pos (z := s) ⟨by linarith, by linarith⟩
    exact add_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg s])) (mul_nonneg q (add_nonneg (by linarith) (div_nonneg y (by linarith))))
  have A := pow_le_pow_left₀ p0 a 2
  have B : (8 + s ^ 2) * (1 - s ^ 2) ^ 3 * 8.209 ^ 2 ≤ (8 + s ^ 2) * (1 - s ^ 2) ^ 3 * H ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) (by positivity)
  have C1 : (1 - s ^ 2 / 2 - s ^ 4 / 6) * 8.209 ≤ √(1 - s ^ 2) * H := mul_le_mul c1 h (by norm_num) (Real.sqrt_nonneg _)
  have C : 2 * (4 - s ^ 2) * (13.2 + 45.9 * s + 50 * s ^ 2) * ((1 - s ^ 2 / 2 - s ^ 4 / 6) * 8.209) ≤ 2 * (4 - s ^ 2) * gust s * (√(1 - s ^ 2) * H) := by
    have t : 0 ≤ 2 * (4 - s ^ 2) := by linarith
    have g : 0 ≤ 13.2 + 45.9 * s + 50 * s ^ 2 := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left b t) C1 (mul_nonneg s2 (by norm_num)) (mul_nonneg t (g.trans b))
  have : (3*(189/10 + 134/10*s + 75/10*s^2)^2) ≤ ((8 + s^2)*(1 - s^2)^3*(8209/1000)^2 + 2*(4 - s^2)*(132/10 + 459/10*s + 50*s^2)*((1 - s^2/2 - s^4/6)*(8209/1000))) := by
    have e : ((8 + s^2)*(1 - s^2)^3*(8209/1000)^2 + 2*(4 - s^2)*(132/10 + 459/10*s + 50*s^2)*((1 - s^2/2 - s^4/6)*(8209/1000))) - (3*(189/10 + 134/10*s + 75/10*s^2)^2) = 1337367392/15625*(s - 0)^0*(1/2 - s)^8 + 13688508736/15625*(s - 0)^1*(1/2 - s)^7 + 58067624713/15625*(s - 0)^2*(1/2 - s)^6 + 134407759474/15625*(s - 0)^3*(1/2 - s)^5 + 744773631681/62500*(s - 0)^4*(1/2 - s)^4 + 315655199361/31250*(s - 0)^5*(1/2 - s)^3 + 761957950349/150000*(s - 0)^6*(1/2 - s)^2 + 63846978347/46875*(s - 0)^7*(1/2 - s)^1 + 143248574771/1000000*(s - 0)^8*(1/2 - s)^0 := by ring
    have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 1337367392/15625*u^0*v^8 + 13688508736/15625*u^1*v^7 + 58067624713/15625*u^2*v^6 + 134407759474/15625*u^3*v^5 + 744773631681/62500*u^4*v^4 + 315655199361/31250*u^5*v^3 + 761957950349/150000*u^6*v^2 + 63846978347/46875*u^7*v^1 + 143248574771/1000000*u^8*v^0 := fun u v hu hv => by positivity
    have g := f (s - 0) (1/2 - s) (by linarith) (by linarith)
    rw [← e] at g; linarith
  norm_num at this A B C ⊢; linarith

theorem disk_far (h0 : 1 / 2 ≤ s) (h1 : s < 1) : (1 - s ^ 2) * arcs s ≤ 2.197 := by
  have a := arcs_eq (z := s) ⟨by linarith, h1⟩
  have q : 0 ≤ 1 - s ^ 2 := by nlinarith
  have e : (1 - s ^ 2) * arcs s = √(1 - s ^ 2) * (Real.pi / 2 + Real.arcsin s) := by rw [← a, ← mul_assoc, Real.mul_self_sqrt q]
  have l := (arcsin_low (x := 1 / 2) (by norm_num) (by norm_num)).trans (Real.monotone_arcsin h0)
  have p := Real.pi_gt_d4; have p' := Real.pi_lt_d4
  norm_num at l
  have c : √(1 - s ^ 2) ≤ Real.pi / 2 - Real.arcsin s := by
    rw [← Real.cos_arcsin, ← Real.sin_pi_div_two_sub]
    exact Real.sin_le (by linarith [Real.arcsin_le_pi_div_two s])
  rw [e]
  have u := Real.arcsin_le_pi_div_two s
  have k := mul_le_mul_of_nonneg_right c (show 0 ≤ Real.pi / 2 + Real.arcsin s by linarith)
  nlinarith

theorem fore_far (h0 : 1 / 2 ≤ s) (h1 : s < 1) : 6.8 ≤ fore s := by
  rw [fore_eq (by linarith) h1]
  have l := (arcsin_low (x := 1 / 2) (by norm_num) (by norm_num)).trans (Real.monotone_arcsin h0)
  have l' := (arcsin_low (x := 1 / 6) (by norm_num) (by norm_num)).trans (Real.monotone_arcsin (show 1 / 6 ≤ s / 3 by linarith))
  have p := Real.pi_gt_d4; have p' := Real.pi_lt_d4
  obtain ⟨t1, t2⟩ := tip_bounds
  norm_num at l l'
  have m : Real.arcsin (s / 3) ≤ Real.arcsin s := Real.monotone_arcsin (by linarith)
  have u := Real.arcsin_le_pi_div_two s
  have e : (Real.arcsin s + Real.arcsin (s / 3)) * (Real.pi + (Real.arcsin s - Real.arcsin (s / 3))) = (Real.pi / 2 + Real.arcsin s) ^ 2 - (Real.pi / 2 - Real.arcsin (s / 3)) ^ 2 := by ring
  have a := pow_le_pow_left₀ (by norm_num) (show (2.0915:ℝ) ≤ Real.pi / 2 + Real.arcsin s by linarith) 2
  have b := pow_le_pow_left₀ (show 0 ≤ Real.pi / 2 - Real.arcsin (s / 3) by linarith) (show Real.pi / 2 - Real.arcsin (s / 3) ≤ 1.4034 by linarith) 2
  rw [e]; nlinarith

theorem moon_far (h0 : 1 / 2 ≤ s) (h1 : s < 1) : moon s ≤ 6.8 * (3 - s ^ 2) := by
  have a := side_eq (by linarith) h1
  have q0 : 0 < side s := arcs_pos ⟨by linarith, by linarith⟩
  have c1 : (0.9428:ℝ) ≤ √(1 - (s / 3) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have l : s / 3 ≤ Real.arcsin (s / 3) := by
    have := arcsin_low (x := s / 3) (by linarith) (by linarith)
    have : 0 ≤ (s / 3) ^ 3 / 6 := by positivity
    linarith
  have p' := Real.pi_lt_d4
  obtain ⟨t1, t2⟩ := tip_bounds
  have b : side s ≤ (1.5708 - s / 3) / 0.9428 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have c : 3 / 4 * (21 + s ^ 2) * side s ≤ 3 / 4 * 22 * ((1.5708 - s / 3) / 0.9428) := mul_le_mul (by nlinarith) b q0.le (by norm_num)
  have d := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 6 * s by linarith)
  have : (33/2*((15708/10000 - s/3)/(9428/10000)) - 12156/1000*s) ≤ (68/10*(3 - s^2)) := by
    have e : (68/10*(3 - s^2)) - (33/2*((15708/10000 - s/3)/(9428/10000)) - 12156/1000*s) = 240623/294625*(s - 1/2)^0*(1 - s)^2 + 7074769/294625*(s - 1/2)^1*(1 - s)^1 + 4830696/294625*(s - 1/2)^2*(1 - s)^0 := by ring
    have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 240623/294625*u^0*v^2 + 7074769/294625*u^1*v^1 + 4830696/294625*u^2*v^0 := fun u v hu hv => by positivity
    have g := f (s - 1/2) (1 - s) (by linarith) (by linarith)
    rw [← e] at g; linarith
  rw [moon]
  norm_num at this c d ⊢; linarith

theorem far_one {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 3 / 4) : 27 + 6 * z ≤ 27 + 9 * z - 3 * z ^ 2 - z ^ 3 := by
  nlinarith [mul_nonneg z0 (sub_nonneg.mpr z1), mul_nonneg (mul_nonneg z0 z0) (sub_nonneg.mpr z1)]
theorem far_two {A z : ℝ} (a : 6.8 ≤ A) (z0 : 0 ≤ z) (z1 : z ≤ 3 / 4) : 1200 ≤ A ^ 2 * (27 + 6 * z) + A * z * (-46) := by
  have A0 : 0 ≤ A := by linarith
  have h : 0 ≤ A * z * (6 * A - 40.8) := mul_nonneg (mul_nonneg A0 z0) (by linarith)
  have k : 0 ≤ A * (3 / 4 - z) := mul_nonneg A0 (by linarith)
  have l : 6.8 * 6.8 ≤ A * A := mul_le_mul a a (by norm_num) A0
  nlinarith
theorem far_key {A z s x y f w : ℝ} (hz : z = 1 - s ^ 2) (a : 6.8 ≤ A) (z0 : 0 ≤ z) (z1 : z ≤ 3 / 4)
    (B : -46 ≤ 81 / 2 * s * (z * x) + 9 / 2 * (4 - s ^ 2) * s * y + 27 / 2 * (4 - s ^ 2) - (12 - 2 * z) * s * f + 2 * (4 - s ^ 2) * z * w)
    (R : (27 / 4 * (z * x) + z * f) ^ 2 ≤ 19.93 ^ 2) :
    3 * (3 * s * A + z * (27 / 4 * x + f)) ^ 2 ≤ (8 + s ^ 2) * z ^ 2 * A ^ 2 + 2 * (4 - s ^ 2) * (3 * (1 + 2 * s ^ 2) * A + z * (81 / 4 * s * x + 9 / 4 * s * y + 27 / 4 + s * f + z * w)) * A := by
  have e : (8 + s ^ 2) * z ^ 2 * A ^ 2 + 2 * (4 - s ^ 2) * (3 * (1 + 2 * s ^ 2) * A + z * (81 / 4 * s * x + 9 / 4 * s * y + 27 / 4 + s * f + z * w)) * A - 3 * (3 * s * A + z * (27 / 4 * x + f)) ^ 2
      = A ^ 2 * (27 + 9 * z - 3 * z ^ 2 - z ^ 3) + A * z * (81 / 2 * s * (z * x) + 9 / 2 * (4 - s ^ 2) * s * y + 27 / 2 * (4 - s ^ 2) - (12 - 2 * z) * s * f + 2 * (4 - s ^ 2) * z * w) - 3 * (27 / 4 * (z * x) + z * f) ^ 2 := by
    rw [hz]; ring
  have h2 := mul_le_mul_of_nonneg_left B (show 0 ≤ A * z from mul_nonneg (by linarith) z0)
  have h3 := mul_le_mul_of_nonneg_left (far_one z0 z1) (sq_nonneg A)
  have h4 := far_two a z0 z1
  norm_num at R
  linarith

/-- The second half of the interval. -/
theorem region_two (h0 : 1 / 2 ≤ s) (h1 : s < 1) {U : ℝ} (hU : fore s ≤ U) : 3 * push s ^ 2 ≤ (8 + s ^ 2) * (1 - s ^ 2) ^ 2 * U ^ 2 + 2 * (4 - s ^ 2) * gust s * U := by
  have s0 : 0 ≤ s := by linarith
  have x1 := disk_far h0 h1
  have x0 : 0 < arcs s := arcs_pos ⟨by linarith, h1⟩
  have a := fore_far h0 h1
  have m0 := moon_nonneg s0 h1
  have m1 := moon_far h0 h1
  have m' := moon'_low s0 h1
  have q0 : 0 < side s := arcs_pos ⟨by linarith, by linarith⟩
  have D : 0 < 3 - s ^ 2 := by nlinarith
  have z0 : 0 < 1 - s ^ 2 := by nlinarith
  have z1 : 1 - s ^ 2 ≤ 3 / 4 := by nlinarith
  have f0 : 0 ≤ moon s / (3 - s ^ 2) := div_nonneg m0 D.le
  have f1 : moon s / (3 - s ^ 2) ≤ 6.8 := by rwa [div_le_iff₀ D]
  have g0 : 0 ≤ moon s / (3 - s ^ 2) ^ 2 := div_nonneg m0 (sq_nonneg _)
  have g1 : -(18.4 / 2) ≤ moon' s / (3 - s ^ 2) := by rw [le_div_iff₀ D]; nlinarith
  have e1 : s * moon s / (3 - s ^ 2) = s * (moon s / (3 - s ^ 2)) := by ring
  have e2 : 2 * s * moon s / (3 - s ^ 2) ^ 2 = 2 * s * (moon s / (3 - s ^ 2) ^ 2) := by ring
  rw [push, gust, e1, e2]
  generalize fore s = A at *
  generalize moon s / (3 - s ^ 2) = f at *
  generalize moon s / (3 - s ^ 2) ^ 2 = g at *
  generalize moon' s / (3 - s ^ 2) = g' at *
  have xx : 0 ≤ (1 - s ^ 2) * arcs s := by positivity
  -- the remainder
  have B : -46 ≤ 81 / 2 * s * ((1 - s ^ 2) * arcs s) + 9 / 2 * (4 - s ^ 2) * s * side s + 27 / 2 * (4 - s ^ 2) - (12 - 2 * (1 - s ^ 2)) * s * f + 2 * (4 - s ^ 2) * (1 - s ^ 2) * (g' + 2 * s * g) := by
    have b1 : 0 ≤ 81 / 2 * s * ((1 - s ^ 2) * arcs s) := by positivity
    have b2 : 0 ≤ 9 / 2 * (4 - s ^ 2) * s * side s := mul_nonneg (mul_nonneg (by linarith) s0) q0.le
    have b3 : (12 - 2 * (1 - s ^ 2)) * s * f ≤ 12 * s * 6.8 := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) s0) f1 f0 (by linarith)
    have b4 : 2 * (4 - s ^ 2) * (1 - s ^ 2) * (-(18.4 / 2)) ≤ 2 * (4 - s ^ 2) * (1 - s ^ 2) * (g' + 2 * s * g) := mul_le_mul_of_nonneg_left (by have := mul_nonneg (mul_nonneg two_pos.le s0) g0; linarith) (mul_nonneg (by linarith) z0.le)
    have : (-46 + 12*s*68/10 + 2*(4 - s^2)*(1 - s^2)*(184/20)) ≤ (27/2*(4 - s^2)) := by
      have e : (27/2*(4 - s^2)) - (-46 + 12*s*68/10 + 2*(4 - s^2)*(1 - s^2)*(184/20)) = 326/5*(s - 1/2)^0*(1 - s)^4 + 812/5*(s - 1/2)^1*(1 - s)^3 + 1498/5*(s - 1/2)^2*(1 - s)^2 + 1496/5*(s - 1/2)^3*(1 - s)^1 + 392/5*(s - 1/2)^4*(1 - s)^0 := by ring
      have f : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ 326/5*u^0*v^4 + 812/5*u^1*v^3 + 1498/5*u^2*v^2 + 1496/5*u^3*v^1 + 392/5*u^4*v^0 := fun u v hu hv => by positivity
      have g := f (s - 1/2) (1 - s) (by linarith) (by linarith)
      rw [← e] at g; linarith
    norm_num at this b4 b3 ⊢; linarith
  have R0 : 0 ≤ 27 / 4 * ((1 - s ^ 2) * arcs s) + (1 - s ^ 2) * f := by positivity
  have R1 : 27 / 4 * ((1 - s ^ 2) * arcs s) + (1 - s ^ 2) * f ≤ 19.93 := by nlinarith
  have R2 := pow_le_pow_left₀ R0 R1 2
  have key := far_key (A := A) (z := 1 - s ^ 2) (s := s) (x := arcs s) (y := side s) (f := f) (w := g' + 2 * s * g) rfl a z0.le z1 B R2
  have G : 0 ≤ 3 * (1 + 2 * s ^ 2) * A + (1 - s ^ 2) * (81 / 4 * s * arcs s + 9 / 4 * s * side s + 27 / 4 + s * f + (1 - s ^ 2) * (g' + 2 * s * g)) := by
    have b1 : 0 ≤ (1 - s ^ 2) * (81 / 4 * s * arcs s + 9 / 4 * s * side s + 27 / 4 + s * f + (1 - s ^ 2) * (2 * s * g)) := by positivity
    have b2 : (1 - s ^ 2) * (1 - s ^ 2) * (-(18.4 / 2)) ≤ (1 - s ^ 2) * (1 - s ^ 2) * g' := mul_le_mul_of_nonneg_left g1 (by positivity)
    nlinarith
  refine key.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hU 2) (by positivity)) (mul_le_mul_of_nonneg_left hU (mul_nonneg (by linarith) G)))
end GaussianCenters
#print axioms GaussianCenters.region_one
#print axioms GaussianCenters.region_two

