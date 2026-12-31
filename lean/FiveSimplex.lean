import Mathlib
/-! **The regular simplex.** `r + 1` unit vectors in dimension `r` with inner products `-1 / r`. They sum
to zero, resolve the identity, and every permutation of them comes from an orthogonal map. -/
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace GaussianCenters

/-- Unit vectors with all inner products equal to `-1 / r`. -/
structure Simplex (r : ℕ) (e : Fin (r + 1) → EuclideanSpace ℝ (Fin r)) : Prop where
  one : ∀ i, ⟪e i, e i⟫ = 1
  off : ∀ i j, i ≠ j → ⟪e i, e j⟫ = -1 / r

theorem exists_simplex {r : ℕ} (hr : 0 < r) : ∃ e, Simplex r e := by
  let E := EuclideanSpace ℝ (Fin (r + 1))
  let o : E := WithLp.toLp 2 fun _ => 1
  have oo : ⟪o, o⟫ = (r + 1 : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [o, dotProduct]
  have o0 : o ≠ 0 := fun h => by rw [h, inner_zero_left] at oo; have : (0:ℝ) < r + 1 := by positivity
                                 linarith
  let V := (ℝ ∙ o)ᗮ
  have dV : Module.finrank ℝ V = r := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ o)
    rw [finrank_span_singleton o0, finrank_euclideanSpace_fin] at this
    simp only [V]; omega
  let iso : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := ((stdOrthonormalBasis ℝ V).reindex (finCongr dV)).repr
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  let b (i : Fin (r + 1)) : E := EuclideanSpace.single i 1 - (1 / (r + 1 : ℝ)) • o
  have so (i) : ⟪(EuclideanSpace.single i (1:ℝ) : E), o⟫ = 1 := by simp [o, EuclideanSpace.inner_single_left]
  have mem (i) : b i ∈ V := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_comm, so, inner_smul_right, oo]
    field_simp; ring
  have bb (i j) : ⟪b i, b j⟫ = (if i = j then 1 else 0) - 1 / (r + 1 : ℝ) := by
    have s : ⟪(EuclideanSpace.single i (1:ℝ) : E), EuclideanSpace.single j 1⟫ = if i = j then 1 else 0 := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [inner_sub_left, inner_sub_right, inner_sub_right, s, inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right, so, real_inner_comm, so, oo]
    simp only [RCLike.conj_to_real]
    field_simp; ring
  let c := √((r + 1 : ℝ) / r)
  have cc : c * c = (r + 1 : ℝ) / r := Real.mul_self_sqrt (by positivity)
  refine ⟨fun i => c • iso ⟨b i, mem i⟩, fun i => ?_, fun i j h => ?_⟩
  · rw [inner_smul_left, inner_smul_right, iso.inner_map_map, Submodule.coe_inner, bb, if_pos rfl, RCLike.conj_to_real, ← mul_assoc, cc]
    field_simp; ring
  · rw [inner_smul_left, inner_smul_right, iso.inner_map_map, Submodule.coe_inner, bb, if_neg h, RCLike.conj_to_real, ← mul_assoc, cc]
    field_simp; ring

variable {r : ℕ} {e : Fin (r + 1) → EuclideanSpace ℝ (Fin r)}
namespace Simplex

theorem pos (h : Simplex r e) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | p
  · have := h.one 0
    rw [Subsingleton.elim (e 0) 0, inner_zero_left] at this
    exact absurd this zero_ne_one
  · exact p

theorem gram (h : Simplex r e) (i j) : ⟪e i, e j⟫ = (r + 1 : ℝ) / r * (if i = j then 1 else 0) - 1 / r := by
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  by_cases q : i = j
  · subst q; rw [h.one, if_pos rfl]; field_simp; ring
  · rw [h.off i j q, if_neg q]; field_simp; ring

theorem norm (h : Simplex r e) (i) : ‖e i‖ = 1 := by
  have := h.one i
  rw [real_inner_self_eq_norm_sq] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

theorem sum (h : Simplex r e) : ∑ i, e i = 0 := by
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [← inner_self_eq_zero (𝕜 := ℝ), sum_inner]
  simp only [inner_sum, h.gram, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp; ring

/-- The vectors span the space. -/
theorem span (h : Simplex r e) : Submodule.span ℝ (Set.range e) = ⊤ := by
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  -- the first `r` vectors are independent
  have li : LinearIndependent ℝ fun i : Fin r => e i.castSucc := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have a (j : Fin (r + 1)) : (r + 1 : ℝ) / r * (∑ i : Fin r, g i * if i.castSucc = j then 1 else 0) - (∑ i, g i) / r = 0 := by
      have := congrArg (fun x => ⟪x, e j⟫) hg
      simp only [sum_inner, inner_smul_left, h.gram, inner_zero_left, RCLike.conj_to_real] at this
      refine Eq.trans ?_ this
      rw [mul_sum, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have b := a (Fin.last r)
    simp only [(Fin.castSucc_lt_last _).ne, if_false, mul_zero, sum_const_zero, zero_sub, neg_eq_zero, div_eq_zero_iff, r0, or_false] at b
    intro i
    have c := a i.castSucc
    simp only [Fin.castSucc_inj, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, b, zero_div, sub_zero] at c
    have : (r + 1 : ℝ) / r ≠ 0 := by positivity
    exact (mul_eq_zero.mp c).resolve_left this
  refine top_le_iff.mp ?_
  rw [← li.span_eq_top_of_card_eq_finrank' (by simp)]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨_, rfl⟩)

/-- **The identity in terms of the simplex.** -/
theorem resolve (h : Simplex r e) (x : EuclideanSpace ℝ (Fin r)) : ∑ i, ⟪e i, x⟫ • e i = ((r + 1 : ℝ) / r) • x := by
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have : x ∈ Submodule.span ℝ (Set.range e) := by rw [h.span]; trivial
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simp only [h.gram, sub_smul, sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true, ← smul_sum, h.sum, smul_zero, sub_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [inner_add_right, add_smul, sum_add_distrib, hx, hy, smul_add]
  | smul c x _ hx => simp only [inner_smul_right, mul_smul, ← smul_sum, hx]; rw [smul_comm]

/-- **Permutations are orthogonal maps.** -/
theorem turn (h : Simplex r e) (π : Equiv.Perm (Fin (r + 1))) : ∃ O : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r), ∀ i, O (e i) = e (π i) := by
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have k0 : (r + 1 : ℝ) / r ≠ 0 := by positivity
  let T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun x => ((r + 1 : ℝ) / r)⁻¹ • ∑ i, ⟪e i, x⟫ • e (π i)
      map_add' := fun x y => by simp only [inner_add_right, add_smul, sum_add_distrib, smul_add]
      map_smul' := fun c x => by simp only [inner_smul_right, mul_smul, ← smul_sum, RingHom.id_apply]; rw [smul_comm] }
  have Te (j) : T (e j) = e (π j) := by
    change ((r + 1 : ℝ) / r)⁻¹ • ∑ i, ⟪e i, e j⟫ • e (π i) = _
    have s : ∑ i, e (π i) = 0 := by rw [Equiv.sum_comp π e, h.sum]
    simp only [h.gram, sub_smul, sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true, ← smul_sum, s, smul_zero, sub_zero]
    rw [smul_smul, inv_mul_cancel₀ k0, one_smul]
  have Tn (x y) : ⟪T x, T y⟫ = ⟪x, y⟫ := by
    have hx : x ∈ Submodule.span ℝ (Set.range e) := by rw [h.span]; trivial
    have hy : y ∈ Submodule.span ℝ (Set.range e) := by rw [h.span]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; rw [Te, Te, h.gram, h.gram]; simp only [π.injective.eq_iff]
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, inner_add_right, inner_add_right, hy, hz]
      | smul c y _ hy => rw [map_smul, inner_smul_right, inner_smul_right, hy]
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, inner_add_left, inner_add_left, hx, hz]
    | smul c x _ hx => rw [map_smul, inner_smul_left, inner_smul_left, hx]
  let I : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := ⟨T, fun x => by
    have := Tn x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this⟩
  exact ⟨I.toLinearIsometryEquiv rfl, fun i => Te i⟩
end Simplex
end GaussianCenters
#print axioms GaussianCenters.exists_simplex
#print axioms GaussianCenters.Simplex.turn
