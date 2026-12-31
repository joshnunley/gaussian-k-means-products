import FiveHexa
/-! **From the product of two cones to one quadratic form** in twice the dimension, with the values at correlation zero. -/
open MeasureTheory Set Filter Matrix
open scoped Topology
noncomputable section
namespace GaussianCenters
variable {m n r : ℕ} {s : ℝ}

theorem append_meas : Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) => (Fin.append p.1 p.2 : Fin (m + n) → ℝ) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact (measurable_pi_apply j).comp measurable_fst
  · simp only [Fin.append_right]; exact (measurable_pi_apply j).comp measurable_snd

theorem orth_append : ((orth m).prod (orth n)).map (fun p : (Fin m → ℝ) × (Fin n → ℝ) => (Fin.append p.1 p.2 : Fin (m + n) → ℝ)) = orth (m + n) := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  have e : (fun p : (Fin m → ℝ) × (Fin n → ℝ) => (Fin.append p.1 p.2 : Fin (m + n) → ℝ)) ⁻¹' univ.pi S = (univ.pi fun i => S (Fin.castAdd n i)) ×ˢ (univ.pi fun j => S (Fin.natAdd m j)) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · exact fun h => ⟨fun i => by have := h (Fin.castAdd n i); rwa [Fin.append_left] at this, fun j => by have := h (Fin.natAdd m j); rwa [Fin.append_right] at this⟩
    · rintro ⟨a, b⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact a j
      · rw [Fin.append_right]; exact b j
  rw [Measure.map_apply append_meas (MeasurableSet.univ_pi hS), e, Measure.prod_prod, orth, orth, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

theorem mass_split {Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (h : Stout Q) : mass Q = ∫ x, ∫ y, glow Q (Fin.append x y) ∂orth n ∂orth m := by
  have a := mass_int h
  rw [← orth_append] at a
  rw [mass, ← orth_append, integral_map append_meas.aemeasurable (glow_cont Q).aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure (glow_cont Q).aestronglyMeasurable append_meas.aemeasurable).mp a)

theorem form_append (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : form Q (Fin.append x y) =
    ∑ i, ∑ j, Q (Fin.castAdd n i) (Fin.castAdd n j) * x i * x j + ∑ i, ∑ j, Q (Fin.castAdd n i) (Fin.natAdd m j) * x i * y j
    + (∑ i, ∑ j, Q (Fin.natAdd m i) (Fin.castAdd n j) * y i * x j + ∑ i, ∑ j, Q (Fin.natAdd m i) (Fin.natAdd m j) * y i * y j) := by
  rw [form, Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_add_distrib]

/-- Independent blocks. -/
theorem mass_prod {Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ} (h : Stout Q)
    (h1 : ∀ i j, Q (Fin.castAdd n i) (Fin.castAdd n j) = A i j) (h2 : ∀ i j, Q (Fin.castAdd n i) (Fin.natAdd m j) = 0)
    (h3 : ∀ i j, Q (Fin.natAdd m i) (Fin.castAdd n j) = 0) (h4 : ∀ i j, Q (Fin.natAdd m i) (Fin.natAdd m j) = B i j) : mass Q = mass A * mass B := by
  have e (x : Fin m → ℝ) (y : Fin n → ℝ) : glow Q (Fin.append x y) = glow A x * glow B y := by
    rw [glow, form_append, glow, glow, ← Real.exp_add]
    simp only [h1, h2, h3, h4, zero_mul, Finset.sum_const_zero]
    congr 1; rw [form, form]; ring
  rw [mass_split h]
  simp only [e, integral_const_mul, integral_mul_const]
  rfl

/-- The blocks of the form for two correlated copies. -/
structure Twin (Q : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) : Prop where
  a : ∀ i j, Q (Fin.castAdd r i) (Fin.castAdd r j) = T i j
  b : ∀ i j, Q (Fin.castAdd r i) (Fin.natAdd r j) = -s * T i j
  c : ∀ i j, Q (Fin.natAdd r i) (Fin.castAdd r j) = -s * T i j
  d : ∀ i j, Q (Fin.natAdd r i) (Fin.natAdd r j) = T i j

theorem Twin.form {Q : Matrix (Fin (r + r)) (Fin (r + r)) ℝ} {T : Matrix (Fin r) (Fin r) ℝ} (sy : T.IsSymm) (h : Twin Q T s) (x y : Fin r → ℝ) :
    form Q (Fin.append x y) = GaussianCenters.form T x + GaussianCenters.form T y - 2 * s * bond T x y := by
  rw [form_append]
  simp only [h.a, h.b, h.c, h.d]
  have p : ∑ i, ∑ j, -s * T i j * x i * y j = -s * bond T x y := by
    rw [bond, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have q : ∑ i, ∑ j, -s * T i j * y i * x j = -s * bond T x y := by
    rw [Finset.sum_comm, bond, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [sy.apply]; ring
  rw [p, q, GaussianCenters.form, GaussianCenters.form]; ring

theorem bond_le {T : Matrix (Fin r) (Fin r) ℝ} (sy : T.IsSymm) (po : ∀ x, 0 ≤ form T x) (x y : Fin r → ℝ) : |2 * bond T x y| ≤ form T x + form T y := by
  have c : ∑ i, ∑ j, T i j * y i * x j = bond T x y := by
    rw [Finset.sum_comm, bond]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sy.apply]; ring
  have a : form T (x + y) = form T x + form T y + 2 * bond T x y := by
    have : form T (x + y) = form T x + form T y + (bond T x y + ∑ i, ∑ j, T i j * y i * x j) := by
      simp only [form, bond, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, c]; ring
  have b : form T (x - y) = form T x + form T y - 2 * bond T x y := by
    have : form T (x - y) = form T x + form T y - (bond T x y + ∑ i, ∑ j, T i j * y i * x j) := by
      simp only [form, bond, Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, c]; ring
  rw [abs_le]
  have p := po (x + y); have q := po (x - y)
  rw [a] at p; rw [b] at q
  constructor <;> linarith

theorem Twin.stout {Q : Matrix (Fin (r + r)) (Fin (r + r)) ℝ} {T : Matrix (Fin r) (Fin r) ℝ} (sy : T.IsSymm) (st : Stout T) (h : Twin Q T s) (hs : s ∈ Ioo (-1:ℝ) 1) : Stout Q := by
  obtain ⟨ε, e0, e⟩ := st
  have po : ∀ x, 0 ≤ GaussianCenters.form T x := fun x => (mul_nonneg e0.le (sqs_nonneg x)).trans (e x)
  have s1 : |s| < 1 := abs_lt.mpr hs
  refine ⟨(1 - |s|) * ε, mul_pos (by linarith) e0, fun z => ?_⟩
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin r → ℝ, z = Fin.append x y := ⟨fun i => z (Fin.castAdd r i), fun i => z (Fin.natAdd r i), Fin.append_castAdd_natAdd.symm⟩
  have q : sqs (Fin.append x y) = sqs x + sqs y := by
    rw [sqs, Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; rfl
  have b := bond_le sy po x y
  have k : 2 * s * bond T x y ≤ |s| * (GaussianCenters.form T x + GaussianCenters.form T y) := by
    calc 2 * s * bond T x y = s * (2 * bond T x y) := by ring
      _ ≤ |s * (2 * bond T x y)| := le_abs_self _
      _ = |s| * |2 * bond T x y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left b (abs_nonneg s)
  rw [h.form sy, q]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (e x) (e y)) (by linarith : (0:ℝ) ≤ 1 - |s|)]

theorem tight_symm (r : ℕ) : (tight r).IsSymm := by
  ext i j; simp only [transpose_apply, tight, eq_comm]

theorem tight_stout (hr : 0 < r) : Stout (tight r) := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  refine ⟨1 / r, by positivity, fun x => ?_⟩
  have a : form (tight r) x = (1 + 1 / r) * sqs x - 1 / r * (∑ i, x i) ^ 2 := by
    have b (i j : Fin r) : tight r i j * x i * x j = (if i = j then (1 + 1 / r) * x i * x j else 0) - 1 / r * (x i * x j) := by
      rw [tight]; split_ifs <;> ring
    rw [form]
    simp only [b, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [sqs, Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have c : (∑ i, x i) ^ 2 ≤ r * sqs x := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := x)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have d : 1 / r * (∑ i, x i) ^ 2 ≤ sqs x := by rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ r0]; linarith
  rw [a]; linarith

/-- **The product of two cones as one form.** -/
theorem cone_mass {Q : Matrix (Fin (r + r)) (Fin (r + r)) ℝ} (hr : 0 < r) (h : Twin Q (tight r) s) (hs : s ∈ Ioo (-1:ℝ) 1) : cone r s = mass Q := by
  rw [mass_split (h.stout (tight_symm r) (tight_stout hr) hs), cone]
  simp only [glow, h.form (tight_symm r)]

theorem pair_twin (s : ℝ) : Twin (r := 1) (1 - s • swap2) (tight 1) s := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [tight, swap2, Fin.castAdd, Fin.natAdd]
theorem plane_twin (s : ℝ) : Twin (r := 2) (planeQ s) (tight 2) s := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [tight, planeQ, Fin.castAdd, Fin.natAdd] <;> ring
theorem hexa_twin (s : ℝ) : Twin (r := 3) (hexaQ s) (tight 3) s := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [tight, hexaQ, Fin.castAdd, Fin.natAdd] <;> ring

theorem plane_stout (hs : s ∈ Ioo (-1:ℝ) 1) : Stout (planeQ s) := (plane_twin s).stout (tight_symm 2) (tight_stout two_pos) hs
theorem hexa_stout (hs : s ∈ Ioo (-1:ℝ) 1) : Stout (hexaQ s) := (hexa_twin s).stout (tight_symm 3) (tight_stout three_pos) hs
theorem same_stout (hs : s ∈ Ioo (-1:ℝ) 1) : Stout (sameQ s) := by
  have := ((hexa_stout hs).minor (n := 5) (hexaQ_symm s) 0).minor (n := 4) (minor_symm (hexaQ_symm s) 0) 2
  have e : minor (n := 4) (minor (n := 5) (hexaQ s) 0) 2 = sameQ s := by ext u v; fin_cases u <;> fin_cases v <;> rfl
  rwa [e] at this
theorem next_stout (hs : s ∈ Ioo (-1:ℝ) 1) : Stout (nextQ s) := by
  have := ((hexa_stout hs).minor (n := 5) (hexaQ_symm s) 0).minor (n := 4) (minor_symm (hexaQ_symm s) 0) 3
  have e : minor (n := 4) (minor (n := 5) (hexaQ s) 0) 3 = nextQ s := by ext u v; fin_cases u <;> fin_cases v <;> rfl
  rwa [e] at this

theorem cone_one (hs : s ∈ Ioo (-1:ℝ) 1) : cone 1 s = arcs s := cone_mass one_pos (pair_twin s) hs
theorem cone_two (hs : s ∈ Ioo (-1:ℝ) 1) : cone 2 s = mass (planeQ s) := cone_mass two_pos (plane_twin s) hs
theorem cone_three (hs : s ∈ Ioo (-1:ℝ) 1) : cone 3 s = mass (hexaQ s) := cone_mass three_pos (hexa_twin s) hs

theorem same_zero : mass (sameQ 0) = arcs (1 / 3) ^ 2 := by
  have p : mass (!![1, -1/3; -1/3, 1] : Matrix (Fin 2) (Fin 2) ℝ) = arcs (1 / 3) := mass_pair rfl rfl (by simp; norm_num) (by simp; norm_num)
  have := mass_prod (m := 2) (n := 2) (A := !![1, -1/3; -1/3, 1]) (B := !![1, -1/3; -1/3, 1]) (same_stout (s := 0) (by norm_num))
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [sameQ, Fin.castAdd])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [sameQ, Fin.castAdd, Fin.natAdd])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [sameQ, Fin.castAdd, Fin.natAdd])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [sameQ, Fin.natAdd])
  rw [p] at this
  exact this.trans (by ring)
theorem next_zero : mass (nextQ 0) = arcs (1 / 3) ^ 2 := by
  have p : mass (!![1, -1/3; -1/3, 1] : Matrix (Fin 2) (Fin 2) ℝ) = arcs (1 / 3) := mass_pair rfl rfl (by simp; norm_num) (by simp; norm_num)
  have := mass_prod (m := 2) (n := 2) (A := !![1, -1/3; -1/3, 1]) (B := !![1, -1/3; -1/3, 1]) (next_stout (s := 0) (by norm_num))
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [nextQ, Fin.castAdd])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [nextQ, Fin.castAdd, Fin.natAdd])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [nextQ, Fin.castAdd, Fin.natAdd])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [nextQ, Fin.natAdd])
  rw [p] at this
  exact this.trans (by ring)
end GaussianCenters
#print axioms GaussianCenters.cone_three
#print axioms GaussianCenters.same_zero
#print axioms GaussianCenters.next_zero
