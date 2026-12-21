import FiveBase
import FiveGeometry
import FivePressure
import FiveSplit
import FiveBoost
import FiveGap
import FiveMark
import FiveTrace
import FivePoint
import FiveTilt
import FiveAngle
import FiveContact
import FiveSeries
import FiveBernstein
import FiveCells
#print FiveCenters.gram
#print FiveCenters.mass
#print FiveCenters.score
#print FiveCenters.gramSum
#print FiveCenters.fits
#print FiveCenters.advance
#print FiveCenters.surcharge
#print FiveCenters.charge
#print FiveCenters.complete
#print FiveCenters.angleSign
#print FiveCenters.obstacle
#print FiveCenters.bern
#print FiveCenters.lowTerms
#print FiveCenters.geoPoly
#print FiveCenters.partialA
#print FiveCenters.enclosed
#check FiveCenters.gram_nonneg
#check FiveCenters.gram_scale
#check FiveCenters.prefix_step
#check FiveCenters.pair_scale
#check FiveCenters.split_gram
#check FiveCenters.split_value
#check FiveCenters.split_first
#check FiveCenters.projection_price
#check FiveCenters.expected_gain
#check FiveCenters.assign_mean
#check FiveCenters.localization
#check FiveCenters.face_gain
#check FiveCenters.winner_strip
#check FiveCenters.radius_bounds
#check FiveCenters.positive_curve
#check FiveCenters.pin_pressure
#check FiveCenters.diagonal_normalization
#check FiveCenters.pressure_limit
#check FiveCenters.orbit_trace
#check FiveCenters.linear_increment
#check FiveCenters.improved_last
#check FiveCenters.half_angle
#check FiveCenters.last_parameter
#check FiveCenters.split_gain
#check FiveCenters.gram_extra
#check FiveCenters.surcharge_nonneg
#check FiveCenters.advance_bound
#check FiveCenters.advance_fits
#check FiveCenters.advance_score
#check FiveCenters.charge_gram
#check FiveCenters.charge_extra
#check FiveCenters.deficit
#check FiveCenters.uniform_gap
#check FiveCenters.choose_boost
#check FiveCenters.survives_errors
#check FiveCenters.inverse_test
#check FiveCenters.kernel_test
#check FiveCenters.complete_unit
#check FiveCenters.complete_pair
#check FiveCenters.remove_old
#check FiveCenters.remove_old_orthogonal
#check FiveCenters.one_more_prediction
#check FiveCenters.block_constraint
#check FiveCenters.block_score
#check FiveCenters.filter_product
#check FiveCenters.degree_trace
#check FiveCenters.sum_trace
#check FiveCenters.gain_parameter
#check FiveCenters.tail_cost
#check FiveCenters.derivative_order
#check FiveCenters.slope_sign
#check FiveCenters.curve_contact
#check FiveCenters.endpoint_affine
#check FiveCenters.tilt_sum
#check FiveCenters.ratio_step
#check FiveCenters.ratio_propagate
#check FiveCenters.tensor_norm
#check FiveCenters.moment_ratio
#check FiveCenters.third_coefficient
#check FiveCenters.angle_identity
#check FiveCenters.angle_positive
#check FiveCenters.reciprocal_test
#check FiveCenters.chain_multiplier
#check FiveCenters.chain_second
#check FiveCenters.enclose_increment
#check FiveCenters.chord_obstacle
#check FiveCenters.first_zero
#check FiveCenters.no_contact
#check FiveCenters.obstacle_tail
#check FiveCenters.tangent_bound
#check FiveCenters.initial_comparison
#check FiveCenters.large_obstruction
#check FiveCenters.ratio_obstruction
#check FiveCenters.initial_defect
#check FiveCenters.low_terms_sum
#check FiveCenters.series_obstruction
#check FiveCenters.endpoint_upper
#check FiveCenters.bern_lower
#check FiveCenters.cell_positive
#check FiveCenters.clear_geometric
#check FiveCenters.geometric_test
#check FiveCenters.alternative_test
#check FiveCenters.top_test
#check FiveCenters.positive_on_cell
#check FiveCenters.geometric_cell
#check FiveCenters.alternative_cell
#check FiveCenters.top_cell
#check FiveCenters.first_contact_impossible

/- Lemma 6 with scalar initial slack. Supply (12) only for the specified
   modified list and the sum of the scalar and rank-one quadratic forms. -/
open FiveCenters Finset in
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (e : ι → E)
    (parseval : ∀ v, ∑ i, gram v (e i) = ‖v‖^2) (he : ∀ i, ‖e i‖ = 1)
    (v z : ℕ → E) (p m : ℕ) (hpm : p ≤ m) (C : ℕ → E → ℝ)
    {ε M A c g : ℝ} (hε : 0 ≤ ε) (old : fits z m C (fun x => ε*‖x‖^2))
    (ha : 0 < A) (hc : 0 < c) (hs : 2*A*(1+c)*g = 1)
    (hz : mass z p ≤ g^2*mass v p + (Fintype.card ι : ℝ)*ε)
    (compare : (∀ x, 0 ≤ ε*‖x‖^2 + surcharge v z p c g x) →
      fits (advance v z p c g) m C (fun x => ε*‖x‖^2 + surcharge v z p c g x) →
      score v (advance v z p c g) m ≤
        M + A*charge e (fun x => ε*‖x‖^2 + surcharge v z p c g x)) :
    score v z m ≤ M - A*c^2*g^2*mass v p + A*(1+c)*((Fintype.card ι : ℝ)*ε) := by
  have trace : charge e (fun x => ε*‖x‖^2) = (Fintype.card ι : ℝ)*ε := by
    simp [charge, he]
  rw [← trace] at hz ⊢
  exact uniform_gap e parseval v z p m hpm C _ old ha hc hs hz
    (fun x => mul_nonneg hε (sq_nonneg _)) compare
