import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

def angleSign (s c H D F : ℝ) :=
  (2+s^2)*H^2+c^2*(2*H*F-3*D^2)

theorem angle_identity {s c a H D F u v w : ℝ}
    (hu : c*u=a*H)
    (hv : c^3*v=a*(c*D+s*H))
    (hw : c^5*w=a*(c^2*F+3*s*c*D+(1+2*s^2)*H)) :
    c^6*(2*u*w-3*v^2)=a^2*angleSign s c H D F := by
  unfold angleSign
  linear_combination 2*c^5*w*hu + 2*a*H*hw -
    3*(c^3*v+a*(c*D+s*H))*hv

theorem angle_positive {c a h u v y : ℝ} (ha : 0 < a)
    (hy : 0 < y) (he : c^6*(2*h*v-3*u^2)=a^2*y) :
    3*u^2 < 2*h*v := by
  have hp : 0 < c^6*(2*h*v-3*u^2) := he.symm ▸ mul_pos (sq_pos_of_pos ha) hy
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

theorem reciprocal_test {h u v : ℝ} (hv : h*v ≥ 2*u^2) :
    3*u^2 ≤ 2*h*v := by
  nlinarith [sq_nonneg u]

theorem chain_multiplier {T s c : ℝ} (ht : T^2=4-s^2) (hc : c^2+s^2=1)
    (hp : 0 < T) :
    -2*s/T+2*s*c^2/T^3 = -6*s/T^3 := by
  field_simp
  linear_combination -2*s*ht+2*s*hc

theorem chain_second {T s c : ℝ} (ht : T^2=4-s^2) (hp : 0 < T) :
    -6*c/T^3-18*s^2*c/T^5= -6*c*(4+2*s^2)/T^5 := by
  field_simp
  linear_combination -6*c*ht

theorem enclose_increment {A B a b t d l u : ℝ}
    (hl : l ≤ A) (hu : A ≤ u) (hd : a ≤ d) (he : d ≤ b)
    (ht : 0 ≤ t) (hv : B=A+t*d) : l+t*a ≤ B ∧ B ≤ u+t*b := by
  constructor <;> nlinarith

end FiveCenters

#print axioms FiveCenters.angle_identity
#print axioms FiveCenters.angle_positive
#print axioms FiveCenters.reciprocal_test
#print axioms FiveCenters.chain_multiplier
#print axioms FiveCenters.chain_second
#print axioms FiveCenters.enclose_increment
