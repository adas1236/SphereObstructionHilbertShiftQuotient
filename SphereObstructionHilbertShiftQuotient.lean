import SphereObstructionHilbertShiftQuotient.Support.Basic
import SphereObstructionHilbertShiftQuotient.Support.Coding
import SphereObstructionHilbertShiftQuotient.Support.Distortion
import SphereObstructionHilbertShiftQuotient.Support.FlatTori
import SphereObstructionHilbertShiftQuotient.Support.Gaussian
import SphereObstructionHilbertShiftQuotient.Support.Obstruction
import SphereObstructionHilbertShiftQuotient.Support.SphereQuotient
import SphereObstructionHilbertShiftQuotient.Support.Summation

set_option linter.style.header false

/-!
# Infinite Hilbert distortion of the shift quotient of the Hilbert sphere

Let `H = ℓ²(ℤ; ℝ)` and let `S` be the bilateral shift. The main theorem is
`shiftSphereQuotientChordalHilbertDistortion_eq_top`:
`c₂(Sphere(H) / ⟨S⟩, d_ch) = ∞`.

This file defines the Hilbert space, its unit sphere, the shift action, the orbit quotient,
the chordal quotient metric, and Hilbert distortion used in that statement. The proofs come
from the library in `SphereObstructionHilbertShiftQuotient/Support/`.

The angular metric version and the unbounded finite-distortion profile are recorded afterwards.
-/

namespace SphereObstructionHilbertShiftQuotient

universe u v

noncomputable section

/-- The real Hilbert space `ℓ²(ℤ)`, modeled by square-summable real sequences. -/
abbrev shiftHilbertSpace : Type := lp (fun _ : ℤ => ℝ) 2

/-- The unit sphere in `ℓ²(ℤ; ℝ)`. -/
abbrev shiftHilbertSphere : Type := Metric.sphere (0 : shiftHilbertSpace) 1

/-- The integer powers of the bilateral shift: `(Sᵏ x)(n) = x(n - k)`. -/
def shiftAction (k : ℤ) (x : shiftHilbertSphere) : shiftHilbertSphere :=
  ⟨⟨fun n => (x : shiftHilbertSpace) (n - k),
    lp.memℓp (Support.shiftAction k x).val⟩,
    (Support.shiftAction k x).property⟩

/-- Two unit vectors represent the same orbit when one is an integer shift of the other. -/
def shiftOrbitSetoid : Setoid shiftHilbertSphere where
  r x y := ∃ k : ℤ, y = shiftAction k x
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨0, ?_⟩
      ext n
      simp [shiftAction]
    · rintro x y ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      ext n
      simp [shiftAction]
    · rintro x y z ⟨a, rfl⟩ ⟨b, rfl⟩
      refine ⟨b + a, ?_⟩
      ext n
      simp [shiftAction, sub_sub]

/-- The quotient `Sphere(ℓ²(ℤ; ℝ)) / ⟨S⟩` by the bilateral shift. -/
def shiftSphereQuotient : Type := Quotient shiftOrbitSetoid

/-- The quotient map sending a unit vector to its shift orbit. -/
def shiftQuotientMk : shiftHilbertSphere → shiftSphereQuotient :=
  Quotient.mk shiftOrbitSetoid

/--
The chordal quotient metric, `d_ch([x], [y]) = inf_{k ∈ ℤ} ‖x - Sᵏ y‖`.

The infimum is taken in `ℝ≥0∞` and converted to a real distance. The support library
proves the metric laws; the distance formula is given explicitly here.
-/
@[reducible]
def shiftChordalMetric : PseudoMetricSpace shiftSphereQuotient where
  dist x y := (⨅ k : ℤ, edist (Quotient.out x) (shiftAction k (Quotient.out y))).toReal
  dist_self := Support.shiftChordalMetric.dist_self
  dist_comm := Support.shiftChordalMetric.dist_comm
  dist_triangle := Support.shiftChordalMetric.dist_triangle

/-- The least Hilbert-space bilipschitz distortion of a pseudometric space. -/
def hilbertDistortion (X : Type u) [PseudoMetricSpace X] : ENNReal :=
  sInf {D : ENNReal |
    1 ≤ D ∧
      ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
          (_ : CompleteSpace H),
        ∃ f : X → H, ∃ scale : ℝ,
          0 < scale ∧
            ∀ x y : X,
              ENNReal.ofReal (scale * dist x y) ≤ ENNReal.ofReal ‖f x - f y‖ ∧
                ENNReal.ofReal ‖f x - f y‖ ≤ D * ENNReal.ofReal (scale * dist x y)}

/-- The shift sphere quotient has infinite Hilbert distortion for the chordal metric. -/
theorem shiftSphereQuotientChordalHilbertDistortion_eq_top :
    (letI : PseudoMetricSpace shiftSphereQuotient := shiftChordalMetric;
      hilbertDistortion shiftSphereQuotient = ⊤) := by
  exact Support.shiftSphereQuotientChordalHilbertDistortion_eq_top

/-- The angular quotient metric, `d_ang([x], [y]) = inf_{k ∈ ℤ} angle(x, Sᵏ y)`. -/
@[reducible]
def shiftAngularMetric : PseudoMetricSpace shiftSphereQuotient where
  dist x y := (⨅ k : ℤ, ENNReal.ofReal
    (InnerProductGeometry.angle ((Quotient.out x : shiftHilbertSphere) : shiftHilbertSpace)
      (shiftAction k (Quotient.out y) : shiftHilbertSpace))).toReal
  dist_self x := by
    exact Support.shiftAngularMetric.dist_self x
  dist_comm x y := by
    exact Support.shiftAngularMetric.dist_comm x y
  dist_triangle x y z := by
    exact Support.shiftAngularMetric.dist_triangle x y z

/-- The shift sphere quotient has infinite Hilbert distortion for chordal and angular metrics. -/
theorem shiftSphereQuotientInfiniteHilbertDistortion :
    (letI : PseudoMetricSpace shiftSphereQuotient := shiftChordalMetric;
      hilbertDistortion shiftSphereQuotient = ⊤) ∧
      (letI : PseudoMetricSpace shiftSphereQuotient := shiftAngularMetric;
        hilbertDistortion shiftSphereQuotient = ⊤) := by
  exact Support.shiftSphereQuotientInfiniteHilbertDistortion

/-- The finite Hilbert-distortion profile of the shift sphere quotient is unbounded. -/
theorem shiftSphereQuotientFiniteDistortionProfileUnbounded :
    (letI : PseudoMetricSpace shiftSphereQuotient := shiftChordalMetric;
      ∀ C : ENNReal, C < ⊤ →
        ∃ F : Finset shiftSphereQuotient,
          C ≤ hilbertDistortion {x : shiftSphereQuotient // x ∈ F}) := by
  exact Support.shiftSphereQuotientFiniteDistortionProfileUnbounded

end

end SphereObstructionHilbertShiftQuotient
