import Mathlib

/-!
# Sandwiching ellipses between planar convex bodies

Source: https://mathoverflow.net/questions/479376
Credit: @MBMMurad

The question: "Let K and L be planar convex bodies which are not ellipses. Does there exist an
affine image K' of K such that K' ⊂ L [and] no ellipse E satisfies K' ⊂ E ⊂ L?" (The asker is
also interested in a centrally symmetric variant with linear images.) The comments settle the
case where `K` is a triangle and the case where `K` and `L` are not strictly convex, and sketch
an argument that leaves other cases open. No answer has been posted.

Formalization notes:
* The plane is `EuclideanSpace ℝ (Fin 2)`. A convex body is a compact convex set with nonempty
  interior; an ellipse is a filled ellipse, the image of the closed unit disk under an invertible
  affine map; an affine image of `K` is its image under an invertible affine map.
* `⊂` is read as `⊆`. Strictness would change nothing in the second condition, since neither `K'`
  (an affine image of a non-ellipse) nor `L` is an ellipse.
* `main` is the main question; the centrally symmetric variant is not included.
-/

namespace OMA.S_mo_479376

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A convex body in the plane: compact, convex, with nonempty interior. -/
def IsConvexBody (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A (filled) ellipse: the image of the closed unit disk under an invertible affine map. -/
def IsEllipse (E : Set Plane) : Prop :=
  ∃ g : Plane ≃ᵃ[ℝ] Plane, E = g '' Metric.closedBall 0 1

/-- For planar convex bodies `K`, `L` that are not ellipses, some affine image of `K` lies in `L`
and no ellipse fits between them. -/
theorem main : ∀ K L : Set Plane, IsConvexBody K → IsConvexBody L → ¬ IsEllipse K →
    ¬ IsEllipse L → ∃ g : Plane ≃ᵃ[ℝ] Plane, g '' K ⊆ L ∧
      ∀ E : Set Plane, IsEllipse E → ¬ (g '' K ⊆ E ∧ E ⊆ L) := by
  sorry

end OMA.S_mo_479376
