import Mathlib

/-!
# Endo reversible words

Source: https://mathoverflow.net/questions/430791
Credit: @MBMMurad

The question: "Let w be a word in free group F on finitely many generators. We will look at w as
word map on groups. It is clear that there exists an endomorphism φ of F such that φ(w) = w⁻¹ if
and only if for every group G, the image of word map (Im(w)) is closed with respect to inverse. My
question is if w has a property which is for every finite group G, if g ∈ Im(w) then g⁻¹ ∈ Im(w),
then does there exist an endomorphism θ of free group F such that θ(w) = w⁻¹." No answer has been
posted.

Formalization notes:
* `F` is `FreeGroup (Fin n)`. The word map of `w` on a group `G` sends `g : Fin n → G` to
  `FreeGroup.lift g w`, the value of `w` at `g`; `wordImage w G` is its image.
* `main`: if for every finite group `G` (in `Type`) the image is closed under inverses, then some
  endomorphism `θ` of `F` maps `w` to `w⁻¹`.
-/

namespace OMA.S_mo_430791

/-- The image of the word map of `w` on `G`. -/
def wordImage {n : ℕ} (w : FreeGroup (Fin n)) (G : Type) [Group G] : Set G :=
  Set.range fun g : Fin n → G => FreeGroup.lift g w

/-- A word whose word map has inverse-closed image on every finite group is mapped to its inverse
by an endomorphism of the free group. -/
theorem main : ∀ (n : ℕ) (w : FreeGroup (Fin n)),
    (∀ (G : Type) [Group G] [Finite G], ∀ x ∈ wordImage w G, x⁻¹ ∈ wordImage w G) →
      ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
  sorry

end OMA.S_mo_430791
