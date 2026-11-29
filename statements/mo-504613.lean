import Mathlib

/-!
# Is convolution in ℓ₁(ℤ) an open map?

Source: https://mathoverflow.net/questions/504613
Credit: @MBMMurad

The question: "Is the convolution map m : ℓ₁(ℤ) × ℓ₁(ℤ) → ℓ₁(ℤ) open? Equivalently, is
multiplication in the Wiener algebra open? (We work with complex scalars.)" The asker notes that
it is not uniformly open. In the comments the asker confirms that "open" means that the
convolution of two open sets is open. No answer has been posted.

Formalization notes:
* `L1` is `ℓ₁(ℤ)` with complex scalars (`lp (fun _ : ℤ => ℂ) 1`), and
  `conv a b n = ∑_k a k * b (n - k)`. For `a, b ∈ ℓ₁` this series converges absolutely, so the
  `tsum` is the usual sum; the convolution of two elements of `ℓ₁` lies in `ℓ₁`.
* A map on `ℓ₁ × ℓ₁` is open iff the image of every product `U × V` of open sets is open (images
  commute with unions, and these products form a basis). `main` states this: for open `U, V`, the
  set of convolutions `a * b` with `a ∈ U`, `b ∈ V` is open in `ℓ₁`.
-/

namespace OMA.S_mo_504613

/-- `ℓ₁(ℤ)` with complex scalars. -/
abbrev L1 : Type := lp (fun _ : ℤ => ℂ) 1

/-- The convolution `(a * b)(n) = ∑_k a(k) b(n - k)`. -/
noncomputable def conv (a b : L1) : ℤ → ℂ := fun n => ∑' k : ℤ, a k * b (n - k)

/-- Convolution on `ℓ₁(ℤ)` is an open map: the convolution of two open sets is open. -/
theorem main : ∀ U V : Set L1, IsOpen U → IsOpen V →
    IsOpen {c : L1 | ∃ a ∈ U, ∃ b ∈ V, ⇑c = conv a b} := by
  sorry

end OMA.S_mo_504613
