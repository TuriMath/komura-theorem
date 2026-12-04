import Mathlib

/-!
# Kōmura's theorem: statement A (Noether)

Source (issue TuriMath/komura-theorem#1; Wikipedia "Kōmura's theorem" § Statement, citing
Showalter, *Monotone Operators in Banach Space and Nonlinear PDE*, Thm III.1.7):

> Let (X, ‖ ‖) be a reflexive Banach space and let φ : [0, T] → X be absolutely continuous.
> Then φ is (strongly) differentiable almost everywhere, the derivative φ′ lies in the Bochner
> space L1([0, T]; X), and, for all 0 ≤ t ≤ T, φ(t) = φ(0) + ∫_0^t φ′(s) ds.
-/

namespace TuriMath.Komura.A

open MeasureTheory Set

universe u

/-- Kōmura's theorem. Line-by-line mapping of the source to the Lean:

* "(X, ‖ ‖) a Banach space" ↦ `X : Type u` with `[NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]`: a complete real normed space. Real scalars per the issue notes. `Type u`,
  universe-polymorphic, so no size restriction on `X`.
* "reflexive" ↦ `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)`: the canonical map
  `X → X**`, `x ↦ (f ↦ f x)`, is onto (it is always an isometric embedding).
* "[0, T]" ↦ `T : ℝ` with `0 < T` (the issue notes fix T > 0); the interval is `Icc 0 T`.
* "φ : [0, T] → X" ↦ `φ : ℝ → X`. Mathlib convention: a total function on `ℝ`, only its values on
  `Icc 0 T` matter. Every hypothesis and conclusion below looks only at `Icc 0 T`, except
  `DifferentiableAt` at a point of `Icc 0 T`, which is decided by values near that point; this is
  the same as differentiability of `φ|[0,T]` at interior points, and the endpoints are a null set.
* "φ absolutely continuous" ↦ `AbsolutelyContinuousOnInterval φ 0 T` (Mathlib; equivalent to the
  ε–δ definition over finite disjoint families of subintervals by
  `absolutelyContinuousOnInterval_iff`).
* "φ is (strongly) differentiable almost everywhere" ↦
  `∀ᵐ t ∂volume, t ∈ Icc 0 T → DifferentiableAt ℝ φ t`: for Lebesgue-a.e. `t ∈ [0, T]`, φ is
  Fréchet differentiable at `t` in the norm topology of `X`.
* "the derivative φ′" ↦ `deriv φ`. It equals the a.e.-defined derivative wherever the latter
  exists, i.e. a.e. on `[0, T]`, so the L¹ class and the integrals are the same.
* "φ′ ∈ L1([0, T]; X)" (Bochner) ↦ `IntegrableOn (deriv φ) (Icc 0 T) volume`: a.e. strongly
  measurable with finite `∫ ‖φ′‖` on `[0, T]` — exactly membership in the Bochner space.
* "for all 0 ≤ t ≤ T" ↦ `∀ t ∈ Icc 0 T` (every `t`, not a.e.).
* "φ(t) = φ(0) + ∫_0^t φ′(s) ds" ↦ `φ t = φ 0 + ∫ s in (0 : ℝ)..t, deriv φ s`: the Bochner
  interval integral from 0 to t (over `Ioc 0 t`, same as `[0, t]` up to a null set).
* All three conclusions are joined with `∧`; none is dropped.
-/
def Statement : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) →
    ∀ (T : ℝ), 0 < T →
    ∀ (φ : ℝ → X), AbsolutelyContinuousOnInterval φ 0 T →
      (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc 0 T → DifferentiableAt ℝ φ t) ∧
      IntegrableOn (deriv φ) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, φ t = φ 0 + ∫ s in (0 : ℝ)..t, deriv φ s

/-! ## Sanity section

The hypotheses can all hold at once: `X = ℝ` (a reflexive Banach space), `T = 1`, and
`φ = id`, which is absolutely continuous on `[0, 1]` (it is 1-Lipschitz). -/

/-- All hypotheses at once, for `X = ℝ`, `T = 1`, `φ = id`. The first conjunct is reflexivity
of `ℝ`: a functional `F` on `ℝ**` is evaluation at `F id`, since every `g ∈ ℝ*` is `g 1 • id`. -/
example : ∃ (T : ℝ) (φ : ℝ → ℝ),
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧ 0 < T ∧
    AbsolutelyContinuousOnInterval φ 0 T := by
  refine ⟨1, id, ?_, one_pos, ?_⟩
  · intro F
    refine ⟨F (ContinuousLinearMap.id ℝ ℝ), ?_⟩
    ext g
    have hg : g = g 1 • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp
    simp only [NormedSpace.dual_def]
    conv_rhs => rw [hg]
    rw [map_smul, smul_eq_mul, mul_comm]
    conv_lhs => rw [← mul_one (F (ContinuousLinearMap.id ℝ ℝ)), ← smul_eq_mul, map_smul]
    simp
  · exact (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval

end TuriMath.Komura.A
