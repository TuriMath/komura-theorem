import Mathlib

/-!
# Kōmura's theorem — statement B (Gauss, formalizer B)

Source (issue TuriMath/komura-theorem#1, Wikipedia "Kōmura's theorem", Showalter Thm III.1.7):

> Let (X, ‖ ‖) be a reflexive Banach space and let φ : [0, T] → X be absolutely continuous.
> Then φ is (strongly) differentiable almost everywhere, the derivative φ′ lies in the Bochner
> space L1([0, T]; X), and, for all 0 ≤ t ≤ T, φ(t) = φ(0) + ∫_0^t φ′(s) ds.

Mapping, one line per part of the quote:
* "T" (T > 0, per the issue notes)              ↦ `∀ T : ℝ, 0 < T → …`
* "Banach space (X, ‖ ‖)" over ℝ                 ↦ `X : Type`, `[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`
* "reflexive"                                   ↦ every continuous linear functional `Φ` on the dual
                                                   `X →L[ℝ] ℝ` is evaluation at some point `x : X`
                                                   (surjectivity of the canonical map into the bidual,
                                                   written out by hand)
* "φ : [0, T] → X"                               ↦ `φ : ℝ → X`; only its values on `[0, T]` are used
* "absolutely continuous" (ε–δ, issue notes)    ↦ for all `ε > 0` there is `δ > 0` such that for every
                                                   finite family `(a i, b i)`, `i : Fin n`, of pairwise
                                                   disjoint subintervals of `[0, T]` with
                                                   `∑ (b i - a i) < δ` we have `∑ ‖φ (b i) - φ (a i)‖ < ε`
* "differentiable almost everywhere"            ↦ there are `φ' : ℝ → X` and a Lebesgue-null set `N`
                                                   with `HasDerivAt φ (φ' t) t` (norm topology) for every
                                                   `t ∈ (0, T) \ N` (the endpoints are a null set too)
* "φ′ lies in L1([0, T]; X)"                    ↦ `IntegrableOn φ' (Set.Icc 0 T)` (Bochner integrable)
* "for all 0 ≤ t ≤ T, φ(t) = φ(0) + ∫_0^t φ′"   ↦ `∀ t ∈ Set.Icc 0 T, φ t = φ 0 + ∫ s in Set.Icc 0 t, φ' s`

Phrasing notes: `φ'` is existential rather than `deriv φ`; any two such `φ'` agree a.e., so
integrability and the integral do not depend on the choice. Disjointness of the open intervals
`(a i, b i)` is written as `b i ≤ a j ∨ b j ≤ a i` for `i ≠ j`. `X` ranges over `Type` (universe 0).
-/

namespace TuriMath.Komura.B

open MeasureTheory

/-- Kōmura's theorem: an absolutely continuous map from `[0, T]` into a reflexive real Banach space
is differentiable a.e., its derivative is Bochner integrable on `[0, T]`, and it is the integral of
its derivative at every point of `[0, T]`. -/
def Statement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    -- reflexive: every element of the bidual is evaluation at a point of `X`
    (∀ Φ : (X →L[ℝ] ℝ) →L[ℝ] ℝ, ∃ x : X, ∀ f : X →L[ℝ] ℝ, Φ f = f x) →
    ∀ (T : ℝ), 0 < T → ∀ (φ : ℝ → X),
      -- absolutely continuous on `[0, T]`
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (n : ℕ) (a b : Fin n → ℝ),
          (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ T) →
          (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
          ∑ i, (b i - a i) < δ →
          ∑ i, ‖φ (b i) - φ (a i)‖ < ε) →
      ∃ φ' : ℝ → X,
        -- strongly differentiable off a null set, with derivative `φ'`
        (∃ N : Set ℝ, volume N = 0 ∧
          ∀ t ∈ Set.Ioo 0 T, t ∉ N → HasDerivAt φ (φ' t) t) ∧
        -- `φ'` is in `L¹([0, T]; X)`
        IntegrableOn φ' (Set.Icc 0 T) ∧
        -- the fundamental theorem of calculus, at every point of `[0, T]`
        ∀ t ∈ Set.Icc (0 : ℝ) T, φ t = φ 0 + ∫ s in Set.Icc 0 t, φ' s

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- `ℝ` is reflexive in the hand-written sense: take `x = Φ id`. -/
example : ∀ Φ : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ, ∃ x : ℝ, ∀ f : ℝ →L[ℝ] ℝ, Φ f = f x := by
  intro Φ
  refine ⟨Φ (ContinuousLinearMap.id ℝ ℝ), fun f => ?_⟩
  have hf : f = f 1 • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp
  conv_lhs => rw [hf]
  rw [map_smul, smul_eq_mul]
  conv_rhs => rw [hf]
  simp

/-- The identity `φ t = t` into `ℝ` is absolutely continuous on `[0, 1]` (take `δ = ε`). -/
example : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (a b : Fin n → ℝ),
      (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ (1 : ℝ)) →
      (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
      ∑ i, (b i - a i) < δ →
      ∑ i, ‖(fun t : ℝ => t) (b i) - (fun t : ℝ => t) (a i)‖ < ε := by
  intro ε hε
  refine ⟨ε, hε, fun n a b hab _ hsum => ?_⟩
  have : ∀ i, ‖(fun t : ℝ => t) (b i) - (fun t : ℝ => t) (a i)‖ = b i - a i := by
    intro i
    simp only [Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith [(hab i).2.1])
  simp only [this]
  exact hsum

/-- A family of two disjoint intervals in `[0, 1]` satisfies the family hypotheses:
`(0, 1/4)` and `(1/2, 3/4)`, total length `1/2`. -/
example :
    let a : Fin 2 → ℝ := ![0, 1/2]
    let b : Fin 2 → ℝ := ![1/4, 3/4]
    (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ (1 : ℝ)) ∧
    (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) ∧ ∑ i, (b i - a i) = 1/2 := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [a, b] <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a, b] <;> norm_num
  · simp [a, b, Fin.sum_univ_two]; norm_num

/-! ## Concrete checks of the conclusion -/

/-- For `φ t = t` on `[0, 1]` with `φ' = 1`, the formula at `t = 1/2` reads
`1/2 = 0 + ∫ over [0, 1/2] of 1 = 1/2`, which holds. -/
example : (fun t : ℝ => t) (1/2) = (fun t : ℝ => t) 0 + ∫ _ in Set.Icc (0 : ℝ) (1/2), (1 : ℝ) := by
  simp

/-- For `φ t = t` the derivative `1` is integrable on `[0, 1]`. -/
example : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) := by
  exact integrableOn_const (by simp [Real.volume_Icc]) (by simp)

/-- For `φ t = t`, `HasDerivAt φ 1 t` holds everywhere, so `N = ∅` works. -/
example : ∃ N : Set ℝ, volume N = 0 ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ N → HasDerivAt (fun t : ℝ => t) ((fun _ => (1 : ℝ)) t) t :=
  ⟨∅, by simp, fun t _ _ => hasDerivAt_id t⟩

/-- For a constant map `φ t = v` into any Banach space, `φ' = 0` gives `v = v + ∫ 0`. -/
example {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (v : X) (t : ℝ) :
    (fun _ : ℝ => v) t = (fun _ : ℝ => v) 0 + ∫ _ in Set.Icc 0 t, (0 : X) := by
  simp

end TuriMath.Komura.B
