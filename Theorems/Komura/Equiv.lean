import Mathlib
import Theorems.Komura.A
import Theorems.Komura.B

/-!
# Kōmura's theorem: A ↔ B (Euler)

The two statements are matched piece by piece (never by proving either one):
* reflexivity: surjectivity of `inclusionInDoubleDual` vs. the hand-written bidual condition;
* absolute continuity: Mathlib's `AbsolutelyContinuousOnInterval` vs. the ε–δ definition over
  `Fin n`-indexed families of ordered, disjoint intervals;
* conclusions: `deriv φ` vs. an existential `φ'` (A → B: take `φ' = deriv φ`; B → A: `φ'` agrees
  with `deriv φ` almost everywhere on `[0, T]`), `Icc` vs. `Ioc` integrals.
A is stated at universe `u`; B at `Type`, so the equivalence is with `A.Statement.{0}`.
-/

namespace TuriMath.Komura

open MeasureTheory Set

/-- B's ε–δ absolute continuity hypothesis. -/
def BAC {X : Type} [NormedAddCommGroup X] (T : ℝ) (φ : ℝ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (n : ℕ) (a b : Fin n → ℝ),
          (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ T) →
          (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
          ∑ i, (b i - a i) < δ →
          ∑ i, ‖φ (b i) - φ (a i)‖ < ε

theorem refl_iff (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ↔
      (∀ Φ : (X →L[ℝ] ℝ) →L[ℝ] ℝ, ∃ x : X, ∀ f : X →L[ℝ] ℝ, Φ f = f x) := by
  constructor
  · intro h Φ
    obtain ⟨x, hx⟩ := h Φ
    exact ⟨x, fun f => by rw [← hx]; rfl⟩
  · intro h Φ
    obtain ⟨x, hx⟩ := h Φ
    exact ⟨x, by ext f; rw [hx]; rfl⟩

theorem ac_to_bac {X : Type} [NormedAddCommGroup X] {T : ℝ} (hT : 0 < T) {φ : ℝ → X}
    (hac : AbsolutelyContinuousOnInterval φ 0 T) : BAC T φ := by
  intro ε hε
  rw [absolutelyContinuousOnInterval_iff] at hac
  obtain ⟨δ, hδ, h⟩ := hac ε hε
  refine ⟨δ, hδ, fun n a b hab hdisj hsum => ?_⟩
  let E : ℕ × (ℕ → ℝ × ℝ) := (n, fun i => if h : i < n then (a ⟨i, h⟩, b ⟨i, h⟩) else (0, 0))
  have hE : E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 T := by
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi' : i < n := Finset.mem_range.1 hi
      simp only [E, dif_pos hi', Set.uIcc_of_le hT.le, mem_Icc]
      have := hab ⟨i, hi'⟩
      exact ⟨⟨this.1, by linarith [this.2.1, this.2.2]⟩, ⟨by linarith [this.1, this.2.1], this.2.2⟩⟩
    · intro i hi j hj hij
      have hi' : i < n := Finset.mem_range.1 hi
      have hj' : j < n := Finset.mem_range.1 hj
      simp only [E, dif_pos hi', dif_pos hj', Function.onFun]
      have hne : (⟨i, hi'⟩ : Fin n) ≠ ⟨j, hj'⟩ := fun h => hij (by simpa using h)
      have h1 := (hab ⟨i, hi'⟩).2.1
      have h2 := (hab ⟨j, hj'⟩).2.1
      rw [Set.uIoc_of_le h1, Set.uIoc_of_le h2, Set.disjoint_left]
      intro x hx hy
      rcases hdisj _ _ hne with h | h
      · simp only [mem_Ioc] at hx hy; linarith [hx.2, hy.1]
      · simp only [mem_Ioc] at hx hy; linarith [hx.1, hy.2]
  have hs1 : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 = ∑ i, (b i - a i) := by
    rw [Finset.sum_range (fun i => dist (E.2 i).1 (E.2 i).2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [E, dif_pos i.2, Real.dist_eq]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [(hab i).2.1])]
  have hs2 : ∑ i ∈ Finset.range E.1, dist (φ (E.2 i).1) (φ (E.2 i).2) =
      ∑ i, ‖φ (b i) - φ (a i)‖ := by
    rw [Finset.sum_range (fun i => dist (φ (E.2 i).1) (φ (E.2 i).2))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [E, dif_pos i.2, dist_eq_norm]
    rw [norm_sub_rev]
  have := h E hE (by rw [hs1]; exact hsum)
  rwa [hs2] at this

theorem bac_to_ac {X : Type} [NormedAddCommGroup X] {T : ℝ} (hT : 0 < T) {φ : ℝ → X}
    (hB : BAC T φ) : AbsolutelyContinuousOnInterval φ 0 T := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hB ε hε
  refine ⟨δ, hδ, fun ⟨n, I⟩ hE hsum => ?_⟩
  simp only at hsum ⊢
  let lo : ℕ → ℝ := fun i => min (I i).1 (I i).2
  let hi : ℕ → ℝ := fun i => max (I i).1 (I i).2
  let s : Finset ℕ := (Finset.range n).filter (fun i => lo i < hi i)
  have hd : ∀ i, dist (I i).1 (I i).2 = hi i - lo i := fun i => by
    simp only [lo, hi, Real.dist_eq]
    rcases le_total (I i).1 (I i).2 with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith), min_eq_left h, max_eq_right h]
    · rw [abs_of_nonneg (by linarith), min_eq_right h, max_eq_left h]
  have hdφ : ∀ i, dist (φ (I i).1) (φ (I i).2) = ‖φ (hi i) - φ (lo i)‖ := fun i => by
    simp only [lo, hi, dist_eq_norm]
    rcases le_total (I i).1 (I i).2 with h | h
    · rw [min_eq_left h, max_eq_right h, norm_sub_rev]
    · rw [min_eq_right h, max_eq_left h]
  have hz : ∀ i, ¬ lo i < hi i → hi i - lo i = 0 := fun i hi' => by
    have : hi i ≤ lo i := not_lt.1 hi'
    have : lo i ≤ hi i := min_le_max
    linarith
  have hsum1 : ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 = ∑ i ∈ s, (hi i - lo i) := by
    simp only [hd]
    rw [Finset.sum_filter_of_ne]
    intro i _ hne
    by_contra hc
    exact hne (hz i hc)
  have hsum2 : ∑ i ∈ Finset.range n, dist (φ (I i).1) (φ (I i).2) =
      ∑ i ∈ s, ‖φ (hi i) - φ (lo i)‖ := by
    simp only [hdφ]
    rw [Finset.sum_filter_of_ne]
    intro i _ hne
    by_contra hc
    have : hi i = lo i := le_antisymm (not_lt.1 hc) min_le_max
    rw [this] at hne
    simp at hne
  let e := s.equivFin
  have key := h s.card (fun k => lo (e.symm k)) (fun k => hi (e.symm k)) ?_ ?_ ?_
  · rw [hsum1] at *
    rw [hsum2]
    have e2 : ∑ k : Fin s.card, ‖φ (hi (e.symm k)) - φ (lo (e.symm k))‖ =
        ∑ i ∈ s, ‖φ (hi i) - φ (lo i)‖ := by
      rw [Equiv.sum_comp e.symm (fun x : s => ‖φ (hi x) - φ (lo x)‖)]
      exact Finset.sum_coe_sort s (fun i => ‖φ (hi i) - φ (lo i)‖)
    rw [← e2]; exact key
  · intro k
    have hk := e.symm k
    have hmem : (e.symm k).1 ∈ Finset.range n := (Finset.mem_filter.1 (e.symm k).2).1
    have := hE.1 _ hmem
    rw [Set.uIcc_of_le hT.le] at this
    simp only [mem_Icc] at this
    refine ⟨?_, (Finset.mem_filter.1 (e.symm k).2).2.le, ?_⟩
    · exact le_min this.1.1 this.2.1
    · exact max_le this.1.2 this.2.2
  · intro k l hkl
    have hne : ((e.symm k : s) : ℕ) ≠ (e.symm l : s) := fun h =>
      hkl (e.symm.injective (Subtype.ext h))
    have hk := (Finset.mem_filter.1 (e.symm k).2)
    have hl := (Finset.mem_filter.1 (e.symm l).2)
    have hdis := hE.2 hk.1 hl.1 hne
    simp only [Function.onFun, Set.uIoc] at hdis
    rw [Set.Ioc_disjoint_Ioc] at hdis
    have hk2 := hk.2
    have hl2 := hl.2
    simp only [lo, hi] at hdis hk2 hl2 ⊢
    rw [min_le_iff] at hdis
    rcases hdis with h | h <;> rw [le_max_iff] at h <;> rcases h with h | h <;>
      first | (left; exact h) | (right; exact h) | (exfalso; linarith)
  · have e1 : ∑ k : Fin s.card, (hi (e.symm k) - lo (e.symm k)) = ∑ i ∈ s, (hi i - lo i) := by
      rw [Equiv.sum_comp e.symm (fun x : s => hi x - lo x)]
      exact Finset.sum_coe_sort s (fun i => hi i - lo i)
    rw [e1, ← hsum1]; exact hsum


/-- Kōmura's theorem: statement A (at universe 0) is equivalent to statement B. -/
theorem equiv : A.Statement.{0} ↔ B.Statement := by
  constructor
  · intro hA X _ _ _ hrefl T hT φ hbac
    obtain ⟨hdiff, hint, hform⟩ :=
      hA X ((refl_iff X).2 hrefl) T hT φ (bac_to_ac hT hbac)
    refine ⟨deriv φ, ⟨{t | ¬ (t ∈ Icc 0 T → DifferentiableAt ℝ φ t)}, ae_iff.1 hdiff, ?_⟩,
      hint, ?_⟩
    · intro t ht hN
      have : t ∈ Icc 0 T → DifferentiableAt ℝ φ t := by
        by_contra hc; exact hN hc
      exact (this ⟨ht.1.le, ht.2.le⟩).hasDerivAt
    · intro t ht
      rw [hform t ht, intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  · intro hB X _ _ _ hrefl T hT φ hac
    obtain ⟨φ', ⟨N, hN, hd⟩, hint, hform⟩ :=
      hB X ((refl_iff X).1 hrefl) T hT φ (ac_to_bac hT hac)
    have hN' : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
    have h02 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({0, T} : Set ℝ) :=
      (Set.toFinite _).countable.ae_notMem _
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc 0 T → HasDerivAt φ (φ' t) t := by
      filter_upwards [hN', h02] with t h1 h2 ht
      have : t ≠ 0 ∧ t ≠ T := by simpa [not_or] using h2
      exact hd t ⟨lt_of_le_of_ne ht.1 (Ne.symm this.1), lt_of_le_of_ne ht.2 this.2⟩ h1
    have hae' : deriv φ =ᵐ[volume.restrict (Icc 0 T)] φ' := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae] with t ht h using (ht h).deriv
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hae] with t ht h using (ht h).differentiableAt
    · exact hint.congr_fun_ae hae'.symm
    · intro t ht
      rw [hform t ht, intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
      congr 1
      apply integral_congr_ae
      have : Ioc 0 t ⊆ Icc 0 T := fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩
      exact (ae_restrict_of_ae_restrict_of_subset this hae').mono fun x hx => hx.symm

end TuriMath.Komura
