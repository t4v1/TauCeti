/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Basic
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
import TauCeti.Analysis.Calculus.Morse.MorseSmale.SinglePair
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Surjective
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Fredholm
import TauCeti.Analysis.Calculus.Morse.CompactSublevel
import TauCeti.Analysis.Calculus.Morse.LevelSlice
import TauCeti.Dynamics.Flow.LevelCrossing

/-!
# Morse–Smale functions are dense among the admissible perturbations

WORK IN PROGRESS: module documentation to be written with the final theorem.
-/

public section

open Set Filter Topology MeasureTheory Module
open scoped Gradient NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {K : ℝ≥0} {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ι → E → ℝ} {k : κ → E → ℝ}

/-! ### Perturbing a perturbation by a second family -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Perturbations by two families commute. -/
theorem perturb_perturb_comm (f : E → ℝ) (h : ι → E → ℝ) (k : κ → E → ℝ)
    (s : EuclideanSpace ℝ ι) (s' : EuclideanSpace ℝ κ) :
    perturb (perturb f h s) k s' = perturb (perturb f k s') h s := by
  ext x
  simp only [perturb_apply]
  ring

/-- **Orbit segments stay in an open set under small perturbations.** If the orbit of `x` under the
negative-gradient flow of `f` lies in an open set `U` between the times `0` and `T`, then for all
sufficiently small `s` so does its orbit under the negative-gradient flow of `perturb f h s`. -/
theorem eventually_forall_mem_uIcc_negativeGradientFlow_perturb_mem (hd : Differentiable ℝ f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) {U : Set E} (hU : IsOpen U) {x : E} {T : ℝ}
    (hx : ∀ τ ∈ uIcc 0 T, negativeGradientFlow f hf τ x ∈ U) :
    ∀ᶠ s in 𝓝 (0 : EuclideanSpace ℝ ι), ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ τ ∈ uIcc 0 T, negativeGradientFlow (perturb f h s) hf' τ x ∈ U := by
  set Φ := perturbedFlow f h hf hh hc
  have hcont : Continuous fun z : EuclideanSpace ℝ ι × ℝ ↦ (Φ z.2 (x, z.1)).1 :=
    continuous_fst.comp (Φ.continuous continuous_snd (continuous_const.prodMk continuous_fst))
  have hev : ∀ᶠ s in 𝓝 (0 : EuclideanSpace ℝ ι), ∀ τ ∈ uIcc 0 T, (Φ τ (x, s)).1 ∈ U :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun τ hτ ↦
      hcont.continuousAt.eventually (hU.mem_nhds (by
        simp only [Φ, perturbedFlow_apply_zero]
        exact hx τ hτ))
  filter_upwards [hev, Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ ι) one_pos]
    with s hs hs1 K' hf' τ hτ
  have h1 := hs τ hτ
  rwa [perturbedFlow_apply_of_norm_le hd hf hh hc (by simpa using hs1) hf'] at h1

/-- **A perturbation that an orbit segment avoids does not change the perturbed flow along it.**
If the orbit of `x` under the negative-gradient flow of `f` avoids the supports of a family `k`
between the times `0` and `T`, then for all sufficiently small parameters `s` the time-`T` maps of
the perturbed flows of `f` and of `perturb f k s₀` by a second family `h` agree at `(x, s)`. -/
theorem eventually_perturbedFlow_perturb_apply_eq (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (hk : ∀ j, ContDiff ℝ 2 (k j))
    (s₀ : EuclideanSpace ℝ κ) {K₀ : ℝ≥0} (hg : LipschitzWith K₀ (∇ (perturb f k s₀))) {x : E}
    {T : ℝ} (hx : ∀ τ ∈ uIcc 0 T, ∀ j, negativeGradientFlow f hf τ x ∉ tsupport (k j)) :
    ∀ᶠ s in 𝓝 (0 : EuclideanSpace ℝ ι),
      perturbedFlow (perturb f k s₀) h hg hh hc T (x, s) =
        perturbedFlow f h hf hh hc T (x, s) := by
  have hd : Differentiable ℝ f := hfs.differentiable (by norm_num)
  have hdg : Differentiable ℝ (perturb f k s₀) :=
    (contDiff_perturb hfs hk s₀).differentiable (by norm_num)
  have hU : IsOpen (⋂ j, (tsupport (k j))ᶜ) :=
    isOpen_iInter_of_finite fun j ↦ (isClosed_tsupport _).isOpen_compl
  have hev := eventually_forall_mem_uIcc_negativeGradientFlow_perturb_mem hd hf hh hc hU
    (x := x) (T := T) fun τ hτ ↦ mem_iInter.2 fun j ↦ hx τ hτ j
  filter_upwards [hev, Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ ι) one_pos] with s hs hs1
  have hs1' : ‖s‖ ≤ 1 := by simpa using hs1
  obtain ⟨K₁, hf₁⟩ := exists_lipschitzWith_gradient_perturb hd hf hh hc s
  obtain ⟨K₂, hf₂⟩ := exists_lipschitzWith_gradient_perturb hdg hg hh hc s
  rw [perturbedFlow_apply_of_norm_le hdg hg hh hc hs1' hf₂,
    perturbedFlow_apply_of_norm_le hd hf hh hc hs1' hf₁]
  -- The two functions differ by the family `k`, whose supports the orbit avoids.
  have key : ∀ (F : E → ℝ) {K' : ℝ≥0} (hF : LipschitzWith K' (∇ F)),
      F = perturb (perturb f h s) k s₀ →
        negativeGradientFlow F hF T x = negativeGradientFlow (perturb f h s) hf₁ T x := by
    rintro F K' hF rfl
    exact negativeGradientFlow_perturb_apply_eq hf₁ hF fun τ hτ j ↦ mem_iInter.1 (hs hf₁ τ hτ) j
  rw [key _ hf₂ (perturb_perturb_comm f k h s₀ s)]

/-- **A perturbation that an orbit segment avoids does not change the parameter derivative.** If
the orbit of `x` under the negative-gradient flow of `f` avoids the supports of a family `k`
between the times `0` and `T`, the derivative at the parameter `0` of the time-`T` perturbed flow
by a second family `h` is the same for `f` and for `perturb f k s₀`. -/
theorem fderiv_perturbedFlow_perturb_comp_inr (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (hk : ∀ j, ContDiff ℝ 2 (k j))
    (s₀ : EuclideanSpace ℝ κ) {K₀ : ℝ≥0} (hg : LipschitzWith K₀ (∇ (perturb f k s₀))) {x : E}
    {T : ℝ} (hx : ∀ τ ∈ uIcc 0 T, ∀ j, negativeGradientFlow f hf τ x ∉ tsupport (k j)) :
    (fderiv ℝ (perturbedFlow (perturb f k s₀) h hg hh hc T) (x, 0)).comp
        (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)) =
      (fderiv ℝ (perturbedFlow f h hf hh hc T) (x, 0)).comp
        (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)) := by
  have hslice : ∀ {F : E → ℝ} {K' : ℝ≥0} (hF : LipschitzWith K' (∇ F)), ContDiff ℝ 2 F →
      HasFDerivAt (fun s : EuclideanSpace ℝ ι ↦ perturbedFlow F h hF hh hc T (x, s))
        ((fderiv ℝ (perturbedFlow F h hF hh hc T) (x, 0)).comp
          (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι))) 0 := fun hF hFs ↦
    (((contDiff_perturbedFlow hFs hF hh hc).differentiable one_ne_zero).comp
      ((differentiable_const T).prodMk differentiable_id) (x, 0)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right x 0)
  rw [← (hslice hg (contDiff_perturb hfs hk s₀)).fderiv, ← (hslice hf hfs).fderiv]
  exact Filter.EventuallyEq.fderiv_eq
    (eventually_perturbedFlow_perturb_apply_eq hfs hf hh hc hk s₀ hg hx)

/-- **A perturbation that an orbit segment avoids does not change universal transversality.** If
the orbit of `x` under the negative-gradient flow of `f` avoids the supports of a family `k`
between the times `0` and `T`, the span of the parameter derivative of the time-`T` perturbed flow
by a second family `h` and of the flow direction is the same for `perturb f k s₀` as for `f`. -/
theorem range_fst_fderiv_perturbedFlow_perturb_sup_span (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (hk : ∀ j, ContDiff ℝ 2 (k j))
    (s₀ : EuclideanSpace ℝ κ) {K₀ : ℝ≥0} (hg : LipschitzWith K₀ (∇ (perturb f k s₀))) {x : E}
    {T : ℝ} (hx : ∀ τ ∈ uIcc 0 T, ∀ j, negativeGradientFlow f hf τ x ∉ tsupport (k j)) :
    LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow (perturb f k s₀) h hg hh hc T) (x, 0)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f k s₀) (negativeGradientFlow (perturb f k s₀) hg T x)) =
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf hh hc T) (x, 0)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) :
            EuclideanSpace ℝ ι →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ f (negativeGradientFlow f hf T x)) := by
  rw [fderiv_perturbedFlow_perturb_comp_inr hfs hf hh hc hk s₀ hg hx,
    negativeGradientFlow_perturb_apply_eq hf hg hx,
    gradient_perturb_of_forall_notMem_tsupport s₀ (hx T right_mem_uIcc)]

/-! ### The slab below a critical level -/

/-- **A compact part of a regular level descends, but not far in a short time.** For a compact set
`C` of points at the level `c₃`, none of them critical, and a lower level `c`, there are a time
`T > 0` and a level `c₁` strictly between `c` and `c₃` such that the negative-gradient flow carries
every point of `C` at time `T` to a point with value strictly between `c` and `c₁`. -/
theorem exists_pos_exists_forall_value_negativeGradientFlow_mem_Ioo (hd : Differentiable ℝ f)
    (hf : LipschitzWith K (∇ f)) {C : Set E} (hC : IsCompact C) {c c₃ : ℝ} (hc : c < c₃)
    (hCc : ∀ x ∈ C, f x = c₃) (hcrit : ∀ x ∈ C, ∇ f x ≠ 0) :
    ∃ T > 0, ∃ c₁, c < c₁ ∧ c₁ < c₃ ∧
      ∀ x ∈ C, f (negativeGradientFlow f hf T x) ∈ Ioo c c₁ := by
  set φ := negativeGradientFlow f hf
  have hcont : Continuous fun z : ℝ × E ↦ f (φ z.1 z.2) :=
    hd.continuous.comp (φ.continuous continuous_fst continuous_snd)
  -- For a short time the points of `C` stay above the level `c`.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ C, c < f (φ t x) :=
    hC.eventually_forall_of_forall_eventually fun x hx ↦
      hcont.continuousAt.eventually (lt_mem_nhds (by simpa [φ, hCc x hx] using hc))
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.1 hev
  have hT : (0 : ℝ) < ε / 2 := half_pos hε
  have hTC : ∀ x ∈ C, c < f (φ (ε / 2) x) :=
    hεC (by rw [Real.dist_eq, sub_zero, abs_of_pos hT]; linarith)
  -- The value strictly decreases along the orbit of a point that is not critical.
  have hlt : ∀ x ∈ C, f (φ (ε / 2) x) < c₃ := fun x hx ↦ by
    have hne : ∃ t, φ t x ≠ x := by
      by_contra hall
      exact hcrit x hx ((forall_negativeGradientFlow_eq_self_iff f hf x).1 (by simpa using hall))
    have h1 := (isNegativeGradient_negativeGradientFlow f hf).orbit_strictAnti_of_nonconstant
      (x := x) (fun _ ↦ hd _) hne hT
    simpa [φ, hCc x hx] using h1
  obtain rfl | hne := C.eq_empty_or_nonempty
  · exact ⟨ε / 2, hT, (c + c₃) / 2, by linarith, by linarith, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn hne
    (hcont.comp ((continuous_const (y := ε / 2)).prodMk continuous_id)).continuousOn
  have hmax' : ∀ x ∈ C, f (φ (ε / 2) x) ≤ f (φ (ε / 2) x₀) := fun x hx ↦ hmax hx
  refine ⟨ε / 2, hT, (f (φ (ε / 2) x₀) + c₃) / 2, ?_, ?_, fun x hx ↦ ⟨hTC x hx, ?_⟩⟩
  · linarith [hTC x₀ hx₀, hlt x₀ hx₀]
  · linarith [hlt x₀ hx₀]
  · linarith [hlt x₀ hx₀, hmax' x hx]

/-- **The spheres below a critical level are compact.** For a function with nondegenerate critical
points, finitely many of them, and compact sublevel sets, the part at a level `c₃ < v` of the
unstable sets of the critical points of value `v` is compact, as soon as no critical value lies in
`[c₃, v)`. -/
theorem isCompact_iUnion_unstableSet_inter_level (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hM : HasNondegenerateCriticalPointsOn f univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | f z ≤ c}) (hfin : {x | fderiv ℝ f x = 0}.Finite)
    {c₃ v : ℝ} (hv : ∀ a, fderiv ℝ f a = 0 → f a < v → f a < c₃) :
    IsCompact (⋃ p ∈ {p | fderiv ℝ f p = 0 ∧ f p = v},
      Flow.unstableSet (negativeGradientFlow f hf) p ∩ {z | f z = c₃}) := by
  have hsub : {p | fderiv ℝ f p = 0 ∧ f p = v} ⊆ {x | fderiv ℝ f x = 0} := fun p hp ↦ hp.1
  refine (hfin.subset hsub).isCompact_biUnion fun p hp ↦ ?_
  have hpv : f p = v := hp.2
  exact isCompact_unstableSet_inter_level_of_isCompact_sublevel hfs hf hM (hcompact _)
    fun a ha hlt ↦ hv a ha.fderiv_eq_zero (hpv ▸ hlt)

end TauCeti
