/-
Love as responsiveness: the confidence dynamics of adaptive feedback.

For binary hypotheses, the log-odds state `z_t` is updated by
`z_{t+1} = ρ z_t + g tanh z_t + β e_t`, with retention `0 ≤ ρ < 1`,
reinforcement `g ≥ 0`, evidence sensitivity `β > 0` and signed evidence `e_t`;
`r = ρ + g`.

Proved here, with no sorry:

* `tanh` is differentiable with derivative `1 - tanh²`, strictly increasing,
  `1`-Lipschitz, below the identity on `(0, ∞)`, and strictly concave on
  `[0, ∞)`;
* contraction: two runs that hear the same evidence satisfy
  `|z_t - z̃_t| ≤ r^t |z_0 - z̃_0|`;
* sensitivity: if the evidence sequences differ by at most `ε` at each step,
  `|z_t - z̃_t| ≤ r^t |z_0 - z̃_0| + β ε (1 + r + ⋯ + r^(t-1))`, and for `r < 1`
  the closed form `β ε (1 - r^t)/(1 - r)`;
* reconciliation: for `r < 1` the difference of two runs with the same
  evidence tends to `0`; without evidence every orbit tends to `0`;
* two frozen certainties: for `r > 1` and no evidence there is `z* > 0` such
  that the fixed points are exactly `0, z*, -z*`; every positive orbit
  converges to `z*`, every negative orbit to `-z*`, and runs from opposite
  starts stay on opposite sides, their difference tending to `2 z*`;
* the critical case: for `r = 1` and no evidence every orbit tends to `0`.

Reading (an interpretation, not a theorem): in the contracting regime the
other person's evidence keeps moving the state, and two people who hear the
same evidence come to agree; in the supercritical regime, without evidence,
an initial lean freezes into one of two certainties.

Source: "Adaptive Feedback, Confidence, and Verification", research draft,
1 December 2026, Theorem 2.1 and Proposition 2.2.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

noncomputable section

open Real Filter Topology Set

namespace CausalSpectrum
namespace Love

/-! ### The hyperbolic tangent -/

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hf : (Real.sinh / Real.cosh) = Real.tanh := by
    funext y; exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hf] at h
  convert h using 1
  have hc := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt

theorem deriv_tanh : deriv Real.tanh = fun x => 1 - Real.tanh x ^ 2 := by
  funext x; exact (hasDerivAt_tanh x).deriv

theorem tanh_strictMono : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_tanh]
  have h1 := Real.tanh_lt_one x
  have h2 := Real.neg_one_lt_tanh x
  nlinarith

theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  simpa [Real.tanh_zero] using tanh_strictMono hx

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  simpa [Real.tanh_zero] using tanh_strictMono.monotone hx

/-- `x - tanh x` is monotone: its derivative is `tanh² x ≥ 0`. -/
theorem sub_tanh_monotone : Monotone (fun x => x - Real.tanh x) := by
  have hd : ∀ x, HasDerivAt (fun x => x - Real.tanh x) (Real.tanh x ^ 2) x := by
    intro x
    convert (hasDerivAt_id x).sub (hasDerivAt_tanh x) using 1
    · rfl
    · ring
  apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
  intro x; rw [(hd x).deriv]; positivity

/-- `x - tanh x` is strictly increasing on `[0, ∞)`. -/
theorem sub_tanh_strictMonoOn : StrictMonoOn (fun x => x - Real.tanh x) (Ici 0) := by
  have hd : ∀ x, HasDerivAt (fun x => x - Real.tanh x) (Real.tanh x ^ 2) x := by
    intro x
    convert (hasDerivAt_id x).sub (hasDerivAt_tanh x) using 1
    · rfl
    · ring
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have := tanh_pos (show 0 < x from hx)
    positivity

/-- For `x > 0`, `tanh x < x`. -/
theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  have := sub_tanh_strictMonoOn (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl)
    (show x ∈ Ici 0 from hx.le) hx
  simp [Real.tanh_zero] at this
  linarith

/-- The hyperbolic tangent is `1`-Lipschitz. -/
theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  rcases le_total y x with h | h
  · have h1 := tanh_strictMono.monotone h
    have h2 := sub_tanh_monotone h
    simp only at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h1 := tanh_strictMono.monotone h
    have h2 := sub_tanh_monotone h
    simp only at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- The hyperbolic tangent is strictly concave on `[0, ∞)`. -/
theorem tanh_strictConcaveOn : StrictConcaveOn ℝ (Ici 0) Real.tanh := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    continuous_tanh.continuousOn
  rw [deriv_tanh, interior_Ici]
  intro a ha b hb hab
  have h0 := tanh_pos (show 0 < a from ha)
  have h1 := tanh_strictMono hab
  simp only
  nlinarith

/-- Slopes from the origin decrease: for `0 < x < y`, `x · tanh y < y · tanh x`. -/
theorem mul_tanh_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x * Real.tanh y < y * Real.tanh x := by
  have hy : 0 < y := hx.trans hxy
  have key := tanh_strictConcaveOn.2 (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl)
    (show y ∈ Ici 0 from hy.le) hy.ne
    (show 0 < 1 - x / y by rw [sub_pos, div_lt_one hy]; exact hxy)
    (show 0 < x / y from div_pos hx hy) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.tanh_zero] at key
  rw [div_mul_cancel₀ x hy.ne'] at key
  rw [div_mul_eq_mul_div, div_lt_iff₀ hy] at key
  linarith

/-! ### The confidence update -/

/-- One step of the confidence update `z ↦ ρ z + g tanh z + β e`. -/
def step (ρ g β e z : ℝ) : ℝ := ρ * z + g * Real.tanh z + β * e

/-- The orbit `z_t` driven by the evidence sequence `e`. -/
def orbit (ρ g β : ℝ) (e : ℕ → ℝ) (z₀ : ℝ) : ℕ → ℝ
  | 0 => z₀
  | t + 1 => step ρ g β (e t) (orbit ρ g β e z₀ t)

@[simp] theorem orbit_zero (ρ g β : ℝ) (e : ℕ → ℝ) (z₀ : ℝ) : orbit ρ g β e z₀ 0 = z₀ := rfl

theorem orbit_succ (ρ g β : ℝ) (e : ℕ → ℝ) (z₀ : ℝ) (t : ℕ) :
    orbit ρ g β e z₀ (t + 1) = step ρ g β (e t) (orbit ρ g β e z₀ t) := rfl

/-- One-step stability: the state moves by at most `r = ρ + g` times the state difference
plus `β` times the evidence difference. -/
theorem abs_step_sub_le {ρ g β : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (e e' z z' : ℝ) :
    |step ρ g β e z - step ρ g β e' z'| ≤ (ρ + g) * |z - z'| + β * |e - e'| := by
  have h1 := abs_tanh_sub_le z z'
  have hexp : step ρ g β e z - step ρ g β e' z' =
      ρ * (z - z') + g * (Real.tanh z - Real.tanh z') + β * (e - e') := by
    unfold step; ring
  rw [hexp]
  calc |ρ * (z - z') + g * (Real.tanh z - Real.tanh z') + β * (e - e')|
      ≤ |ρ * (z - z')| + |g * (Real.tanh z - Real.tanh z')| + |β * (e - e')| :=
        abs_add_three _ _ _
    _ = ρ * |z - z'| + g * |Real.tanh z - Real.tanh z'| + β * |e - e'| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg hg, abs_of_nonneg hβ]
    _ ≤ ρ * |z - z'| + g * |z - z'| + β * |e - e'| := by gcongr
    _ = (ρ + g) * |z - z'| + β * |e - e'| := by ring

/-- **Contraction.** Two runs that hear the same evidence approach each other at rate
`r = ρ + g`: `|z_t - z̃_t| ≤ r^t |z_0 - z̃_0|`. -/
theorem contraction {ρ g β : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (e : ℕ → ℝ)
    (z₀ z₀' : ℝ) (t : ℕ) :
    |orbit ρ g β e z₀ t - orbit ρ g β e z₀' t| ≤ (ρ + g) ^ t * |z₀ - z₀'| := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [orbit_succ, orbit_succ]
    calc _ ≤ (ρ + g) * |orbit ρ g β e z₀ t - orbit ρ g β e z₀' t| + β * |e t - e t| :=
          abs_step_sub_le hρ hg hβ _ _ _ _
      _ = (ρ + g) * |orbit ρ g β e z₀ t - orbit ρ g β e z₀' t| := by simp
      _ ≤ (ρ + g) * ((ρ + g) ^ t * |z₀ - z₀'|) := by gcongr
      _ = (ρ + g) ^ (t + 1) * |z₀ - z₀'| := by ring

/-- **Sensitivity to input**, geometric-sum form. If the two evidence sequences differ by at
most `ε` at each step, then
`|z_t - z̃_t| ≤ r^t |z_0 - z̃_0| + β ε (1 + r + ⋯ + r^(t-1))`. -/
theorem sensitivity {ρ g β ε : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (e e' : ℕ → ℝ)
    (he : ∀ t, |e t - e' t| ≤ ε) (z₀ z₀' : ℝ) (t : ℕ) :
    |orbit ρ g β e z₀ t - orbit ρ g β e' z₀' t| ≤
      (ρ + g) ^ t * |z₀ - z₀'| + β * ε * ∑ i ∈ Finset.range t, (ρ + g) ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [orbit_succ, orbit_succ, Finset.sum_range_succ', pow_zero]
    have hsum : ∑ i ∈ Finset.range t, (ρ + g) ^ (i + 1) =
        (ρ + g) * ∑ i ∈ Finset.range t, (ρ + g) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hr : 0 ≤ ρ + g := by linarith
    calc _ ≤ (ρ + g) * |orbit ρ g β e z₀ t - orbit ρ g β e' z₀' t| + β * |e t - e' t| :=
          abs_step_sub_le hρ hg hβ _ _ _ _
      _ ≤ (ρ + g) * ((ρ + g) ^ t * |z₀ - z₀'| +
            β * ε * ∑ i ∈ Finset.range t, (ρ + g) ^ i) + β * ε := by
          gcongr
          exact he t
      _ = _ := by ring

/-- **Sensitivity to input**, closed form (Proposition 2.2 of the draft): for `r < 1`,
`|z_t - z̃_t| ≤ r^t |z_0 - z̃_0| + β ε (1 - r^t)/(1 - r)`. -/
theorem sensitivity_closed {ρ g β ε : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hr : ρ + g < 1) (e e' : ℕ → ℝ) (he : ∀ t, |e t - e' t| ≤ ε) (z₀ z₀' : ℝ) (t : ℕ) :
    |orbit ρ g β e z₀ t - orbit ρ g β e' z₀' t| ≤
      (ρ + g) ^ t * |z₀ - z₀'| + β * ε * ((1 - (ρ + g) ^ t) / (1 - (ρ + g))) := by
  have h := sensitivity hρ hg hβ e e' he z₀ z₀' t
  have hne : ρ + g ≠ 1 := hr.ne
  rw [geom_sum_eq hne] at h
  have : ((ρ + g) ^ t - 1) / (ρ + g - 1) = (1 - (ρ + g) ^ t) / (1 - (ρ + g)) := by
    have h1 : ρ + g - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : 1 - (ρ + g) ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp
    ring
  rwa [this] at h

/-- **Reconciliation.** For `r < 1`, two runs that hear the same evidence converge:
`z_t - z̃_t → 0`, whatever the two starting states. -/
theorem reconcile {ρ g β : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hr : ρ + g < 1)
    (e : ℕ → ℝ) (z₀ z₀' : ℝ) :
    Tendsto (fun t => orbit ρ g β e z₀ t - orbit ρ g β e z₀' t) atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℕ => (ρ + g) ^ t * |z₀ - z₀'|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) hr).mul_const |z₀ - z₀'|
  apply squeeze_zero_norm _ hpow
  intro t
  rw [Real.norm_eq_abs]
  exact contraction hρ hg hβ e z₀ z₀' t

/-! ### No evidence -/

/-- The update without evidence, `f(z) = ρ z + g tanh z`. -/
def free (ρ g z : ℝ) : ℝ := ρ * z + g * Real.tanh z

/-- The evidence-free sequence `e_t = 0`. -/
def silence : ℕ → ℝ := fun _ => 0

theorem orbit_silence_succ (ρ g β z₀ : ℝ) (t : ℕ) :
    orbit ρ g β silence z₀ (t + 1) = free ρ g (orbit ρ g β silence z₀ t) := by
  simp [orbit_succ, step, free, silence]

theorem orbit_silence_zero_start (ρ g β : ℝ) (t : ℕ) : orbit ρ g β silence 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_silence_succ, ih]; simp [free, Real.tanh_zero]

/-- For `r < 1` and no evidence, every orbit tends to `0`. -/
theorem silence_forgets {ρ g β : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hr : ρ + g < 1)
    (z₀ : ℝ) : Tendsto (orbit ρ g β silence z₀) atTop (𝓝 0) := by
  simpa [orbit_silence_zero_start] using reconcile hρ hg hβ hr silence z₀ 0

/-- The free map is odd. -/
theorem free_neg (ρ g z : ℝ) : free ρ g (-z) = -free ρ g z := by
  simp [free, Real.tanh_neg]; ring

/-- Without evidence, the orbit of `-z₀` is the mirror image of the orbit of `z₀`. -/
theorem orbit_silence_neg (ρ g β z₀ : ℝ) (t : ℕ) :
    orbit ρ g β silence (-z₀) t = -orbit ρ g β silence z₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_silence_succ, orbit_silence_succ, ih, free_neg]

theorem continuous_free (ρ g : ℝ) : Continuous (free ρ g) := by
  unfold free; exact (continuous_const.mul continuous_id).add (continuous_const.mul continuous_tanh)

theorem free_strictMono {ρ g : ℝ} (hρ : 0 ≤ ρ) (hg : 0 < g) : StrictMono (free ρ g) := by
  intro a b hab
  have := tanh_strictMono hab
  unfold free
  have h1 : ρ * a ≤ ρ * b := mul_le_mul_of_nonneg_left hab.le hρ
  have h2 : g * Real.tanh a < g * Real.tanh b := mul_lt_mul_of_pos_left this hg
  linarith

/-- Sign preservation: a positive state stays positive. -/
theorem free_pos {ρ g z : ℝ} (hρ : 0 ≤ ρ) (hg : 0 < g) (hz : 0 < z) : 0 < free ρ g z := by
  have := tanh_pos hz
  unfold free; positivity

theorem orbit_silence_pos {ρ g β z₀ : ℝ} (hρ : 0 ≤ ρ) (hg : 0 < g) (hz : 0 < z₀) (t : ℕ) :
    0 < orbit ρ g β silence z₀ t := by
  induction t with
  | zero => exact hz
  | succ t ih => rw [orbit_silence_succ]; exact free_pos hρ hg ih

/-- A limit of an evidence-free orbit is a fixed point of the free map. -/
theorem limit_fixed {ρ g β z₀ L : ℝ} (h : Tendsto (orbit ρ g β silence z₀) atTop (𝓝 L)) :
    free ρ g L = L := by
  have h1 : Tendsto (fun t => orbit ρ g β silence z₀ (t + 1)) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun t => orbit ρ g β silence z₀ (t + 1)) atTop (𝓝 (free ρ g L)) := by
    simp only [orbit_silence_succ]
    exact ((continuous_free ρ g).tendsto L).comp h
  exact tendsto_nhds_unique h2 h1

/-! ### The supercritical regime `r > 1`: two frozen certainties -/

section Supercritical

variable {ρ g : ℝ}

/-- Near zero the free map pushes a positive state outward when `r > 1`. -/
theorem exists_lt_free (hρ1 : ρ < 1) (hr : 1 < ρ + g) : ∃ a, 0 < a ∧ a < free ρ g a := by
  have hc : 0 < 1 - ρ := by linarith
  have hK : Real.cosh 0 < g / (1 - ρ) := by
    rw [Real.cosh_zero, lt_div_iff₀ hc]; linarith
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), Real.cosh x < g / (1 - ρ) :=
    (Real.continuous_cosh.tendsto 0).eventually (gt_mem_nhds hK)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, by positivity, ?_⟩
  have hcosh : Real.cosh (ε / 2) < g / (1 - ρ) := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have hcp := Real.cosh_pos (ε / 2)
  have hsinh : ε / 2 ≤ Real.sinh (ε / 2) := Real.self_le_sinh_iff.2 (by positivity)
  rw [lt_div_iff₀ hc] at hcosh
  -- `tanh a = sinh a / cosh a ≥ a / cosh a`
  have ht : (ε / 2) / Real.cosh (ε / 2) ≤ Real.tanh (ε / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]; gcongr
  have hg : 0 < g := by linarith
  have hkey : (1 - ρ) * (ε / 2) < g * ((ε / 2) / Real.cosh (ε / 2)) := by
    rw [show g * (ε / 2 / Real.cosh (ε / 2)) = g * (ε / 2) / Real.cosh (ε / 2) by ring,
      lt_div_iff₀ hcp]
    have : 0 < ε / 2 := by positivity
    nlinarith
  unfold free
  nlinarith [mul_le_mul_of_nonneg_left ht hg.le]

/-- **Existence** of a positive fixed point `z* > 0` of `f(z) = ρ z + g tanh z` when `r > 1`. -/
theorem exists_pos_fixed (hρ1 : ρ < 1) (hr : 1 < ρ + g) :
    ∃ zs, 0 < zs ∧ free ρ g zs = zs := by
  obtain ⟨a, ha, hfa⟩ := exists_lt_free hρ1 hr
  have hc : 0 < 1 - ρ := by linarith
  set M := g / (1 - ρ) + a + 1 with hM
  have haM : a ≤ M := by
    have : 0 ≤ g / (1 - ρ) := div_nonneg (by linarith) hc.le
    linarith
  have hfM : free ρ g M < M := by
    have h1 : g * Real.tanh M < g := by
      have := Real.tanh_lt_one M
      have hg : 0 < g := by linarith
      nlinarith
    have h2 : g = (1 - ρ) * (g / (1 - ρ)) := by field_simp
    unfold free
    nlinarith
  have hcont : ContinuousOn (fun z => free ρ g z - z) (Icc a M) :=
    ((continuous_free ρ g).sub continuous_id).continuousOn
  have hmem : (0:ℝ) ∈ Icc (free ρ g M - M) (free ρ g a - a) := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc', hc0⟩ := intermediate_value_Icc' haM hcont hmem
  exact ⟨c, ha.trans_le hc'.1, by simp only at hc0; linarith⟩

/-- Below a positive fixed point the free map moves a positive state up. -/
theorem lt_free_of_lt_fixed (hg : 0 < g) {zs x : ℝ} (hfix : free ρ g zs = zs)
    (hx : 0 < x) (hxz : x < zs) : x < free ρ g x := by
  have hzs : 0 < zs := hx.trans hxz
  have hkey := mul_tanh_lt hx hxz
  have hfix' : g * Real.tanh zs = (1 - ρ) * zs := by unfold free at hfix; linarith
  have h1 : g * (x * Real.tanh zs) < g * (zs * Real.tanh x) := mul_lt_mul_of_pos_left hkey hg
  have h2 : zs * ((1 - ρ) * x) < zs * (g * Real.tanh x) := by
    have : g * (x * Real.tanh zs) = x * ((1 - ρ) * zs) := by rw [← hfix']; ring
    nlinarith
  have h3 := lt_of_mul_lt_mul_left h2 hzs.le
  unfold free; linarith

/-- Above a positive fixed point the free map moves a state down. -/
theorem free_lt_of_fixed_lt (hg : 0 < g) {zs x : ℝ} (hfix : free ρ g zs = zs)
    (hzs : 0 < zs) (hxz : zs < x) : free ρ g x < x := by
  have hx : 0 < x := hzs.trans hxz
  have hkey := mul_tanh_lt hzs hxz
  have hfix' : g * Real.tanh zs = (1 - ρ) * zs := by unfold free at hfix; linarith
  have h1 : g * (zs * Real.tanh x) < g * (x * Real.tanh zs) := mul_lt_mul_of_pos_left hkey hg
  have h2 : zs * (g * Real.tanh x) < zs * ((1 - ρ) * x) := by
    have : g * (x * Real.tanh zs) = x * ((1 - ρ) * zs) := by rw [← hfix']; ring
    nlinarith
  have h3 := lt_of_mul_lt_mul_left h2 hzs.le
  unfold free; linarith

/-- **Uniqueness** of the positive fixed point. -/
theorem pos_fixed_unique (hg : 0 < g) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hfa : free ρ g a = a) (hfb : free ρ g b = b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := lt_free_of_lt_fixed hg hfb ha h; linarith
  · exact h
  · have := lt_free_of_lt_fixed hg hfa hb h; linarith

/-- **Exactly three fixed points** `0, z*, -z*` when `r > 1`. -/
theorem fixed_iff (hg : 0 < g) {zs : ℝ} (hzs : 0 < zs) (hfix : free ρ g zs = zs) (z : ℝ) :
    free ρ g z = z ↔ z = 0 ∨ z = zs ∨ z = -zs := by
  constructor
  · intro hz
    rcases lt_trichotomy z 0 with h | h | h
    · right; right
      have hz' : free ρ g (-z) = -z := by rw [free_neg, hz]
      have := pos_fixed_unique hg (neg_pos.2 h) hzs hz' hfix
      linarith
    · left; exact h
    · right; left; exact pos_fixed_unique hg h hzs hz hfix
  · rintro (h | h | h)
    · subst h; simp [free, Real.tanh_zero]
    · rw [h, hfix]
    · rw [h, free_neg, hfix]

/-- **Convergence of positive orbits** to the positive fixed point when `r > 1`. -/
theorem tendsto_pos_fixed {β : ℝ} (hρ0 : 0 ≤ ρ) (hg : 0 < g) {zs : ℝ} (hzs : 0 < zs)
    (hfix : free ρ g zs = zs) {z₀ : ℝ} (hz : 0 < z₀) :
    Tendsto (orbit ρ g β silence z₀) atTop (𝓝 zs) := by
  set x := orbit ρ g β silence z₀ with hxdef
  have hpos : ∀ t, 0 < x t := orbit_silence_pos hρ0 hg hz
  have hmono := free_strictMono hρ0 hg
  rcases le_total z₀ zs with h | h
  · -- below `z*`: the orbit increases and stays at most `z*`
    have hle : ∀ t, x t ≤ zs := by
      intro t
      induction t with
      | zero => exact h
      | succ t ih =>
        rw [hxdef, orbit_silence_succ, ← hxdef, ← hfix]; exact hmono.monotone ih
    have hstep : ∀ t, x t ≤ x (t + 1) := by
      intro t
      rw [hxdef, orbit_silence_succ, ← hxdef]
      rcases (hle t).lt_or_eq with hlt | heq
      · exact (lt_free_of_lt_fixed hg hfix (hpos t) hlt).le
      · rw [heq, hfix]
    have hM : Monotone x := monotone_nat_of_le_succ hstep
    have hlim := tendsto_atTop_ciSup hM ⟨zs, by rintro _ ⟨t, rfl⟩; exact hle t⟩
    have hL := limit_fixed hlim
    have hLpos : 0 < ⨆ t, x t := (hpos 0).trans_le (hM.ge_of_tendsto hlim 0)
    rwa [pos_fixed_unique hg hLpos hzs hL hfix] at hlim
  · -- above `z*`: the orbit decreases and stays at least `z*`
    have hge : ∀ t, zs ≤ x t := by
      intro t
      induction t with
      | zero => exact h
      | succ t ih =>
        rw [hxdef, orbit_silence_succ, ← hxdef, ← hfix]; exact hmono.monotone ih
    have hstep : ∀ t, x (t + 1) ≤ x t := by
      intro t
      rw [hxdef, orbit_silence_succ, ← hxdef]
      rcases (hge t).lt_or_eq with hlt | heq
      · exact (free_lt_of_fixed_lt hg hfix hzs hlt).le
      · rw [← heq, hfix]
    have hA : Antitone x := antitone_nat_of_succ_le hstep
    have hlim := tendsto_atTop_ciInf hA ⟨zs, by rintro _ ⟨t, rfl⟩; exact hge t⟩
    have hL := limit_fixed hlim
    have hLge : zs ≤ ⨅ t, x t := ge_of_tendsto' hlim hge
    rwa [pos_fixed_unique hg (hzs.trans_le hLge) hzs hL hfix] at hlim

/-- **Convergence of negative orbits** to `-z*`, by oddness. -/
theorem tendsto_neg_fixed {β : ℝ} (hρ0 : 0 ≤ ρ) (hg : 0 < g) {zs : ℝ} (hzs : 0 < zs)
    (hfix : free ρ g zs = zs) {z₀ : ℝ} (hz : z₀ < 0) :
    Tendsto (orbit ρ g β silence z₀) atTop (𝓝 (-zs)) := by
  have h := (tendsto_pos_fixed (β := β) hρ0 hg hzs hfix (neg_pos.2 hz)).neg
  have heq : (fun t => -orbit ρ g β silence (-z₀) t) = orbit ρ g β silence z₀ := by
    funext t; rw [orbit_silence_neg, neg_neg]
  rwa [heq] at h

/-- **Two frozen certainties** (Theorem 2.1 of the draft, supercritical part). Without
evidence and with `0 ≤ ρ < 1`, `r = ρ + g > 1`, there is `z* > 0` such that the fixed points
of the update are exactly `0, z*, -z*`; every positive orbit converges to `z*` and every
negative orbit to `-z*`. -/
theorem bistability {β : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 1 < ρ + g) :
    ∃ zs, 0 < zs ∧ (∀ z, free ρ g z = z ↔ z = 0 ∨ z = zs ∨ z = -zs) ∧
      (∀ z₀, 0 < z₀ → Tendsto (orbit ρ g β silence z₀) atTop (𝓝 zs)) ∧
      (∀ z₀, z₀ < 0 → Tendsto (orbit ρ g β silence z₀) atTop (𝓝 (-zs))) := by
  have hg : 0 < g := by linarith
  obtain ⟨zs, hzs, hfix⟩ := exists_pos_fixed hρ1 hr
  exact ⟨zs, hzs, fixed_iff hg hzs hfix, fun _ hz => tendsto_pos_fixed hρ0 hg hzs hfix hz,
    fun _ hz => tendsto_neg_fixed hρ0 hg hzs hfix hz⟩

/-- **Opposite starts never agree** in the supercritical regime without evidence: the run
started at `z₀ > 0` stays positive, the run started at `-z₀` stays negative, and their
difference tends to `2 z* > 0`. -/
theorem frozen_disagreement {β : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 1 < ρ + g)
    {z₀ : ℝ} (hz : 0 < z₀) :
    ∃ zs, 0 < zs ∧
      (∀ t, orbit ρ g β silence (-z₀) t < 0 ∧ 0 < orbit ρ g β silence z₀ t) ∧
      Tendsto (fun t => orbit ρ g β silence z₀ t - orbit ρ g β silence (-z₀) t)
        atTop (𝓝 (2 * zs)) := by
  have hg : 0 < g := by linarith
  obtain ⟨zs, hzs, hfix⟩ := exists_pos_fixed hρ1 hr
  refine ⟨zs, hzs, fun t => ?_, ?_⟩
  · have := orbit_silence_pos (β := β) hρ0 hg hz t
    rw [orbit_silence_neg]
    exact ⟨neg_neg_of_pos this, this⟩
  · have h := (tendsto_pos_fixed (β := β) hρ0 hg hzs hfix hz).sub
      (tendsto_neg_fixed (β := β) hρ0 hg hzs hfix (neg_neg_of_pos hz))
    convert h using 2; ring

end Supercritical

/-! ### The critical regime `r = 1` -/

/-- **The critical case** (Theorem 2.1 of the draft, `r = 1`): with `0 ≤ ρ < 1`,
`ρ + g = 1` and no evidence, every orbit converges to `0`. -/
theorem critical_forgets {ρ g β : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : ρ + g = 1) (z₀ : ℝ) :
    Tendsto (orbit ρ g β silence z₀) atTop (𝓝 0) := by
  have hg : 0 < g := by linarith
  have hdown : ∀ x, 0 < x → free ρ g x < x := by
    intro x hx
    have := mul_lt_mul_of_pos_left (tanh_lt_self hx) hg
    unfold free; nlinarith
  have hpos_case : ∀ y, 0 < y → Tendsto (orbit ρ g β silence y) atTop (𝓝 0) := by
    intro y hy
    set x := orbit ρ g β silence y with hxdef
    have hpos : ∀ t, 0 < x t := orbit_silence_pos hρ0 hg hy
    have hA : Antitone x := antitone_nat_of_succ_le fun t => by
      rw [hxdef, orbit_silence_succ, ← hxdef]; exact (hdown _ (hpos t)).le
    have hlim := tendsto_atTop_ciInf hA ⟨0, by rintro _ ⟨t, rfl⟩; exact (hpos t).le⟩
    have hL := limit_fixed hlim
    have hL0 : 0 ≤ ⨅ t, x t := ge_of_tendsto' hlim fun t => (hpos t).le
    rcases hL0.lt_or_eq with h | h
    · exact absurd hL (hdown _ h).ne
    · rwa [← h] at hlim
  rcases lt_trichotomy z₀ 0 with h | h | h
  · have := (hpos_case (-z₀) (neg_pos.2 h)).neg
    have heq : (fun t => -orbit ρ g β silence (-z₀) t) = orbit ρ g β silence z₀ := by
      funext t; rw [orbit_silence_neg, neg_neg]
    rwa [heq, neg_zero] at this
  · subst h
    rw [show orbit ρ g β silence 0 = fun _ => 0 from funext (orbit_silence_zero_start ρ g β)]
    exact tendsto_const_nhds
  · exact hpos_case z₀ h

end Love
end CausalSpectrum
