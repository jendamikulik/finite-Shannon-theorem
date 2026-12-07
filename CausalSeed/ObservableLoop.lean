/-
One seed and the observable loop: a causal reading of the torus diagram.

Formalization of the clock, identifiability and reachability arguments of the
companion note "One Seed and the Observable Loop" (7 December 2026).

Proved here, with no sorry:

* clock versus record: the cyclic clock `|h| mod q` returns after `q` rounds
  while the histories differ; a hidden fixed bit gives identical clock-only
  records for `b = 0, 1`, is not recoverable from them, and is recovered by
  one readout of `b`;
* observable recoverability: a property factors through a record map exactly
  when it is constant on every fiber (reusing `GoldenSphere.factors_through_iff`
  for the range form);
* total variation on a finite outcome type, and the pseudometric
  `d(M, M') = max_π d_TV(P^M_π, P^M'_π)` over a finite nonempty set of
  policies: nonnegativity, symmetry, `d(M, M) = 0`, the triangle inequality,
  and `d = 0` exactly on a fiber of the record map; with equal priors the
  maximum-likelihood rule succeeds with probability `(1 + d_TV)/2` and no
  outcome-wise rule, deterministic or randomized, does better; on a collapsed
  fiber every rule succeeds with probability `1/2` under every policy;
* lighting the branches: the layer marked at time `t` is exactly the set of
  retained histories of length `t`; the first layer meeting the outside has a
  retained exit history whose proper prefixes are inside, and no retained exit
  history is shorter;
* the exit value: no admissible deterministic adaptive policy exceeds the
  backward-induction value, the greedy policy attains it, the value is
  positive exactly when the outside is reachable along admitted actions and
  positive-probability responses, equivalently when a retained history of
  length at most `k` lies outside, and value one gives an almost-sure exit;
* two grooves with the same laws: every exact seed has entropy at least one
  bit; the fair bit with the shared `(S, S)` and the anti `(S, 1 - S)`
  realization is exact with entropy one, and the probability that at least
  one branch exits is `1/2` and `1` respectively, while a policy without
  access to the seed exits with probability `1/2`;
* feedback inside the loop: the belief trajectory of `Love.lean` driven by a
  function of one record is a function of that record, so equal record laws
  give every event on whole belief trajectories the same probability.

Modelling choices: exit probabilities of a policy are defined by first-step
recursion on histories stopped upon first exit; the path-product formula is
not restated. Transcript laws are real functions on a finite type. The names
black hole and white hole of the note are mnemonic and do not occur here.
-/
import CausalSeed.OneBitFriends
import CausalSeed.GoldenSphere
import CausalSeed.Love

noncomputable section

open Classical Finset

namespace CausalSpectrum
namespace ObservableLoop

/-! ### 1. Clock and record -/

section Clock

variable {E : Type}

/-- The cyclic clock `c(h) = |h| mod q`. -/
def clock (q : ℕ) (h : List E) : ℕ := h.length % q

/-- The history of the first `t` events of an event sequence. -/
def history (ev : ℕ → E) (t : ℕ) : List E := List.ofFn fun i : Fin t => ev i

theorem history_length (ev : ℕ → E) (t : ℕ) : (history ev t).length = t := by
  simp [history]

/-- The clock returns after `q` rounds. -/
theorem clock_returns (q : ℕ) (ev : ℕ → E) (t : ℕ) :
    clock q (history ev (t + q)) = clock q (history ev t) := by
  simp [clock, history_length]

/-- The record does not return: histories of different length differ. -/
theorem history_ne_of_ne {ev : ℕ → E} {s t : ℕ} (h : s ≠ t) :
    history ev s ≠ history ev t := by
  intro heq
  have := congrArg List.length heq
  rw [history_length, history_length] at this
  exact h this

/-- **Clock versus record.** For `q ≥ 1` the clock reading after `t + q` rounds equals the
reading after `t` rounds, while the two histories are distinct. -/
theorem clock_returns_record_grows (q : ℕ) (hq : 1 ≤ q) (ev : ℕ → E) (t : ℕ) :
    clock q (history ev (t + q)) = clock q (history ev t) ∧
      history ev (t + q) ≠ history ev t :=
  ⟨clock_returns q ev t, history_ne_of_ne (by omega)⟩

/-- A model carrying a hidden fixed bit `b` next to its history. -/
structure HiddenState (E : Type) where
  bit : Bool
  hist : List E

/-- The state of the model with hidden bit `b` after `t` rounds. -/
def hiddenModel (ev : ℕ → E) (b : Bool) (t : ℕ) : HiddenState E := ⟨b, history ev t⟩

/-- Clock-only interface: the whole sequence of clock readings. -/
def clockRecord (q : ℕ) (ev : ℕ → E) (b : Bool) : ℕ → ℕ :=
  fun t => clock q (hiddenModel ev b t).hist

/-- Interface that also reads the hidden bit. -/
def bitRecord (q : ℕ) (ev : ℕ → E) (b : Bool) : (ℕ → ℕ) × Bool :=
  (clockRecord q ev b, (hiddenModel ev b 0).bit)

/-- The two models `b = 0, 1` have identical clock records. -/
theorem clockRecord_same (q : ℕ) (ev : ℕ → E) :
    clockRecord q ev false = clockRecord q ev true := rfl

/-- The models themselves differ. -/
theorem hiddenModel_ne (ev : ℕ → E) (t : ℕ) : hiddenModel ev false t ≠ hiddenModel ev true t := by
  simp [hiddenModel]

/-- One readout of `b` separates the two models. -/
theorem bitRecord_separates (q : ℕ) (ev : ℕ → E) :
    bitRecord q ev false ≠ bitRecord q ev true := by
  simp [bitRecord, hiddenModel]

end Clock

/-! ### 2. Observable recoverability -/

section Recover

variable {Mdl Rec Z : Type*}

/-- **Theorem 2 (observable recoverability).** A property `Q` of the model factors through
the record map `R` exactly when it is constant on every fiber of `R`. -/
theorem recoverable_iff [Nonempty Z] (R : Mdl → Rec) (Q : Mdl → Z) :
    (∃ g : Rec → Z, ∀ m, Q m = g (R m)) ↔ ∀ m m', R m = R m' → Q m = Q m' := by
  constructor
  · rintro ⟨g, hg⟩ m m' h
    rw [hg m, hg m', h]
  · intro hconst
    refine ⟨fun r => if h : ∃ m, R m = r then Q (Classical.choose h)
      else Classical.arbitrary Z, fun m => ?_⟩
    have hex : ∃ m', R m' = R m := ⟨m, rfl⟩
    show Q m = (if h : ∃ m', R m' = R m then Q (Classical.choose h) else _)
    split_ifs
    exact (hconst _ _ (Classical.choose_spec hex)).symm

/-- The range form, which is `GoldenSphere.factors_through_iff`. -/
theorem recoverable_on_range_iff (R : Mdl → Rec) (Q : Mdl → Z) :
    (∃ g : Set.range R → Z, ∀ m, g ⟨R m, ⟨m, rfl⟩⟩ = Q m) ↔
      ∀ m m', R m = R m' → Q m = Q m' :=
  GoldenSphere.factors_through_iff R Q

/-- The hidden bit is not recoverable from the clock-only record. -/
theorem hidden_bit_not_recoverable {E : Type} (q : ℕ) (ev : ℕ → E) :
    ¬ ∃ g : (ℕ → ℕ) → Bool, ∀ b, b = g (clockRecord q ev b) := by
  intro h
  have := (recoverable_iff (clockRecord q ev) (fun b : Bool => b)).1 h false true rfl
  exact Bool.false_ne_true this

/-- The hidden bit is recoverable once the interface reads it. -/
theorem hidden_bit_recoverable {E : Type} (q : ℕ) (ev : ℕ → E) :
    ∃ g : (ℕ → ℕ) × Bool → Bool, ∀ b, b = g (bitRecord q ev b) :=
  ⟨Prod.snd, fun _ => rfl⟩

end Recover

/-! ### 3. Total variation and the distinguishability pseudometric -/

section TV

variable {Z : Type} [Fintype Z]

/-- Total variation distance between two finite laws. -/
def tv (p q : Z → ℝ) : ℝ := (1 / 2) * ∑ z, |p z - q z|

theorem tv_nonneg (p q : Z → ℝ) : 0 ≤ tv p q := by
  unfold tv; have := Finset.sum_nonneg fun z (_ : z ∈ univ) => abs_nonneg (p z - q z)
  linarith

theorem tv_comm (p q : Z → ℝ) : tv p q = tv q p := by
  unfold tv; congr 1; exact Finset.sum_congr rfl fun z _ => abs_sub_comm _ _

theorem tv_self (p : Z → ℝ) : tv p p = 0 := by simp [tv]

theorem tv_triangle (p q r : Z → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with z
  exact abs_sub_le _ _ _

theorem tv_eq_zero_iff (p q : Z → ℝ) : tv p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hs : ∑ z, |p z - q z| = 0 := by unfold tv at h; linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z (_ : z ∈ univ) => abs_nonneg _).1 hs
    funext z
    have := hz z (mem_univ z)
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  · rintro rfl; exact tv_self p

variable {P : Type} [Fintype P] [Nonempty P]

/-- The distinguishability pseudometric `d(M, M') = max_π d_TV(P^M_π, P^M'_π)` between two
models, each given by its family of transcript laws indexed by a finite set of policies. -/
def dist (M M' : P → Z → ℝ) : ℝ := univ.sup' univ_nonempty fun π => tv (M π) (M' π)

theorem tv_le_dist (M M' : P → Z → ℝ) (π : P) : tv (M π) (M' π) ≤ dist M M' :=
  le_sup' (fun π => tv (M π) (M' π)) (mem_univ π)

theorem dist_nonneg (M M' : P → Z → ℝ) : 0 ≤ dist M M' :=
  (tv_nonneg _ _).trans (tv_le_dist M M' (Classical.arbitrary P))

theorem dist_comm (M M' : P → Z → ℝ) : dist M M' = dist M' M := by
  unfold dist; simp only [tv_comm (M _)]

theorem dist_self (M : P → Z → ℝ) : dist M M = 0 := by
  unfold dist; simp only [tv_self]; exact sup'_const _ _

theorem dist_triangle (M M' M'' : P → Z → ℝ) : dist M M'' ≤ dist M M' + dist M' M'' :=
  sup'_le _ _ fun π _ =>
    (tv_triangle _ (M' π) _).trans (add_le_add (tv_le_dist M M' π) (tv_le_dist M' M'' π))

/-- `d = 0` exactly on a fiber of the record map `M ↦ (P^M_π)_π`. -/
theorem dist_eq_zero_iff (M M' : P → Z → ℝ) : dist M M' = 0 ↔ M = M' := by
  constructor
  · intro h
    funext π
    have h1 := tv_le_dist M M' π
    have h2 := tv_nonneg (M π) (M' π)
    exact (tv_eq_zero_iff _ _).1 (le_antisymm (h ▸ h1) h2)
  · rintro rfl; exact dist_self M

/-- A finite probability law. -/
structure IsLaw (p : Z → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ p z
  total : ∑ z, p z = 1

/-- Success probability, with equal priors, of a (possibly randomized) outcome-wise rule `w`
that guesses the first hypothesis with probability `w z` at outcome `z`. -/
def success (p q w : Z → ℝ) : ℝ := (1 / 2) * ∑ z, (w z * p z + (1 - w z) * q z)

/-- The maximum-likelihood rule. -/
def mlRule (p q : Z → ℝ) : Z → ℝ := fun z => if q z ≤ p z then 1 else 0

theorem success_le_max (p q w : Z → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1) :
    success p q w ≤ (1 / 2) * ∑ z, max (p z) (q z) := by
  unfold success
  gcongr with z
  obtain ⟨h0, h1⟩ := hw z
  have hp := le_max_left (p z) (q z)
  have hq := le_max_right (p z) (q z)
  nlinarith [mul_le_mul_of_nonneg_left hp h0, mul_le_mul_of_nonneg_left hq (sub_nonneg.2 h1)]

theorem success_mlRule (p q : Z → ℝ) :
    success p q (mlRule p q) = (1 / 2) * ∑ z, max (p z) (q z) := by
  unfold success mlRule
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right (le_of_not_ge h)]; ring

theorem half_sum_max {p q : Z → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    (1 / 2) * ∑ z, max (p z) (q z) = (1 + tv p q) / 2 := by
  have hpt : ∀ z, max (p z) (q z) = (p z + q z + |p z - q z|) / 2 := by
    intro z
    rcases le_total (q z) (p z) with h | h
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  simp only [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, hp.total, hq.total]
  unfold tv; ring

/-- **Optimal two-hypothesis success.** With equal priors, the maximum-likelihood rule
succeeds with probability `(1 + d_TV(p, q)) / 2`, and no outcome-wise rule, deterministic
or randomized, does better. -/
theorem optimal_success {p q : Z → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    success p q (mlRule p q) = (1 + tv p q) / 2 ∧
      ∀ w : Z → ℝ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → success p q w ≤ (1 + tv p q) / 2 := by
  refine ⟨by rw [success_mlRule, half_sum_max hp hq], fun w hw => ?_⟩
  rw [← half_sum_max hp hq]; exact success_le_max p q w hw

/-- On a collapsed fiber (`d = 0`) every rule under every policy succeeds with probability
exactly `1/2`. -/
theorem collapse_half {M M' : P → Z → ℝ} (hM : ∀ π, IsLaw (M π)) (hd : dist M M' = 0)
    (π : P) (w : Z → ℝ) : success (M π) (M' π) w = 1 / 2 := by
  rw [(dist_eq_zero_iff M M').1 hd]
  unfold success
  have : ∀ z, w z * M' π z + (1 - w z) * M' π z = M' π z := fun z => by ring
  simp only [this]
  rw [← (dist_eq_zero_iff M M').1 hd, (hM π).total]; ring

end TV

/-! ### 6. Two grooves with the same laws -/

section Grooves

open OneBitFriends

variable {α : Type} [Fintype α]

/-- Exit law of first action `a` under a seed law `μ` and exit decoder `φ s a ∈ {0, 1}`. -/
def exitLaw (μ : α → ℝ) (φ : α → Bit → Bit) (a : Bit) : Bit → ℝ :=
  firstLaw μ fun s => φ s a

/-- Exactness: each of the two first actions exits with probability `1/2`. -/
def GrooveExact (μ : α → ℝ) (φ : α → Bit → Bit) : Prop := ∀ a, exitLaw μ φ a = fair

/-- Probability that at least one of the two branches exits, both read with the same seed. -/
def unionExit (μ : α → ℝ) (φ : α → Bit → Bit) : ℝ :=
  ∑ s, if φ s 0 = 1 ∨ φ s 1 = 1 then μ s else 0

/-- Shared realization `(S, S)`. -/
def sharedGroove : Bit → Bit → Bit := fun s _ => s

/-- Anti realization `(S, 1 - S)`. -/
def antiGroove : Bit → Bit → Bit := fun s a => if a = 0 then s else flipBit s

/-- Every exact seed has entropy at least one bit. -/
theorem groove_entropy_ge (μ : α → ℝ) (h0 : ∀ s, 0 ≤ μ s) (φ : α → Bit → Bit)
    (h : GrooveExact μ φ) : 1 ≤ pmfEntropy μ :=
  entropy_ge_one_of_fair_reply μ h0 (fun s => φ s 0) (h 0)

theorem sharedGroove_exact : GrooveExact fair sharedGroove := by
  intro a; funext b
  fin_cases b <;> simp [exitLaw, firstLaw, sharedGroove, fair]

theorem antiGroove_exact : GrooveExact fair antiGroove := by
  intro a; funext b
  fin_cases a <;> fin_cases b <;>
    simp [exitLaw, firstLaw, antiGroove, flipBit, fair, Fin.sum_univ_two]

theorem unionExit_shared : unionExit fair sharedGroove = 1 / 2 := by
  simp [unionExit, sharedGroove, fair]

theorem unionExit_anti : unionExit fair antiGroove = 1 := by
  simp [unionExit, antiGroove, flipBit, fair, Fin.sum_univ_two]
  norm_num

/-- A policy without access to the seed chooses its action with weights `ν`; for every exact
realization it exits with probability `1/2`. -/
theorem blind_policy_exit (μ : α → ℝ) (φ : α → Bit → Bit) (h : GrooveExact μ φ)
    (ν : Bit → ℝ) (hν : ∑ a, ν a = 1) : ∑ a, ν a * exitLaw μ φ a 1 = 1 / 2 := by
  have he : ∀ a, exitLaw μ φ a 1 = 1 / 2 := fun a => by rw [h a]; rfl
  simp only [he]
  rw [← Finset.sum_mul, hν]; ring

/-- **Theorem 3 (two grooves with the same laws).** Every exact seed has entropy at least one
bit; the fair bit with the shared and with the anti realization is exact with entropy one;
the probability that at least one branch exits is `1/2` for the shared and `1` for the anti
realization; and a policy without access to the seed exits with probability `1/2`. -/
theorem two_grooves :
    (∀ (μ : α → ℝ) (φ : α → Bit → Bit), (∀ s, 0 ≤ μ s) → GrooveExact μ φ →
        1 ≤ pmfEntropy μ) ∧
      GrooveExact fair sharedGroove ∧ GrooveExact fair antiGroove ∧ pmfEntropy fair = 1 ∧
      unionExit fair sharedGroove = 1 / 2 ∧ unionExit fair antiGroove = 1 ∧
      (∀ ν : Bit → ℝ, ∑ a, ν a = 1 →
        ∑ a, ν a * exitLaw fair sharedGroove a 1 = 1 / 2 ∧
        ∑ a, ν a * exitLaw fair antiGroove a 1 = 1 / 2) :=
  ⟨fun μ φ h0 h => groove_entropy_ge μ h0 φ h, sharedGroove_exact, antiGroove_exact,
    fair_entropy, unionExit_shared, unionExit_anti, fun ν hν =>
      ⟨blind_policy_exit _ _ sharedGroove_exact ν hν,
        blind_policy_exit _ _ antiGroove_exact ν hν⟩⟩

end Grooves

/-! ### 4. Lighting the branches -/

section Tree

variable {A Y : Type}

/-- Histories: lists of action-response rounds, oldest first. -/
abbrev Hist (A Y : Type) := List (A × Y)

variable (adm : Hist A Y → Finset A) (K : Hist A Y → A → Y → ℝ)

/-- A retained history: every round uses an admitted action and a response of positive
probability, given the prefix before it. -/
def Retained (h : Hist A Y) : Prop :=
  ∀ i (hi : i < h.length), h[i].1 ∈ adm (h.take i) ∧ 0 < K (h.take i) h[i].1 h[i].2

/-- The marked layers: the root at time `0`, then all retained children of marked
histories. -/
def layer : ℕ → Set (Hist A Y)
  | 0 => {[]}
  | t + 1 => {h' | ∃ h ∈ layer t, ∃ a ∈ adm h, ∃ y, 0 < K h a y ∧ h' = h ++ [(a, y)]}

variable {adm K}

theorem retained_nil : Retained adm K [] := fun i hi => absurd hi (by simp)

theorem retained_append_iff (h : Hist A Y) (x : A × Y) :
    Retained adm K (h ++ [x]) ↔ Retained adm K h ∧ x.1 ∈ adm h ∧ 0 < K h x.1 x.2 := by
  constructor
  · intro hr
    refine ⟨fun i hi => ?_, ?_⟩
    · have := hr i (by simp; omega)
      rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at this
    · have := hr h.length (by simp)
      simpa [List.take_left] using this
  · rintro ⟨hr, ha, hk⟩ i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i h.length with hlt | hge
    · have := hr i hlt
      rwa [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    · have hieq : i = h.length := by omega
      subst hieq
      simpa [List.take_left] using ⟨ha, hk⟩

/-- **Lighting the branches.** The layer marked at time `t` is exactly the set of retained
histories of length `t`. -/
theorem mem_layer_iff (t : ℕ) (h : Hist A Y) :
    h ∈ layer adm K t ↔ h.length = t ∧ Retained adm K h := by
  induction t generalizing h with
  | zero =>
    simp only [layer, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨rfl, retained_nil⟩
    · rintro ⟨hl, -⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ t ih =>
    constructor
    · rintro ⟨g, hg, a, ha, y, hy, rfl⟩
      obtain ⟨hl, hr⟩ := (ih g).1 hg
      exact ⟨by simp [hl], (retained_append_iff g (a, y)).2 ⟨hr, ha, hy⟩⟩
    · rintro ⟨hl, hr⟩
      rcases List.eq_nil_or_concat h with h0 | ⟨g, x, rfl⟩
      · subst h0; simp at hl
      · rw [List.concat_eq_append] at hl hr
        obtain ⟨hg, ha, hk⟩ := (retained_append_iff g x).1 hr
        refine ⟨g, (ih g).2 ⟨by simp at hl; omega, hg⟩, x.1, ha, x.2, hk, ?_⟩
        simp [List.concat_eq_append]

/-- Prefixes of retained histories are retained. -/
theorem retained_take {h : Hist A Y} (hr : Retained adm K h) (j : ℕ) :
    Retained adm K (h.take j) := by
  intro i hi
  have hi' : i < h.length := by simp at hi; omega
  have hij : i < j := by simp at hi; omega
  have := hr i hi'
  rwa [List.take_take, Nat.min_eq_left hij.le, List.getElem_take]

variable (adm K) in
/-- Some retained history of length `t` lies outside the inside set `U`. -/
def ExitsAt (U : Set (Hist A Y)) (t : ℕ) : Prop := ∃ h ∈ layer adm K t, h ∉ U

/-- **Shortest exit.** If some layer meets the outside, the first such layer `t*` has a
retained history of length `t*` outside `U`, all of whose proper prefixes lie in `U`, and
every retained history outside `U` has length at least `t*`. -/
theorem shortest_exit (U : Set (Hist A Y)) (hex : ∃ t, ExitsAt adm K U t) :
    (∃ h, h.length = Nat.find hex ∧ Retained adm K h ∧ h ∉ U ∧
        ∀ i < Nat.find hex, h.take i ∈ U) ∧
      ∀ h, Retained adm K h → h ∉ U → Nat.find hex ≤ h.length := by
  have hmin : ∀ h, Retained adm K h → h ∉ U → Nat.find hex ≤ h.length := by
    intro h hr hU
    exact Nat.find_min' hex ⟨h, (mem_layer_iff _ h).2 ⟨rfl, hr⟩, hU⟩
  refine ⟨?_, hmin⟩
  obtain ⟨h, hh, hU⟩ := Nat.find_spec hex
  obtain ⟨hl, hr⟩ := (mem_layer_iff _ h).1 hh
  refine ⟨h, hl, hr, hU, fun i hi => ?_⟩
  by_contra hin
  have := hmin _ (retained_take hr i) hin
  rw [List.length_take, Nat.min_eq_left (by omega)] at this
  omega

/-! ### 5. The exit value -/

variable [Fintype Y]
variable (adm K)
variable (U : Hist A Y → Prop) [DecidablePred U]

/-- Expected continuation value of action `a` at `h`. -/
def qval (W : Hist A Y → ℝ) (h : Hist A Y) (a : A) : ℝ := ∑ y, K h a y * W (h ++ [(a, y)])

/-- The exit value with `k` steps remaining: `1` outside `U`; inside, `0` when no step
remains or no action is admitted, and otherwise the best admitted action. -/
def value : ℕ → Hist A Y → ℝ
  | 0, h => if U h then 0 else 1
  | k + 1, h => if U h then
      (if hne : (adm h).Nonempty then (adm h).sup' hne (qval K (value k) h) else 0) else 1

/-- A deterministic adaptive policy reads the full history. -/
abbrev Policy (A Y : Type) := Hist A Y → A

/-- A policy is admissible when it chooses an admitted action wherever one exists. -/
def Admissible (π : Policy A Y) : Prop := ∀ h, (adm h).Nonempty → π h ∈ adm h

/-- Exit probability of `π` within `k` steps, histories stopped upon first exit. -/
def exitProb (π : Policy A Y) : ℕ → Hist A Y → ℝ
  | 0, h => if U h then 0 else 1
  | k + 1, h => if U h then
      (if (adm h).Nonempty then qval K (exitProb π k) h (π h) else 0) else 1

variable {adm K U}

theorem qval_mono (hK : ∀ h a y, 0 ≤ K h a y) {W W' : Hist A Y → ℝ}
    (hW : ∀ h, W h ≤ W' h) (h : Hist A Y) (a : A) : qval K W h a ≤ qval K W' h a :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hW _) (hK h a y)

theorem qval_nonneg (hK : ∀ h a y, 0 ≤ K h a y) {W : Hist A Y → ℝ} (hW : ∀ h, 0 ≤ W h)
    (h : Hist A Y) (a : A) : 0 ≤ qval K W h a :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hK h a y) (hW _)

theorem qval_le_one (hK : ∀ h a y, 0 ≤ K h a y) (hK1 : ∀ h a, ∑ y, K h a y = 1)
    {W : Hist A Y → ℝ} (hW : ∀ h, W h ≤ 1) (h : Hist A Y) (a : A) : qval K W h a ≤ 1 := by
  calc qval K W h a ≤ ∑ y, K h a y * 1 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hW _) (hK h a y)
    _ = 1 := by simp [hK1]

theorem value_nonneg (hK : ∀ h a y, 0 ≤ K h a y) (k : ℕ) (h : Hist A Y) :
    0 ≤ value adm K U k h := by
  induction k generalizing h with
  | zero => unfold value; split_ifs <;> norm_num
  | succ k ih =>
    unfold value
    split_ifs with hU hne
    · exact (qval_nonneg hK ih h hne.choose).trans (le_sup' _ hne.choose_spec)
    · exact le_rfl
    · exact zero_le_one

theorem value_le_one (hK : ∀ h a y, 0 ≤ K h a y) (hK1 : ∀ h a, ∑ y, K h a y = 1)
    (k : ℕ) (h : Hist A Y) : value adm K U k h ≤ 1 := by
  induction k generalizing h with
  | zero => unfold value; split_ifs <;> norm_num
  | succ k ih =>
    unfold value
    split_ifs with hU hne
    · exact sup'_le _ _ fun a _ => qval_le_one hK hK1 ih h a
    · exact zero_le_one
    · exact le_rfl

/-- **Upper bound.** No admissible policy exits with higher probability than the value. -/
theorem exitProb_le_value (hK : ∀ h a y, 0 ≤ K h a y) {π : Policy A Y}
    (hπ : Admissible adm π) (k : ℕ) (h : Hist A Y) :
    exitProb adm K U π k h ≤ value adm K U k h := by
  induction k generalizing h with
  | zero => simp [exitProb, value]
  | succ k ih =>
    unfold exitProb value
    split_ifs with hU hne
    · exact (qval_mono hK ih h (π h)).trans (le_sup' _ (hπ h hne))
    · exact le_rfl
    · exact le_rfl

variable (adm K U) in
/-- The greedy policy for horizon `N`: at `h`, with `N - |h|` steps remaining, choose an
admitted action of largest continuation value. -/
def greedy [Nonempty A] (N : ℕ) : Policy A Y := fun h =>
  if hne : (adm h).Nonempty then
    Classical.choose ((adm h).exists_max_image (qval K (value adm K U (N - h.length - 1)) h) hne)
  else Classical.arbitrary A

theorem greedy_admissible [Nonempty A] (N : ℕ) : Admissible adm (greedy adm K U N : Policy A Y) := by
  intro h hne
  unfold greedy
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec ((adm h).exists_max_image _ hne)).1

/-- **Attainment.** The greedy policy attains the value at every history `h` with
`|h| + k = N`. -/
theorem greedy_attains [Nonempty A] (N k : ℕ) (h : Hist A Y) (hN : h.length + k = N) :
    exitProb adm K U (greedy adm K U N) k h = value adm K U k h := by
  induction k generalizing h with
  | zero => simp [exitProb, value]
  | succ k ih =>
    unfold exitProb value
    split_ifs with hU hne
    · have hchild : ∀ y, exitProb adm K U (greedy adm K U N) k (h ++ [(greedy adm K U N h, y)]) =
          value adm K U k (h ++ [(greedy adm K U N h, y)]) :=
        fun y => ih _ (by simp; omega)
      have hq : qval K (exitProb adm K U (greedy adm K U N) k) h (greedy adm K U N h) =
          qval K (value adm K U k) h (greedy adm K U N h) :=
        Finset.sum_congr rfl fun y _ => by rw [hchild y]
      rw [hq]
      have hk : N - h.length - 1 = k := by omega
      have hspec := Classical.choose_spec
        ((adm h).exists_max_image (qval K (value adm K U (N - h.length - 1)) h) hne)
      rw [hk] at hspec
      apply le_antisymm
      · exact le_sup' _ (greedy_admissible N h hne)
      · apply sup'_le
        intro a ha
        have hg : greedy adm K U N h = Classical.choose
            ((adm h).exists_max_image (qval K (value adm K U (N - h.length - 1)) h) hne) := by
          unfold greedy; simp only [hne, ↓reduceDIte]
        rw [hg]
        convert hspec.2 a ha using 3; rw [hk]
    · rfl
    · rfl

/-- **Optimality of the value.** At the root, the greedy policy is admissible and attains
`V(N, [])`, and every admissible policy has exit probability at most `V(N, [])`. -/
theorem value_optimal [Nonempty A] (hK : ∀ h a y, 0 ≤ K h a y) (N : ℕ) :
    Admissible adm (greedy adm K U N : Policy A Y) ∧
      exitProb adm K U (greedy adm K U N) N [] = value adm K U N [] ∧
      ∀ π : Policy A Y, Admissible adm π → exitProb adm K U π N [] ≤ value adm K U N [] :=
  ⟨greedy_admissible N, greedy_attains N N [] (by simp),
    fun _ hπ => exitProb_le_value hK hπ N []⟩

variable (adm K U) in
/-- Reachability of the outside within `k` steps along admitted actions and
positive-probability responses. -/
def Reach : ℕ → Hist A Y → Prop
  | 0, h => ¬ U h
  | k + 1, h => ¬ U h ∨ ∃ a ∈ adm h, ∃ y, 0 < K h a y ∧ Reach k (h ++ [(a, y)])

omit [Fintype Y] in
theorem mul_pos_iff_of_nonneg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne ha fun h0 => ?_, lt_of_le_of_ne hb fun h0 => ?_⟩ <;>
      · rw [← h0] at h; simp at h
  · rintro ⟨h1, h2⟩; exact mul_pos h1 h2

/-- **Positive value is reachability.** -/
theorem value_pos_iff (hK : ∀ h a y, 0 ≤ K h a y) (k : ℕ) (h : Hist A Y) :
    0 < value adm K U k h ↔ Reach adm K U k h := by
  induction k generalizing h with
  | zero => unfold value Reach; split_ifs with hU <;> simp [hU]
  | succ k ih =>
    unfold value Reach
    by_cases hU : U h
    · simp only [hU, ↓reduceIte, not_true_eq_false, false_or]
      split_ifs with hne
      · rw [Finset.lt_sup'_iff]
        apply exists_congr; intro a; apply and_congr_right; intro _
        unfold qval
        rw [Finset.sum_pos_iff_of_nonneg fun y _ => mul_nonneg (hK h a y)
          (value_nonneg hK k _)]
        simp only [mem_univ, true_and]
        apply exists_congr; intro y
        rw [mul_pos_iff_of_nonneg' (hK h a y) (value_nonneg hK k _), ih]
      · simp only [lt_irrefl, false_iff, not_exists, not_and]
        intro a ha
        exact absurd ⟨a, ha⟩ hne
    · simp [hU]

omit [Fintype Y] [DecidablePred U] in
/-- Reachability from a retained history `g` is the existence of a retained extension of at
most `k` further rounds that lies outside `U`. -/
theorem reach_iff_retained (k : ℕ) (g : Hist A Y) (hg : Retained adm K g) :
    Reach adm K U k g ↔ ∃ h, Retained adm K h ∧ g <+: h ∧ h.length ≤ g.length + k ∧ ¬ U h := by
  induction k generalizing g with
  | zero =>
    constructor
    · intro hU; exact ⟨g, hg, List.prefix_refl g, by omega, hU⟩
    · rintro ⟨h, -, hp, hl, hU⟩
      have := hp.eq_of_length (le_antisymm hp.length_le (by omega))
      unfold Reach; rwa [this]
  | succ k ih =>
    constructor
    · rintro (hU | ⟨a, ha, y, hy, hr⟩)
      · exact ⟨g, hg, List.prefix_refl g, by omega, hU⟩
      · have hc : Retained adm K (g ++ [(a, y)]) := (retained_append_iff g (a, y)).2 ⟨hg, ha, hy⟩
        obtain ⟨h, hh, hp, hl, hU⟩ := (ih _ hc).1 hr
        exact ⟨h, hh, (List.prefix_append g [(a, y)]).trans hp, by simp at hl; omega, hU⟩
    · rintro ⟨h, hh, hp, hl, hU⟩
      rcases Nat.lt_or_ge g.length h.length with hlt | hge
      · right
        set x := h[g.length] with hx
        have htake : h.take g.length = g := (List.prefix_iff_eq_take.1 hp).symm
        have hstep := hh g.length hlt
        rw [htake] at hstep
        have hcx : h.take (g.length + 1) = g ++ [x] := by
          rw [List.take_add_one, htake, List.getElem?_eq_getElem hlt]; rfl
        refine ⟨x.1, hstep.1, x.2, hstep.2, (ih _ ?_).2 ⟨h, hh, ?_, ?_, hU⟩⟩
        · have := retained_take hh (g.length + 1); rwa [hcx] at this
        · rw [← hcx]; exact List.take_prefix _ _
        · simp; omega
      · left
        have := hp.eq_of_length (le_antisymm hp.length_le hge)
        rwa [this]

/-- **Value, reachability and the lit branches.** The value at the root is positive exactly
when some retained history of length at most `k` lies outside `U`. -/
theorem value_pos_iff_exit_history (hK : ∀ h a y, 0 ≤ K h a y) (k : ℕ) :
    0 < value adm K U k [] ↔ ∃ h, Retained adm K h ∧ h.length ≤ k ∧ ¬ U h := by
  rw [value_pos_iff hK, reach_iff_retained k [] retained_nil]
  simp

/-- Value one is attained by the greedy policy: it exits almost surely. -/
theorem greedy_exits_surely [Nonempty A] {N : ℕ} (h1 : value adm K U N [] = 1) :
    exitProb adm K U (greedy adm K U N) N [] = 1 := by
  rw [greedy_attains N N [] (by simp), h1]

end Tree

/-! ### 7. Feedback inside the loop -/

section Feedback

variable {Ω Ω' Rec X : Type} [Fintype Ω] [Fintype Ω'] [Fintype Rec] [DecidableEq Rec]

/-- The belief trajectory of the confidence update of `Love.lean`, when the whole evidence
stream is the function `E` of one record `r`. -/
def belief (ρ g β z₀ : ℝ) (E : Rec → ℕ → ℝ) (r : Rec) : ℕ → ℝ :=
  Love.orbit ρ g β (E r) z₀

/-- Law of the record `R` under a finite seed law `μ`. -/
def recordLaw (μ : Ω → ℝ) (R : Ω → Rec) (r : Rec) : ℝ := ∑ ω, if R ω = r then μ ω else 0

/-- Probability of an event `S` for a function `f` of the record. -/
def eventProb (μ : Ω → ℝ) (R : Ω → Rec) (f : Rec → X) (S : Set X) : ℝ :=
  ∑ ω, if f (R ω) ∈ S then μ ω else 0

/-- Pushforward: the law of `f(R)` depends on the model only through the law of `R`. -/
theorem eventProb_eq (μ : Ω → ℝ) (R : Ω → Rec) (f : Rec → X) (S : Set X) :
    eventProb μ R f S = ∑ r, if f r ∈ S then recordLaw μ R r else 0 := by
  unfold eventProb recordLaw
  have h1 : ∀ ω, (if f (R ω) ∈ S then μ ω else 0) =
      ∑ r, if R ω = r then (if f r ∈ S then μ ω else 0) else 0 := by
    intro ω; rw [Finset.sum_ite_eq]; simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl
  · exact Finset.sum_eq_zero fun ω _ => by split_ifs <;> rfl

/-- **Equal record laws give equal belief-trajectory laws.** Two models with possibly
different seeds and record maps, but equal record laws, give every event on whole belief
trajectories the same probability, for any common initial state. -/
theorem belief_law_eq (ρ g β z₀ : ℝ) (E : Rec → ℕ → ℝ) (μ : Ω → ℝ) (R : Ω → Rec)
    (μ' : Ω' → ℝ) (R' : Ω' → Rec) (hlaw : recordLaw μ R = recordLaw μ' R')
    (S : Set (ℕ → ℝ)) :
    eventProb μ R (belief ρ g β z₀ E) S = eventProb μ' R' (belief ρ g β z₀ E) S := by
  rw [eventProb_eq, eventProb_eq, hlaw]

omit [Fintype Rec] [DecidableEq Rec] in
/-- Two readers of the same record with different initial states converge in the
contracting regime. -/
theorem same_record_reconcile {ρ g β : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hr : ρ + g < 1) (E : Rec → ℕ → ℝ) (r : Rec) (z₀ z₀' : ℝ) :
    Filter.Tendsto (fun t => belief ρ g β z₀ E r t - belief ρ g β z₀' E r t)
      Filter.atTop (nhds 0) :=
  Love.reconcile hρ hg hβ hr (E r) z₀ z₀'

end Feedback

end ObservableLoop
end CausalSpectrum
