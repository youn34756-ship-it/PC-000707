import Mathlib

noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace PhysicsCommons.KaplanYorke

abbrev PhaseSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- A self-map of `B` represented by an ambient function that is C² near `B`. -/
structure C2SelfMap (B : Set (PhaseSpace n)) where
  toFun : PhaseSpace n → PhaseSpace n
  smoothAt : ∀ x ∈ B, ContDiffAt ℝ 2 toFun x
  selfMap : MapsTo toFun B B

variable {B : Set (PhaseSpace n)}

/-- The map, its derivative, and its second derivative, each restricted to `B`. -/
def C2SelfMap.jets (f : C2SelfMap B) :
    C(B, PhaseSpace n) × C(B, PhaseSpace n →L[ℝ] PhaseSpace n) ×
      C(B, PhaseSpace n [×2]→L[ℝ] PhaseSpace n) :=
  (⟨fun x => f.toFun x, continuousOn_iff_continuous_domRestrict.mp
      (fun x hx => (f.smoothAt x hx).continuousAt.continuousWithinAt)⟩,
   ⟨fun x => fderiv ℝ f.toFun x, continuousOn_iff_continuous_domRestrict.mp
      (fun x hx => ((f.smoothAt x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt)⟩,
   ⟨fun x => iteratedFDeriv ℝ 2 f.toFun x, continuousOn_iff_continuous_domRestrict.mp
      (fun x hx => ((f.smoothAt x hx).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt)⟩)

/-- For compact `B`, the compact-open topology on each component gives uniform convergence. -/
instance : TopologicalSpace (C2SelfMap B) :=
  TopologicalSpace.induced C2SelfMap.jets inferInstance

def IsStrongAttractor (f : C2SelfMap B) (A : Set (PhaseSpace n)) : Prop :=
  A ⊆ B ∧ ∀ᵐ x ∂(volume.restrict B),
    omegaLimit atTop (fun m : ℕ => f.toFun^[m]) {x} = A

/-- Multiplicative Lyapunov numbers, including zero for exponent minus infinity. -/
def HasLyapunovNumbers (f : C2SelfMap B) (rates : Fin n → ℝ) : Prop :=
  Antitone rates ∧ (∀ i, 0 ≤ rates i) ∧
    ∀ᵐ x ∂(volume.restrict B), ∀ i : Fin n,
      Tendsto (fun m : ℕ =>
        Real.rpow ((fderiv ℝ (f.toFun^[m + 1]) x).toLinearMap.singularValues i.val)
          (1 / ((m : ℝ) + 1))) atTop (𝓝 (rates i))

/-- The exponential of the sum of the first `k` exponents. -/
def partialGrowth (rates : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), rates i

def lastNoncontractingIndex (rates : Fin n → ℝ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k => 1 ≤ partialGrowth rates k).sup id

def kaplanYorkeDimension (rates : Fin n → ℝ) : ℝ :=
  let k := lastNoncontractingIndex rates
  if hk : k < n then
    let next := rates ⟨k, hk⟩
    if next = 0 then k else k + Real.log (partialGrowth rates k) / |Real.log next|
  else n

/-- Each coordinate is assigned to its half-open grid interval. -/
def gridCell (ε : ℝ) (x : PhaseSpace n) : Fin n → ℤ :=
  fun i => ⌊x.ofLp i / ε⌋

/-- The minimum number of cells covering fraction `θ` of the iterates numbered `1` to `M`. -/
def gridCoverCount (f : C2SelfMap B) (x : PhaseSpace n) (ε θ : ℝ) (M : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ cells : Finset (Fin n → ℤ), cells.card = k ∧
    θ * (M : ℝ) ≤ ((Finset.range M).filter
      (fun j => gridCell ε ((f.toFun^[j + 1]) x) ∈ cells)).card}

/-- The inner limit of the integer counts is eventual equality at each sufficiently small scale. -/
def HasProbabilisticDimension (f : C2SelfMap B) (d : ℝ) : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ᵐ x ∂(volume.restrict B),
    ∃ N : ℝ → ℕ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ M in atTop, gridCoverCount f x ε θ M = N ε) ∧
      Tendsto (fun ε => Real.log (N ε : ℝ) / Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) (𝓝 d)

def exceptionalMaps (B : Set (PhaseSpace n)) : Set (C2SelfMap B) :=
  {f | MapsTo f.toFun B (interior B) ∧
    ∃ (A : Set (PhaseSpace n)) (rates : Fin n → ℝ),
      IsStrongAttractor f A ∧ HasLyapunovNumbers f rates ∧
      ¬ HasProbabilisticDimension f (kaplanYorkeDimension rates)}

end PhysicsCommons.KaplanYorke

end

/- Above are the V1 definitions from OpenPhysics-Bench/physics-commons-tasks, PC-000707.
   Below is an independent proof of the negation of the registered assertion. -/

/-! ## Parity -/
section
open Filter MeasureTheory Set
namespace Spiral
variable {X : Type*}
def rise (T : X → X) (h : X → ℤ) (x : X) : ℕ → ℤ
| 0 => 0
| n+1 => h x + rise T h (T x) n

def upper (T : X → X) (h : X → ℤ) (x : X) : Prop :=
  ∃ b : ℤ, ∀ n, rise T h x n ≤ b

def cap (T : X → X) (h : X → ℤ) (x : X) (b : ℤ) : Prop :=
  ∃ k : ℕ, ∀ n ≥ k, rise T h x n ≤ b

def peak (T : X → X) (h : X → ℤ) (x : X) (b : ℤ) : Prop :=
  cap T h x b ∧ ¬ cap T h x (b-1)

variable {T : X → X} {h : X → ℤ}

theorem shiftUpper (T : X → X) (h : X → ℤ) (x : X) :
    upper T h (T x) ↔ upper T h x := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨max 0 (b+h x), ?_⟩
    rintro (_|n)
    · simp [rise]
    · rw [rise]
      specialize hb n
      omega
  · rintro ⟨b,hb⟩
    refine ⟨b-h x,fun n => ?_⟩
    specialize hb (n+1)
    rw [rise] at hb
    omega

theorem shiftCap (T : X → X) (h : X → ℤ) (x : X) (b : ℤ) :
    cap T h (T x) b ↔ cap T h x (b+h x) := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k+1, ?_⟩
    rintro (_|n) hn
    · omega
    · rw [rise]
      specialize hk n (by omega)
      omega
  · rintro ⟨k,hk⟩
    refine ⟨k, fun n hn => ?_⟩
    specialize hk (n+1) (by omega)
    rw [rise] at hk
    omega

theorem shiftPeak (T : X → X) (h : X → ℤ) (x : X) (b : ℤ) :
    peak T h (T x) b ↔ peak T h x (b+h x) := by
  unfold peak
  rw [shiftCap,shiftCap,show b-1+h x=b+h x-1 by omega]

theorem negRise (T : X → X) (h : X → ℤ) (J : X → X) (jc : Function.Commute T J)
    (neg : ∀ x, h (J x) = -h x) (x : X) (n : ℕ) :
    rise T h (J x) n = -rise T h x n := by
  induction n generalizing x with
  | zero => simp [rise]
  | succ n ih => rw [rise, rise, jc x, ih, neg]; omega

theorem hasPeak {x : X} (hi : upper T h x)
    (lo : ∃ a, ∀ n, a ≤ rise T h x n) : ∃ b, peak T h x b := by
  classical
  obtain ⟨u,hu⟩ := hi
  obtain ⟨a,ha⟩ := lo
  have he : ∃ k : ℕ, cap T h x (a+k) := by
    refine ⟨(u-a).toNat,0,fun n _ => ?_⟩
    specialize hu n
    omega
  let k := Nat.find he
  refine ⟨a+k,Nat.find_spec he,fun hc => ?_⟩
  by_cases hk : k = 0
  · obtain ⟨j,hj⟩ := hc
    specialize hj j le_rfl
    specialize ha j
    omega
  · have hm : Nat.find he ≤ k-1 := Nat.find_min' he (by
      rw [show a+((k-1:ℕ):ℤ)=a+k-1 by omega]
      exact hc)
    unfold k at *
    omega

theorem peakSame {x : X} {a b : ℤ} (ha : peak T h x a) (hb : peak T h x b) :
    a = b := by
  obtain ⟨⟨i,hi⟩,h⟩ := ha
  obtain ⟨⟨j,hj⟩,g⟩ := hb
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact g ⟨i,fun n hn' => by specialize hi n hn'; omega⟩
  · exact h ⟨j,fun n hn' => by specialize hj n hn'; omega⟩

end Spiral
end

/-! ## Drift -/
section
open Filter MeasureTheory Set
namespace Spiral
variable {X : Type*} [MeasurableSpace X] {T J : X → X} {h : X → ℤ}
  {μ : Measure X}

theorem riseMeas (ht : Measurable T) (hh : Measurable h) (n : ℕ) :
    Measurable (fun x => rise T h x n) := by
  induction n with
  | zero => simp only [rise]; exact measurable_const
  | succ n ih =>
    simp only [rise]
    exact hh.add (ih.comp ht)

theorem upperMeas (ht : Measurable T) (hh : Measurable h) :
    MeasurableSet {x | upper T h x} := by
  simp only [upper,ofPred_exists,ofPred_forall]
  exact MeasurableSet.iUnion fun b => MeasurableSet.iInter fun n =>
    measurableSet_le (riseMeas ht hh n) measurable_const

def evenPeak (T : X → X) (h : X → ℤ) (x : X) : Prop :=
  ∃ b : ℤ, Even b ∧ peak T h x b

theorem capMeas (ht : Measurable T) (hh : Measurable h) (b : ℤ) :
    MeasurableSet {x | cap T h x b} := by
  have hx : {x | cap T h x b} =
      ⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), {x | rise T h x n ≤ b} := by
    ext x; simp [cap]
  rw [hx]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_le (riseMeas ht hh n) measurable_const

theorem evenMeas (ht : Measurable T) (hh : Measurable h) :
    MeasurableSet {x | evenPeak T h x} := by
  simp only [evenPeak,ofPred_exists]
  apply MeasurableSet.iUnion
  intro b
  by_cases he : Even b
  · simp only [he,true_and,peak,ofPred_and]
    exact (capMeas ht hh b).inter (capMeas ht hh (b-1)).compl
  · simp [he]

omit [MeasurableSpace X] in
theorem flipTwice (T : X → X) (odd : ∀ x, h x = 1 ∨ h x = -1) (x : X) :
    evenPeak T h (T (T x)) ↔ evenPeak T h x := by
  constructor
  · rintro ⟨b,⟨k,hk⟩,hb⟩
    rw [shiftPeak,shiftPeak] at hb
    refine ⟨_,?_,hb⟩
    rw [Int.even_iff]
    have := odd x
    have := odd (T x)
    omega
  · rintro ⟨b,hb,hp⟩
    refine ⟨b-h x-h (T x),?_,?_⟩
    · rw [Int.even_iff] at *
      have := odd x
      have := odd (T x)
      omega
    · rw [shiftPeak,shiftPeak,show b-h x-h (T x)+h (T x)+h x = b by omega]
      exact hp

omit [MeasurableSpace X] in
theorem flipOnce (T : X → X) (odd : ∀ x, h x = 1 ∨ h x = -1)
    {x : X} (hp : ∃ b, peak T h x b) : evenPeak T h (T x) ↔ ¬ evenPeak T h x := by
  constructor
  · rintro ⟨a,ha,hpa⟩ ⟨b,hb,hpb⟩
    rw [shiftPeak] at hpa
    have he := peakSame hpa hpb
    rw [Int.even_iff] at ha hb
    specialize odd x
    omega
  · intro he
    obtain ⟨b,hb⟩ := hp
    have hne : ¬Even b := fun hy => he ⟨_,hy,hb⟩
    refine ⟨b-h x,?_,?_⟩
    · rw [Int.even_iff] at hne ⊢
      specialize odd x
      omega
    · rw [shiftPeak,sub_add_cancel]
      exact hb

theorem noBound (ht : Ergodic T μ) (ht2 : Ergodic (T ∘ T) μ)
    (hj : MeasurePreserving J μ μ) (hjc : Function.Commute T J)
    (hh : Measurable h) (odd : ∀ x, h x = 1 ∨ h x = -1)
    (neg : ∀ x, h (J x) = -h x) :
    ∀ᵐ x ∂μ, ¬ upper T h x := by
  have hup := ht.toPreErgodic.ae_mem_or_ae_notMem
    (upperMeas ht.measurable hh).nullMeasurableSet
    (Eventually.of_forall fun x => propext (shiftUpper T h x))
  rcases hup with hhi|hhi
  · have ev := ht2.toPreErgodic.ae_mem_or_ae_notMem
      (evenMeas ht.measurable hh).nullMeasurableSet
      (Eventually.of_forall fun x => propext (flipTwice T odd x))
    have eq : ∀ᵐ x ∂μ, evenPeak T h (T x) ↔ evenPeak T h x := by
      rcases ev with he|he
      · filter_upwards [he,ht.toMeasurePreserving.quasiMeasurePreserving.ae he] with x hx htx
        exact iff_of_true htx hx
      · filter_upwards [he,ht.toMeasurePreserving.quasiMeasurePreserving.ae he] with x hx htx
        exact iff_of_false htx hx
    filter_upwards [eq,hj.quasiMeasurePreserving.ae hhi] with x hx hJ hxu
    obtain ⟨u,hu⟩ := hJ
    have hv := flipOnce T odd (x := x) (hasPeak hxu ⟨-u,fun n => by
      specialize hu n
      rw [negRise T h J hjc neg] at hu
      omega⟩)
    tauto
  · exact hhi
end Spiral
end

/-! ## Spin -/
section
open Filter MeasureTheory Real
namespace Spiral
noncomputable section
set_option maxHeartbeats 350000
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev Rad := AddCircle (2*π)
def color (x : Rad) : ℤ :=
  if 0 < Angle.sin x ∨ Angle.sin x = 0 ∧ 0 < Angle.cos x then 1 else -1

theorem color_meas : Measurable color := by
  have h : MeasurableSet {x : Rad | 0 < Angle.sin x ∨ Angle.sin x = 0 ∧ 0 < Angle.cos x} :=
    (measurableSet_lt measurable_const (show Continuous (fun t : Rad => Angle.sin t) from Angle.continuous_sin).measurable).union
    ((measurableSet_eq_fun (show Continuous (fun t : Rad => Angle.sin t) from Angle.continuous_sin).measurable measurable_const).inter
    (measurableSet_lt measurable_const (show Continuous (fun t : Rad => Angle.cos t) from Angle.continuous_cos).measurable))
  exact Measurable.ite h measurable_const measurable_const

theorem color_odd (x : Rad) : color x = 1 ∨ color x = -1 := by
  unfold color; split <;> simp

theorem color_flip (x : Rad) : color ((π : Rad) + x) = -color x := by
  unfold color
  have hs : Angle.sin (x + (π:Rad)) = -Angle.sin x := Angle.sin_add_pi x
  have hc : Angle.cos (x + (π:Rad)) = -Angle.cos x := Angle.cos_add_pi x
  rw [add_comm,hs,hc]
  have hh : Angle.sin x = 0 → Angle.cos x ≠ 0 := by
    intro hz
    have hn : ∀ y : Angle, y.sin = 0 → y.cos ≠ 0 := by
      intro y hy
      rcases Angle.sin_eq_zero_iff.mp hy with he|he <;> simp [he]
    exact hn x hz
  split_ifs <;> first | norm_num; grind | grind

theorem orderDouble {G : Type*} [AddCommGroup G] (a : G) (ha : addOrderOf a = 0) :
    addOrderOf (a+a) = 0 := by
  have hz := addOrderOf_nsmul_eq_zero (a+a)
  rw [← two_nsmul, smul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, ha,zero_dvd_iff] at hz
  rw [← two_nsmul]
  omega

theorem squareErgodic {p : ℝ} [Fact (0 < p)] (a : AddCircle p)
    (ha : addOrderOf a = 0) : Ergodic ((a + ·) ∘ (a + ·)) := by
  have hrot : ((a + ·) ∘ (a + ·)) = ((a+a)+ ·) := by funext z; exact (add_assoc _ _ _).symm
  rw [hrot]
  exact AddCircle.ergodic_add_left.mpr (orderDouble a ha)

theorem shiftDrift {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {μ : Measure G} [μ.IsAddLeftInvariant] (a j : G) (h : G → ℤ)
    (hh : Measurable h) (odd : ∀ x, h x = 1 ∨ h x = -1)
    (flip : ∀ x, h (j + x) = - h x) (ht : Ergodic (a+·) μ)
    (h2 : Ergodic ((a + ·) ∘ (a + ·)) μ) :
    ∀ᵐ x ∂μ, (¬upper (a + ·) h x) ∧ (¬upper (a + ·) h (j+x)) := by
  have hj := measurePreserving_add_left μ j
  have hb := noBound ht h2 hj (by intro x; exact add_left_comm _ _ _) hh odd flip
  exact hb.and (hj.quasiMeasurePreserving.ae hb)

theorem spinDrift {p : ℝ} [Fact (0 < p)] (a j : AddCircle p) (h : AddCircle p → ℤ)
    (hh : Measurable h) (odd : ∀ x, h x = 1 ∨ h x = -1)
    (flip : ∀ x, h (j + x) = - h x) (ha : addOrderOf a = 0) :
    ∀ᵐ x : AddCircle p, (¬upper (a + ·) h x) ∧ (¬upper (a + ·) h (j+x)) := by
  exact shiftDrift a j h hh odd flip (AddCircle.ergodic_add_left.mpr ha) (squareErgodic a ha)

theorem rotation_drift (a : Rad) (ha : addOrderOf a = 0) :
    ∀ᵐ x : Rad, (¬upper (a + ·) color x) ∧
      (¬upper (a + ·) color ((π : Rad)+x)) :=
  spinDrift a (π:Rad) color color_meas color_odd color_flip ha

theorem bothDrifts (a : Rad) (ha : addOrderOf a = 0) :
    ∀ᵐ x : Rad, ∀ b : ℤ, (∃ n, b < rise (a + ·) color x n) ∧
          (∃ n, rise (a + ·) color x n < -b) := by
  filter_upwards [rotation_drift a ha] with x hx b
  constructor
  · by_contra! h
    exact hx.left ⟨b,h⟩
  · by_contra! h
    refine hx.right ⟨b, fun n => ?_⟩
    rw [negRise (a + ·) color ((π : Rad) + ·) (by intro x; exact add_left_comm _ _ _) color_flip]
    specialize h n
    omega

end
end Spiral
end

/-! ## Votes -/
section
open Filter Finset
namespace Spiral

variable {α : Type} [DecidableEq α]

def votes (z : ℕ → α) (a : α) (m : ℕ) : ℕ :=
  ((range m).filter fun j => z j = a).card

theorem voteStep (z : ℕ → α) (a : α) (m : ℕ) :
    votes z a (m+1) = votes z a m + if z m = a then 1 else 0 := by
  simp only [votes,card_filter,sum_range_succ]

theorem votePair (z : ℕ → α) {a b : α} (hne : a ≠ b)
    (ha : z 0 ≠ a) (hb : z 0 ≠ b) {m : ℕ} (hm : 0 < m) :
    votes z a m + votes z b m < m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      simp [votes,ha,hb]
    specialize ih (by omega)
    rw [voteStep,voteStep]
    split_ifs <;> first | omega | grind

theorem voteBound {z : ℕ → α} {a b : α} {K : ℕ}
    (hab : ∀ j ≥ K, z j = a ∨ z j = b)
    {d : α} (h1 : d ≠ a) (h2 : d ≠ b) (m : ℕ) :
    votes z d m ≤ K := by
  rw [votes,←card_range K]
  apply card_le_card
  intro j hj
  obtain ⟨_,hjd⟩ := mem_filter.mp hj
  rw [mem_range]
  by_contra! hn
  rcases hab j hn with h|h <;> grind

theorem noLeader {z : ℕ → α} {a b : α} (hne : a ≠ b)
    (ha : z 0 ≠ a) (hb : z 0 ≠ b)
    (hab : ∀ᶠ j in atTop, z j = a ∨ z j = b)
    (wa : ∃ᶠ m in atTop, m ≤ 2*votes z a m)
    (wb : ∃ᶠ m in atTop, m ≤ 2*votes z b m) :
    ¬ ∀ᶠ m in atTop, ∃ d, m ≤ 2*votes z d m := by
  intro bad
  obtain ⟨k,hk⟩ := eventually_atTop.mp hab
  obtain ⟨l,hl⟩ := eventually_atTop.mp bad
  obtain ⟨n,hn,hna⟩ := frequently_atTop.mp wa (l+2*k+1)
  have stable : ∀ i, n ≤ i → i ≤ 2*votes z a i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hna
    | succ i hi ih =>
      obtain ⟨d,hd⟩ := hl (i+1) (by omega)
      by_cases he : d = a
      · exact he ▸ hd
      by_cases hf : d = b
      · subst d
        have := votePair z hne ha hb (show 0 < i by omega)
        rw [voteStep] at hd
        split at hd <;> omega
      · have := voteBound hk he hf (i+1)
        omega
  obtain ⟨i,hi,hb'⟩ := frequently_atTop.mp wb n
  specialize stable i hi
  have := votePair z hne ha hb (show 0 < i by omega)
  omega

end Spiral
end

/-! ## Grid -/
section
open Filter Finset MeasureTheory Set PhysicsCommons.KaplanYorke
open scoped Topology
namespace Spiral
variable {n : ℕ} {B : Set (PhaseSpace n)}
noncomputable section

def visit (f : C2SelfMap B) (x : PhaseSpace n) (ε : ℝ) (j : ℕ) :=
  gridCell ε ((f.toFun^[j+1]) x)

theorem oneCell (f : C2SelfMap B) (x : PhaseSpace n) (ε : ℝ) (m : ℕ) (hm : 0 < m) :
    gridCoverCount f x ε (1/2) m = 1 ↔ ∃ a, m ≤ 2*votes (visit f x ε) a m := by
  classical
  let z := visit f x ε
  let s : Set ℕ := {k | ∃ t : Finset (Fin n → ℤ), t.card = k ∧
      (1/2:ℝ)*m ≤ ((Finset.range m).filter fun j => z j ∈ t).card}
  change sInf s = 1 ↔ _
  have hne : s.Nonempty := by
    let t := (Finset.range m).image z
    have he : ((Finset.range m).filter fun j => z j ∈ t) = Finset.range m :=
      Finset.filter_true_of_mem fun j hj => Finset.mem_image_of_mem z hj
    refine ⟨t.card,t,rfl,?_⟩
    rw [he,card_range]
    linarith
  have hz : sInf s ≠ 0 := by
    intro he
    obtain ⟨t,ht,ht'⟩ := Nat.sInf_mem hne
    have ht0 := Finset.card_eq_zero.mp (ht.trans he)
    simp [ht0] at ht'
    exact (not_le.mpr (by positivity)) ht'
  constructor
  · intro he
    obtain ⟨t,ht,ht'⟩ := Nat.sInf_mem hne
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (ht.trans he)
    simp only [Finset.mem_singleton] at ht'
    refine ⟨a,?_⟩
    have hs : (m:ℝ) ≤ 2*(votes z a m : ℝ) := by unfold votes; linarith
    exact_mod_cast hs
  · rintro ⟨a,ha⟩
    have hs : 1 ∈ s := by
      refine ⟨{a},by simp,?_⟩
      simp only [Finset.mem_singleton]
      have hl : (m:ℝ) ≤ 2*(votes z a m : ℝ) := by exact_mod_cast ha
      unfold votes at hl
      linarith
    exact le_antisymm (Nat.sInf_le hs) (by omega)

theorem countUnstable {f : C2SelfMap B} {x : PhaseSpace n} {ε : ℝ}
    {a b : Fin n → ℤ} (hne : a ≠ b)
    (ha : visit f x ε 0 ≠ a) (hb : visit f x ε 0 ≠ b)
    (hab : ∀ᶠ j in atTop, visit f x ε j = a ∨ visit f x ε j = b)
    (wa : ∃ᶠ m in atTop, m ≤ 2*votes (visit f x ε) a m)
    (wb : ∃ᶠ m in atTop, m ≤ 2*votes (visit f x ε) b m)
    (K : ℕ) : ¬∀ᶠ m in atTop, gridCoverCount f x ε (1/2) m = K := by
  intro h
  obtain ⟨m,⟨hm,hk⟩,hpos⟩ := ((wa.and_eventually h).and_eventually (eventually_gt_atTop 0)).exists
  have he := hk.symm.trans ((oneCell f x ε m hpos).mpr ⟨a,hm⟩)
  apply noLeader hne ha hb hab wa wb
  filter_upwards [h,eventually_gt_atTop 0] with i hi hip
  exact (oneCell f x ε i hip).mp (hi.trans he)

end
end Spiral
end

/-! ## Mesh -/
section
open Filter MeasureTheory PhysicsCommons.KaplanYorke
open scoped Topology
namespace Spiral
noncomputable section
abbrev P := PhaseSpace 2

theorem unaligned {x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (δ : ℝ) (hd : 0 < δ) : ∃ (e : ℝ) (k l : ℤ),
    0 < e ∧ e < δ ∧ x/e = k ∧ (l:ℝ) < y/e ∧ y/e < (l:ℝ)+1 := by
  have hx : 0 < x := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (x/δ)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have one : y/x < 1 := by rw [div_lt_one hx]; exact hxy
  have amin : 0 < y/x := by positivity
  have hm : ∃ m : ℕ, x/δ < (m:ℝ) ∧ (↑⌊y/x*m⌋ : ℝ) < y/x*m := by
    by_cases h0 : (↑⌊y/x*n⌋ : ℝ) < y/x*n
    · exact ⟨n,hn,h0⟩
    have he : (↑⌊y/x*n⌋ : ℝ) = y/x*n := le_antisymm (Int.floor_le _) (le_of_not_gt h0)
    refine ⟨n+1,?_,?_⟩
    · push_cast; linarith
    push_cast
    have hk : ⌊y/x*((n:ℝ)+1)⌋ = ⌊y/x*n⌋ := by
      rw [Int.floor_eq_iff,he]
      constructor <;> linarith
    rw [hk,he]
    linarith
  obtain ⟨m,h1,h2⟩ := hm
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) h1
  refine ⟨x/m,m,⌊y/x*m⌋,by positivity,?_,?_,?_,?_⟩
  · rw [div_lt_iff₀ hm']
    rw [div_lt_iff₀ hd] at h1
    linarith
  · push_cast; field_simp
  · rw [show y/(x/m) = y/x*m by field_simp]
    exact h2
  · rw [show y/(x/m) = y/x*m by field_simp]
    exact Int.lt_floor_add_one _

def left (k l : ℤ) : Fin 2 → ℤ := ![k-1,l]
def right (k l : ℤ) : Fin 2 → ℤ := ![k,l]

theorem separate (k l : ℤ) : right k l ≠ left k l := by
  intro he
  have := congrFun he 0
  simp [left,right] at this
  omega

theorem cellsNear {x : ℕ → P} {p : P} (ht : Tendsto x atTop (𝓝 p))
    {e : ℝ} (he : 0 < e) {k l : ℤ} (hk : p 0/e = k)
    (hl : (l:ℝ) < p 1/e) (hu : p 1/e < (l:ℝ)+1) :
    ∀ᶠ j in atTop, (p 0 ≤ x j 0 → gridCell e (x j) = right k l) ∧
      (x j 0 < p 0 → gridCell e (x j) = left k l) := by
  have hc (i : Fin 2) : Tendsto (fun j => x j i/e) atTop (𝓝 (p i/e)) :=
    ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp ht).div_const _
  filter_upwards [(hc 0).eventually (lt_mem_nhds (show (k:ℝ)-1 < p 0/e by linarith)),
    (hc 0).eventually (gt_mem_nhds (show p 0/e < (k:ℝ)+1 by linarith)),
    (hc 1).eventually (lt_mem_nhds hl), (hc 1).eventually (gt_mem_nhds hu)]
      with j h1 h2 h3 h4
  have hs : ⌊x j 1/e⌋ = l := Int.floor_eq_iff.mpr ⟨h3.le,h4⟩
  constructor
  · intro ht'
    have h0 := div_le_div_of_nonneg_right ht' he.le
    funext i; fin_cases i
    · change ⌊x j 0/e⌋ = k
      exact Int.floor_eq_iff.mpr ⟨hk ▸ h0,h2⟩
    · exact hs
  · intro ht'
    have h0 := div_lt_div_of_pos_right ht' he
    funext i; fin_cases i
    · change ⌊x j 0/e⌋ = k-1
      rw [Int.floor_eq_iff]; push_cast
      constructor <;> linarith
    · exact hs
theorem firstMiss {p y : P} {e : ℝ} (he : 0 < e)
    {k l : ℤ} (hk : p 0/e = k) (hmiss : e < |y 0 - p 0|) :
    gridCell e y ≠ right k l ∧ gridCell e y ≠ left k l := by
  have h0 : p 0 = k*e := (div_eq_iff he.ne').mp hk
  rw [lt_abs] at hmiss
  have hf : ⌊y 0/e⌋ ≠ k ∧ ⌊y 0/e⌋ ≠ k-1 := by
    simp only [Ne,Int.floor_eq_iff, le_div_iff₀ he, div_lt_iff₀ he]
    push_cast
    constructor <;> intro h <;> rcases hmiss with hh|hh <;> linarith
  exact ⟨fun h => hf.1 (congrFun h 0),fun h => hf.2 (congrFun h 0)⟩
end
end Spiral
end

/-! ## Excess -/
section
open Filter
namespace Spiral
variable {α X : Type} [DecidableEq α] {T : X → X} {h : X → ℤ}

theorem riseSucc (T : X → X) (h : X → ℤ) (x : X) (m : ℕ) :
    rise T h x (m+1) = rise T h x m + h (T^[m] x) := by
  induction m generalizing x with
  | zero => simp [rise]
  | succ m ih =>
    simp only [rise, Function.iterate_succ_apply]
    specialize ih (T x)
    rw [rise] at ih
    omega

theorem frequentBig {S : ℕ → ℤ} (hu : ∀ b, ∃ m, b < S m) (b : ℤ) :
    ∃ᶠ m in atTop, b < S m := by
  by_contra hh
  have hl : ∀ᶠ m in atTop, S m ≤ b := by simpa using not_frequently.mp hh
  obtain ⟨k,hk⟩ := eventually_atTop.mp hl
  obtain ⟨w,hw⟩ := ((Finset.range k).finite_toSet.image S).bddAbove
  obtain ⟨m,hm⟩ := hu (max b w)
  by_cases hi : k ≤ m
  · specialize hk m; omega
  · have hm' : S m ≤ w := hw ⟨m,Finset.mem_range.mpr (by omega),rfl⟩
    omega

/-- Eventual agreement suffices. All early visits give a fixed additive offset. -/
theorem voteDrift {x : X} {z : ℕ → α} {a : α} {d : ℤ}
    (unb : ∀ b, ∃ m, b < d*rise T h x m)
    (coincide : ∀ᶠ j in atTop, d*h (T^[j] x) = if z j = a then 1 else -1) :
    ∃ᶠ m in atTop, m ≤ 2*votes z a m := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp coincide
  let C := 2*(votes z a k:ℤ) - k - d*rise T h x k
  have id : ∀ m ≥ k, 2*(votes z a m:ℤ) - m = d*rise T h x m+C := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => unfold C; omega
    | succ m hm ih =>
      specialize hk m hm
      rw [riseSucc,mul_add,hk,voteStep]
      split <;> simp <;> omega
  apply ((frequentBig unb (-C)).and_eventually (eventually_ge_atTop k)).mono
  rintro m ⟨hl,hm⟩
  specialize id m hm
  omega

theorem voteBroken {x : X} {z : ℕ → α} {a b : α}
    (hne : a ≠ b) (ha : z 0 ≠ a) (hb : z 0 ≠ b)
    (unb : ∀ u : ℤ, (∃ m, u < rise T h x m) ∧ (∃ m, rise T h x m < -u))
    (agree : ∀ᶠ j in atTop, (z j = a ∧ h (T^[j] x) = 1) ∨
        (z j = b ∧ h (T^[j] x) = -1)) :
    (∃ᶠ m in atTop, m ≤ 2*votes z a m) ∧
    (∃ᶠ m in atTop, m ≤ 2*votes z b m) ∧
    ¬ ∀ᶠ m in atTop, ∃ d, m ≤ 2*votes z d m := by
  have wa := voteDrift (d:=1) (x:=x) (T:=T) (h:=h) (a:=a) (z:=z)
    (fun u => by simpa only [one_mul] using (unb u).1) (by
      filter_upwards [agree] with i hi; split <;> grind)
  have wb := voteDrift (d:=-1) (x:=x) (T:=T) (h:=h) (a:=b) (z:=z)
    (fun u => by
      obtain ⟨m,hm⟩ := (unb u).2
      exact ⟨m,by omega⟩) (by
      filter_upwards [agree] with i hi; split <;> grind)
  exact ⟨wa,wb,noLeader hne ha hb (agree.mono fun _ h' => h'.imp And.left And.left) wa wb⟩
end Spiral
end

/-! ## Obstruction -/
section
open Filter MeasureTheory PhysicsCommons.KaplanYorke
open scoped Topology
namespace Spiral
noncomputable section
variable {B : Set P}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def good (a u : Rad) :=
  ∀ b : ℤ, (∃ n, b < rise (a + ·) color u n) ∧
          (∃ n, rise (a + ·) color u n < -b)

def observes (f : C2SelfMap B) (p : P) (a u : Rad) (x : P) :=
  let w := fun j : ℕ => f.toFun^[j+1] x
  Tendsto w atTop (𝓝 p) ∧ w 0 0 ≠ p 0 ∧
    ∀ᶠ j in atTop,
      (p 0 ≤ w j 0 ∧ color ((a + ·)^[j] u) = 1) ∨
      (w j 0 < p 0 ∧ color ((a + ·)^[j] u) = -1)

theorem unstable {f : C2SelfMap B} {p x : P} {a u : Rad}
    (hp : 0 < p 1) (hx : p 1 < p 0) (hu : good a u) (ho : observes f p a u x)
    (N : ℝ → ℕ) :
    ¬∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ M in atTop,
          gridCoverCount f x ε (1/2) M = N ε := by
  intro he
  obtain ⟨δ,hd,hl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  let w := fun j : ℕ => f.toFun^[j+1] x
  obtain ⟨ht,hm,ho'⟩ := ho
  have hp' : 0 < |w 0 0 - p 0| := abs_pos.mpr (sub_ne_zero.mpr hm)
  obtain ⟨e,k,l,h0,hs,hk,hl',hu'⟩ := unaligned hp hx (min δ |w 0 0 - p 0|) (lt_min hd hp')
  obtain ⟨hr,hleft⟩ := firstMiss (l:=l) h0 hk (lt_min_iff.mp hs).2
  have hag : ∀ᶠ j in atTop, (visit f x e j = right k l ∧ color ((a + ·)^[j] u) = 1) ∨
       (visit f x e j = left k l ∧ color ((a + ·)^[j] u) = -1) := by
    filter_upwards [ho',cellsNear ht h0 hk hl' hu'] with j hj hg
    exact hj.imp (fun h => ⟨hg.1 h.1,h.2⟩) (fun h => ⟨hg.2 h.1,h.2⟩)
  obtain ⟨wa,wb,_⟩ := voteBroken (separate k l) hr hleft hu hag
  exact countUnstable (separate k l) hr hleft (hag.mono fun _ h => h.imp And.left And.left)
    wa wb (N e) (hl ⟨h0,(lt_min_iff.mp hs).1⟩)

/-- A positive-volume family of observations, formulated by testing against
arbitrary full-measure sets. This does not assume typicality of a fixed orbit. -/
def visible (f : C2SelfMap B) (p : P) (a : Rad) :=
  ∀ (Q : P → Prop) (R : Rad → Prop),
    (∀ᵐ x ∂volume.restrict B, Q x) → (∀ᵐ u, R u) →
      ∃ x u, Q x ∧ R u ∧ observes f p a u x

theorem noDimension {f : C2SelfMap B} {p : P} {a : Rad}
    (hp : 0 < p 1) (hx : p 1 < p 0) (ha : addOrderOf a = 0)
    (hv : visible f p a) (d : ℝ) : ¬ HasProbabilisticDimension f d := by
  intro h
  have hm := h (1/2) (by constructor <;> norm_num)
  obtain ⟨x,u,⟨N,hN,_⟩,hu,ho⟩ := hv _ (good a) hm (bothDrifts a ha)
  exact unstable hp hx hu ho N hN

theorem exceptional {f : C2SelfMap B} {p : P} {a : Rad}
    (hp : 0 < p 1) (hx : p 1 < p 0) (ha : addOrderOf a = 0)
    (hv : visible f p a)
    (hm : Set.MapsTo f.toFun B (interior B))
    (hw : IsStrongAttractor f {p}) (rates : Fin 2 → ℝ)
    (hr : HasLyapunovNumbers f rates) :
    f ∈ exceptionalMaps B :=
  ⟨hm,{p},rates,hw,hr,noDimension hp hx ha hv _⟩
end
end Spiral
end

/-! ## Lyapunov -/
section
open Filter MeasureTheory PhysicsCommons.KaplanYorke
open scoped Topology RealInnerProductSpace
namespace Spiral
variable {B : Set P}
theorem topLimit {f : C2SelfMap B} {p : P} (hB : MeasurableSet B) (hp : p ∈ B)
    (ht : ∀ x ∈ B, Tendsto (fun n : ℕ => f.toFun^[n] x) atTop (𝓝 p)) :
    IsStrongAttractor f {p} := by
  refine ⟨Set.singleton_subset_iff.mpr hp, ?_⟩
  filter_upwards [ae_restrict_mem hB] with x hx
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt,Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨g,hg,hg'⟩ := h.tendsto_subseq
    exact tendsto_nhds_unique hg' ((ht x hx).comp hg.tendsto_atTop)
  · rintro rfl
    exact (ht x hx).mapClusterPt

theorem singularVector (T : P →ₗ[ℝ] P) (i : Fin 2) :
    ∃ v : P, 0 < ‖v‖ ∧ ‖T v‖ = (T.singularValues i.val : ℝ)*‖v‖ := by
  have hi : i.val < Module.finrank ℝ P := by
    rw [finrank_euclideanSpace,Fintype.card_fin]
    exact i.isLt
  obtain ⟨v,hv⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hi).exists_hasEigenvector
  refine ⟨v,norm_pos_iff.mpr hv.2,?_⟩
  have he := hv.apply_eq_smul
  have h1 := congrArg (fun w => ⟪w,v⟫) he
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq,
    real_inner_smul_left] at h1
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (T.singularValues_nonneg i.val) (norm_nonneg v))).mp
  rw [mul_pow]
  exact h1

theorem rootLimit {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Tendsto (fun m : ℕ => Real.rpow (c*r^(m+1)) (1/((m:ℝ)+1))) atTop (𝓝 r) := by
  have ht := ((Real.continuousAt_const_rpow (a:=c) (b:=0) hc.ne').tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).mul_const r
  rw [Real.rpow_zero,one_mul] at ht
  refine ht.congr' (Eventually.of_forall fun m => ?_)
  change c^(1/((m:ℝ)+1)) * r = (c*r^(m+1)) ^ (1/((m:ℝ)+1))
  rw [Real.mul_rpow hc.le (by positivity)]
  congr 1
  have h0 := Real.pow_rpow_inv_natCast (n:=m+1) hr.le (by omega)
  push_cast at h0
  rw [one_div]
  exact h0.symm

def boundedDistortion (f : C2SelfMap B) (r : ℝ) : Prop :=
  ∀ x ∈ B, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ v : P,
    c*r^(m+1)*‖v‖ ≤ ‖fderiv ℝ (f.toFun^[m+1]) x v‖ ∧
      ‖fderiv ℝ (f.toFun^[m+1]) x v‖ ≤ C*r^(m+1)*‖v‖

theorem spectrum {f : C2SelfMap B} {r : ℝ} (hr : 0 < r) (hB : MeasurableSet B)
    (h : boundedDistortion f r) :
    HasLyapunovNumbers f (fun _ => r) := by
  refine ⟨fun _ _ _ => le_rfl,fun _ => hr.le,?_⟩
  filter_upwards [ae_restrict_mem hB] with x hx i
  obtain ⟨c,C,hc,hC,hv⟩ := h x hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (rootLimit hr hc) (rootLimit hr hC)
  · filter_upwards [hv] with m hm
    let T := (fderiv ℝ (f.toFun^[m+1]) x).toLinearMap
    obtain ⟨v,hp,he⟩ := singularVector T i
    exact Real.rpow_le_rpow (by positivity)
      (le_of_mul_le_mul_right ((hm v).1.trans_eq he) hp) (by positivity)
  · filter_upwards [hv] with m hm
    let T := (fderiv ℝ (f.toFun^[m+1]) x).toLinearMap
    obtain ⟨v,hp,he⟩ := singularVector T i
    exact Real.rpow_le_rpow (T.singularValues_nonneg i.val)
      (le_of_mul_le_mul_right (he.symm.trans_le (hm v).2) hp) (by positivity)
end Spiral
end

/-! ## Pull -/
section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace Spiral
noncomputable section

theorem pullNull {B : Set P} {w : P → ℂ} {K : ℝ≥0}
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (w x) (w y))
    {S : Set ℂ} (hs : volume S = 0) : volume (w ⁻¹' S ∩ B) = 0 := by
  classical
  let g := Function.invFunOn w B
  have hi : InjOn w B := by
    intro x hx y hy he
    have := h x hx y hy
    simpa [he] using this
  have inv : LeftInvOn g w B := hi.leftInvOn_invFunOn
  have hg : LipschitzOnWith K g (w '' B ∩ S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩ _ ⟨⟨y,hy,rfl⟩,_⟩
    rw [inv hx,inv hy]
    exact h x hx y hy
  have h1 : (Measure.hausdorffMeasure (Module.finrank ℝ ℂ)).AbsolutelyContinuous
      (volume : Measure ℂ) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h2 : (volume : Measure P).AbsolutelyContinuous
      (Measure.hausdorffMeasure (Module.finrank ℝ P)) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  rw [Complex.finrank_real_complex] at h1
  rw [finrank_euclideanSpace,Fintype.card_fin] at h2
  apply h2
  refine measure_mono_null (t:=g '' (w '' B ∩ S)) ?_ ?_
  · rintro x ⟨hx,hb⟩
    exact ⟨w x,⟨⟨x,hb,rfl⟩,hx⟩,inv hb⟩
  · have u := hg.hausdorffMeasure_image_le (d:=((2:ℕ):ℝ)) (by positivity)
    rw [h1 (measure_mono_null inter_subset_right hs),mul_zero] at u
    exact nonpos_iff_eq_zero.mp u

theorem polarNull {S : Set ℝ} (hs : volume S = 0) :
    volume (Complex.arg ⁻¹' S) = 0 := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  let T := (univ : Set ℝ) ×ˢ S
  have ht : volume T = 0 := by
    change (volume.prod volume) _ = _
    rw [Measure.prod_prod, hs, mul_zero]
  have hf : Differentiable ℝ F := by unfold F; fun_prop
  have hz : volume (F '' T) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf.differentiableOn ht
  have hc := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_null hz
  apply measure_mono_null _ hc
  intro z h
  refine ⟨(‖z‖,z.arg), ⟨mem_univ _,h⟩, ?_⟩
  change (‖z‖ * Real.cos z.arg, ‖z‖ * Real.sin z.arg) = (z.re,z.im)
  apply Prod.ext
  · simp
  · simp

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem phasePull {w : P → ℂ} {B : Set P} {K : ℝ≥0}
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (w x) (w y)) (hB : MeasurableSet B)
    {R : Rad → Prop} (hr : ∀ᵐ u, R u) :
    ∀ᵐ x ∂volume.restrict B, R ((w x).arg : Rad) := by
  have h' := (AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)).quasiMeasurePreserving.ae hr
  rw [show -Real.pi+2*Real.pi = Real.pi by ring] at h'
  rw [ae_iff,Measure.restrict_apply' measurableSet_Ioc] at h'
  have hz := pullNull h (polarNull h')
  rw [ae_iff,Measure.restrict_apply' hB]
  apply measure_mono_null _ hz
  intro x hx
  exact ⟨⟨hx.1,Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩,hx.2⟩

end
end Spiral
end

/-! ## Thin -/
section
open Filter MeasureTheory Set Real
open scoped ENNReal Topology
namespace Spiral
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem lineBound {x b : ℝ} (hx : x ∈ Ioc (-π) π) (h : |sin x| ≤ b) :
    x ∈ Icc (-(π*b/2)) (π*b/2) ∪
      Icc (π-π*b/2) π ∪ Icc (-π) (-π+π*b/2) := by
  have h1 : |x| ≤ π := abs_le.mpr ⟨hx.1.le,hx.2⟩
  rw [abs_sin_eq_sin_abs_of_abs_le_pi h1] at h
  by_cases hs : |x| ≤ π/2
  · have hh := (mul_le_sin (abs_nonneg x) hs).trans h
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hh
    exact Or.inl (Or.inl (abs_le.mp (by linarith : |x| ≤ π*b/2)))
  · have hh := mul_le_sin (sub_nonneg.mpr h1) (show π-|x| ≤ π/2 by linarith)
    rw [sin_pi_sub,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hh
    replace hh := hh.trans (mul_le_mul_of_nonneg_right h pi_pos.le)
    rcases le_total 0 x with hp|hp
    · rw [abs_of_nonneg hp] at hh
      exact Or.inl (Or.inr ⟨by linarith,hx.2⟩)
    · rw [abs_of_nonpos hp] at hh
      exact Or.inr ⟨hx.1.le,by linarith⟩

def thin (b : ℝ) : Set Rad := {x | |Angle.sin x| ≤ b}
theorem thinMeas (b : ℝ) : MeasurableSet (thin b) :=
  (isClosed_le (show Continuous (fun t : Rad => Angle.sin t) from
     Angle.continuous_sin).abs continuous_const).measurableSet

theorem thinVolume (b : ℝ) (hb : 0 ≤ b) : volume (thin b) ≤ ENNReal.ofReal (2*π*b) := by
  have hm := (AddCircle.measurePreserving_mk (2*π) (-π)).measure_preimage
    (thinMeas b).nullMeasurableSet
  rw [← hm,Measure.restrict_apply' measurableSet_Ioc,show -π+2*π=π by ring]
  have hs := measure_mono (μ:=volume)
    (show QuotientAddGroup.mk ⁻¹' (thin b) ∩ Ioc (-π) π ⊆
      Icc (-(π*b/2)) (π*b/2) ∪ Icc (π-π*b/2) π ∪ Icc (-π) (-π+π*b/2) from by
      rintro x ⟨hx,hy⟩
      apply lineBound hy
      change |Angle.sin (x : Angle)| ≤ b at hx
      rwa [Angle.sin_coe] at hx)
  refine hs.trans ((measure_union_le _ _).trans ?_)
  refine le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_add (by linarith [mul_nonneg pi_pos.le hb]) (by linarith [mul_nonneg pi_pos.le hb]),
      ← ENNReal.ofReal_add (by linarith [mul_nonneg pi_pos.le hb]) (by linarith [mul_nonneg pi_pos.le hb])]
  apply le_of_eq
  congr 1
  ring

theorem angleAway (a : Rad) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᵐ u : Rad, ∀ᶠ n : ℕ in atTop, r^n < |Angle.sin ((a + ·)^[n] u)| := by
  let E : ℕ → Set Rad := fun n => (a + ·)^[n] ⁻¹' thin (r^n)
  have h : ∑' n, volume (E n) ≠ ∞ := by
    have hs := ((summable_geometric_of_lt_one hr.le hr').mul_left (2*π)).tsum_ofReal_lt_top
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hs).ne
    intro n
    unfold E
    rw [((measurePreserving_add_left volume a).iterate n).measure_preimage
      (thinMeas _).nullMeasurableSet]
    exact thinVolume _ (by positivity)
  filter_upwards [ae_eventually_notMem h] with u hu
  filter_upwards [hu] with n hn
  exact lt_of_not_ge hn
end Spiral
end

/-! ## Shadow -/
section
open MeasureTheory Filter Set Real
open scoped Topology NNReal
namespace Spiral
noncomputable section
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
def phase (z : ℂ) : Rad := (z.arg : Rad)
theorem arg_step {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    phase (z*w) = phase z + phase w := Complex.arg_mul_coe_angle hz hw

theorem arg_iterate {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (n : ℕ) :
    phase (z^n*w) = (phase z + ·)^[n] (phase w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,arg_step hz (mul_ne_zero (pow_ne_zero n hz) hw),ih,
      Function.iterate_succ_apply']

theorem im_formula (y : ℂ) : ‖y‖ * Angle.sin (phase y) = y.im := by
  change ‖y‖ * Angle.sin (y.arg : Angle) = _
  rw [Angle.sin_coe]
  simp

theorem sign_preserved {z w v : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (m : ℕ)
    (he : ‖v-w‖ < ‖w‖ * |Angle.sin ((phase z + ·)^[m] (phase w))|) :
    (0 ≤ (z^m*v).im ∧ color ((phase z + ·)^[m] (phase w)) = 1) ∨
    ((z^m*v).im < 0 ∧ color ((phase z + ·)^[m] (phase w)) = -1) := by
  rw [← arg_iterate hz hw] at he ⊢
  have h : |(z^m*v).im - (z^m*w).im| < |(z^m*w).im| := by
    rw [← Complex.sub_im, ← mul_sub, ← im_formula (z^m*w),abs_mul,abs_norm,norm_mul,mul_assoc]
    refine (Complex.abs_im_le_norm _).trans_lt ?_
    rw [norm_mul]
    exact mul_lt_mul_of_pos_left he (norm_pos_iff.mpr (pow_ne_zero m hz))
  have hp := norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero m hz) hw)
  have hh := im_formula (z^m*w)
  rw [abs_lt] at h
  rcases le_or_gt 0 (z^m*w).im with h1|h1
  · rw [abs_of_nonneg h1] at h
    have ha : 0 < Angle.sin (phase (z^m*w)) :=
      pos_of_mul_pos_right (by linarith : 0 < ‖z^m*w‖ * Angle.sin (phase (z^m*w))) hp.le
    exact Or.inl ⟨by linarith,by simp [color,ha]⟩
  · rw [abs_of_neg h1] at h
    have ha : Angle.sin (phase (z^m*w)) < 0 := by
      by_contra! hn
      linarith [mul_nonneg hp.le hn]
    exact Or.inr ⟨by linarith,by simp [color,ha.ne,not_lt_of_ge ha.le]⟩

theorem beatsError {r q a C : ℝ}
    (hr : 0 < r) (hq : r < q) (ha : 0 < a)
    (u : ℕ → ℝ) (hu : ∀ᶠ n in atTop, q^n < u n) :
    ∀ᶠ n in atTop, C*r^n < a*u n := by
  have hq0 : 0 < q := lt_trans hr hq
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hq0.le)
    ((div_lt_one hq0).mpr hq)
  have hs := (ht.const_mul C).eventually (gt_mem_nhds (show C*0 < a by simpa))
  filter_upwards [hs,hu] with n hn h
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hn
  exact hn.trans (mul_lt_mul_of_pos_left h ha)
end
end Spiral
end

/-! ## Visible -/
section
open MeasureTheory Filter Set Real PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {B : Set P}

def early (f : C2SelfMap B) (p : P) : Prop :=
  ¬∀ᵐ x ∂volume.restrict B, f.toFun x 0 = p 0

theorem spiralVisible {f : C2SelfMap B} {p : P} {z : ℂ}
    (hB : MeasurableSet B) (he : early f p) (hz : z ≠ 0)
    (ht : ∀ x ∈ B, Tendsto (fun n : ℕ => f.toFun^[n] x) atTop (𝓝 p))
    {w : P → ℂ} {K : ℝ≥0} {v : ℕ → P → ℂ}
    (hi : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (w x) (w y))
    (hv : ∀ n x, (z^n*v n x).im = f.toFun^[n] x 0 - p 0)
    {r : ℝ} (hr : 0 < r) (h1 : r < 1)
    (herr : ∀ x ∈ B, ∃ C : ℝ, ∀ n : ℕ, ‖v n x - w x‖ ≤ C*r^n) :
    visible f p (phase z) := by
  intro Q R hQ hR
  obtain ⟨q,hq,hq1⟩ := exists_between h1
  have hme := measurePreserving_add_left (volume : Measure Rad) (phase z)
  have hR' := phasePull hi hB (hme.quasiMeasurePreserving.ae hR)
  have hA := phasePull hi hB (angleAway (phase z) (hr.trans hq) hq1)
  have hwn : ∀ᵐ x ∂volume.restrict B, w x ≠ 0 := by
    rw [ae_iff, Measure.restrict_apply' hB]
    refine measure_mono_null ?_ (pullNull hi (measure_singleton (0:ℂ)))
    intro x hx
    exact ⟨not_not.mp hx.1,hx.2⟩
  by_contra hb
  apply he
  filter_upwards [hQ,hR',hA,hwn,ae_restrict_mem hB] with x hx hxR hxA hxw hxB
  by_contra hm
  obtain ⟨C,hC⟩ := herr x hxB
  have hE := beatsError (C:=C) hr hq (norm_pos_iff.mpr hxw) _ hxA
  refine hb ⟨x,phase z + phase (w x),hx,hxR,?_⟩
  refine ⟨(ht x hxB).comp (tendsto_add_atTop_nat 1),hm,?_⟩
  filter_upwards [((tendsto_add_atTop_nat 1).eventually hE)] with j hj
  have hh := sign_preserved hz hxw (j+1) ((hC (j+1)).trans_lt hj)
  rw [hv,Function.iterate_succ_apply,sub_nonneg,sub_neg] at hh
  exact hh

end
end Spiral
end

/-! ## Frame -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section

abbrev Op := P →L[ℝ] P
def axis (i : Fin 2) : P := PiLp.single 2 i 1
def halfTr (A : Op) := (A (axis 0) 0 + A (axis 1) 1)/2
def skewD (A : Op) := (A (axis 0) 0 - A (axis 1) 1)/2
def beta (A : Op) := A (axis 1) 0
def gamma (A : Op) := A (axis 0) 1
def height (A : Op) := Real.sqrt (-(skewD A ^ 2 + beta A * gamma A))
def eig (A : Op) : ℂ := ⟨halfTr A,height A⟩
def frame (A : Op) (v : P) : ℂ :=
  ⟨(skewD A * v 0 + beta A * v 1)/height A, v 0⟩
def elliptic (A : Op) :=
  3/10 < height A ∧ height A < 4/10 ∧ 3/10 < beta A ∧ beta A < 4/10 ∧ |skewD A| < 1/10

theorem expand (v : P) : v = v 0 • axis 0 + v 1 • axis 1 := by
  ext i
  fin_cases i <;> simp [axis]
theorem coordBound (v : P) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
theorem planeBound (v : P) : ‖v‖ ≤ |v 0| + |v 1| := by
  calc
    ‖v‖ = ‖v 0 • axis 0 + v 1 • axis 1‖ := congrArg _ (expand v)
    _ ≤ _ := (norm_add_le _ _).trans (by simp [norm_smul,axis])
theorem frameSub (A : Op) (u v : P) : frame A (u-v) = frame A u - frame A v := by
  apply Complex.ext <;> simp [frame]; ring
variable {A : Op}
theorem eigLarge (ha : elliptic A) : 3/10 < ‖eig A‖ :=
  ha.1.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm (eig A)))
theorem eigNe (ha : elliptic A) : eig A ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) (eigLarge ha))
theorem frameBound (ha : elliptic A) (v : P) :
    ‖frame A v‖ ≤ 3*‖v‖ ∧ ‖v‖ ≤ 3*‖frame A v‖ := by
  obtain ⟨hu,hu',hb,hb',hd⟩ := ha
  have h0 := coordBound v 0
  have h1 := coordBound v 1
  have hp : 0 < height A := by linarith
  have hp' : 0 < beta A := by linarith
  have ht := mul_le_mul hd.le h0 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ht
  constructor
  · have hs := mul_le_mul hb'.le h1 (abs_nonneg _) (by norm_num)
    rw [← abs_of_pos hp',← abs_mul] at hs
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(_ + _)/height A| + |v 0| ≤ _
    rw [abs_div,abs_of_pos hp,← le_sub_iff_add_le,div_le_iff₀ hp]
    apply (abs_add_le _ _).trans
    nlinarith [norm_nonneg v]
  · have hi : |v 0| ≤ ‖frame A v‖ := Complex.abs_im_le_norm (frame A v)
    have hr := Complex.abs_re_le_norm (frame A v)
    change |(_ + _)/height A| ≤ _ at hr
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hr
    have ht' := mul_le_mul hd.le hi (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at ht'
    have hg := abs_sub (skewD A * v 0 + beta A * v 1) (skewD A * v 0)
    rw [add_sub_cancel_left,abs_mul (beta A),abs_of_pos hp'] at hg
    apply (planeBound v).trans
    nlinarith [norm_nonneg (frame A v),abs_nonneg (v 1)]

theorem linearize (ha : elliptic A) (v : P) :
    frame A (A v) = eig A * frame A v := by
  have hp : 0 < height A := lt_trans (by norm_num) ha.1
  have hs : height A ^ 2 = -(skewD A ^ 2 + beta A * gamma A) :=
    Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  have he := congrArg A (expand v)
  rw [map_add,map_smul,map_smul] at he
  have he0 : A v 0 = (halfTr A + skewD A)*v 0 + beta A*v 1 := by
    rw [he]; simp [halfTr,skewD,beta]; ring
  have he1 : A v 1 = gamma A*v 0 + (halfTr A - skewD A)*v 1 := by
    rw [he]; simp [halfTr,skewD,gamma]; ring
  apply Complex.ext
  · simp only [frame,eig,Complex.mul_re,he0,he1]
    field_simp
    linear_combination v 0 * hs
  · simp only [frame,eig,Complex.mul_im,he0]
    field_simp
    ring

end
end Spiral
end

/-! ## Disk -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section

def origin : P := 2 • axis 0 + axis 1
def disk := Metric.closedBall origin (1/4)
theorem convexD : Convex ℝ disk := convex_closedBall _ _
theorem centerMem : origin ∈ disk := Metric.mem_closedBall_self (by norm_num)
theorem compactD : IsCompact disk := isCompact_closedBall _ _
theorem rangeD {p : P} (hp : p ∈ disk) : 0 < p 1 ∧ p 1 < p 0 := by
  rw [disk,Metric.mem_closedBall,dist_eq_norm] at hp
  have h0 := abs_le.mp ((coordBound (p-origin) 0).trans hp)
  have h1 := abs_le.mp ((coordBound (p-origin) 1).trans hp)
  norm_num [origin,axis] at h0 h1
  constructor <;> linarith

def family (f : C2SelfMap disk) :=
  MapsTo f.toFun disk (interior disk) ∧
  (∀ x ∈ disk, ‖fderiv ℝ f.toFun x‖ < 1/2 ∧ elliptic (fderiv ℝ f.toFun x)) ∧
  ∀ x ∈ disk, ‖iteratedFDeriv ℝ 2 f.toFun x‖ < 1/1000

variable {f : C2SelfMap disk} {p x y : P}
theorem smoothD (f : C2SelfMap disk) (hx : x ∈ disk) :
    DifferentiableAt ℝ f.toFun x := (f.smoothAt x hx).differentiableAt (by norm_num)
theorem shrink (hf : family f) (hx : x ∈ disk) (hy : y ∈ disk) :
    ‖f.toFun x - f.toFun y‖ ≤ 1/2 * ‖x - y‖ :=
  convexD.norm_image_sub_le_of_norm_fderiv_le (fun _ h => smoothD f h)
    (fun z h => (hf.2.1 z h).1.le) hy hx

theorem fixedD (hf : family f) : ∃ p ∈ disk, Function.IsFixedPt f.toFun p := by
  have hc : ContractingWith (1/2 : ℝ≥0) (f.selfMap.restrict _ _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (f.toFun u) (f.toFun v) ≤ _ * dist (u:P) (v:P)
    simpa [dist_eq_norm] using shrink hf u.property v.property
  obtain ⟨z,hz,hz',_⟩ := ContractingWith.exists_fixedPoint' compactD.isClosed.isComplete
    f.selfMap hc centerMem (edist_ne_top _ _)
  exact ⟨z,hz,hz'⟩

theorem earlyD (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p) :
    early f p := by
  intro he
  let pr : P →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he' : (pr ∘ f.toFun) =ᵐ[volume.restrict disk] (fun _ => p 0) := he
  have heq := Measure.eqOn_of_ae_eq he'
    (pr.continuous.comp_continuousOn (fun z hz => (f.smoothAt z hz).continuousAt.continuousWithinAt))
    continuousOn_const (by simp [disk, interior_closedBall,closure_ball])
  have hi : p ∈ interior disk := hfix ▸ hf.1 hp
  have hg := (pr.hasFDerivAt.comp p (smoothD f hp).hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fun _ => p 0) (heq.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hi))
  have he0 := hg.unique (hasFDerivAt_const (p 0) p (𝕜:=ℝ))
  have hzero : beta (fderiv ℝ f.toFun p) = 0 :=
    DFunLike.congr_fun he0 (axis 1)
  have hl := (hf.2.1 p hp).2.2.2.1
  linarith

theorem dMove (hf : family f) (hp : p ∈ disk) (hx : x ∈ disk) :
    ‖fderiv ℝ f.toFun x - fderiv ℝ f.toFun p‖ ≤ 1/1000 * ‖x-p‖ := by
  refine convexD.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (fun z hz =>
    ((f.smoothAt z hz).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
    (fun z hz => ?_) hp hx
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact (hf.2.2 z hz).le

end
end Spiral
end

/-! ## Orbits -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section
variable {f : C2SelfMap disk} {p x y : P}

theorem orbitDiff (hf : family f) (hx : x ∈ disk) (hy : y ∈ disk) (n : ℕ) :
    ‖f.toFun^[n] x - f.toFun^[n] y‖ ≤ (1/2)^n*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (shrink hf (f.selfMap.iterate n hx) (f.selfMap.iterate n hy)).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem orbitNear (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p)
    (hx : x ∈ disk) (n : ℕ) : ‖f.toFun^[n] x - p‖ ≤ (1/2)^n := by
  have h := orbitDiff hf hx hp n
  rw [(hfix.iterate n).eq] at h
  apply h.trans
  apply mul_le_of_le_one_right (by positivity)
  rw [← dist_eq_norm]
  exact (dist_triangle_right x p origin).trans (by
    have h1 := Metric.mem_closedBall.mp hx
    have h2 := Metric.mem_closedBall.mp hp
    linarith)

theorem orbitLimit (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p)
    (hx : x ∈ disk) : Tendsto (fun n : ℕ => f.toFun^[n] x) atTop (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (orbitNear hf hp hfix hx)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem residual (hf : family f) (hp : p ∈ disk) (hx : x ∈ disk) (hy : y ∈ disk)
    {r : ℝ} (hxr : ‖x-p‖ ≤ r) (hyr : ‖y-p‖ ≤ r) :
    ‖(f.toFun x - f.toFun y) - fderiv ℝ f.toFun p (x-y)‖ ≤ (1/1000*r)*‖x-y‖ := by
  let A := fderiv ℝ f.toFun p
  have hcv := convexD.inter (convex_closedBall p r)
  have hd : ∀ z ∈ disk ∩ Metric.closedBall p r, DifferentiableAt ℝ (f.toFun - ⇑A) z :=
    fun _ hz => (smoothD f hz.1).sub A.differentiableAt
  have hb : ∀ z ∈ disk ∩ Metric.closedBall p r, ‖fderiv ℝ (f.toFun - ⇑A) z‖ ≤ 1/1000*r := by
    rintro z ⟨hz,hr⟩
    rw [fderiv_sub (smoothD f hz) A.differentiableAt,A.fderiv]
    exact (dMove hf hp hz).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hr) (by norm_num))
  have h := hcv.norm_image_sub_le_of_norm_fderiv_le hd hb
    ⟨hy,by simpa only [Metric.mem_closedBall,dist_eq_norm] using hyr⟩
    ⟨hx,by simpa only [Metric.mem_closedBall,dist_eq_norm] using hxr⟩
  simpa only [Pi.sub_apply,A,map_sub,sub_sub_sub_comm (f.toFun x) (fderiv ℝ f.toFun p x)] using h

theorem smoothIter (f : C2SelfMap disk) (hx : x ∈ disk) (n : ℕ) :
    DifferentiableAt ℝ (f.toFun^[n]) x := by
  induction n with
  | zero => exact differentiableAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (smoothD f (f.selfMap.iterate n hx)).comp x ih

theorem diffNext (f : C2SelfMap disk) (hx : x ∈ disk) (n : ℕ) (v : P) :
    fderiv ℝ (f.toFun^[n+1]) x v =
    fderiv ℝ f.toFun (f.toFun^[n] x) (fderiv ℝ (f.toFun^[n]) x v) := by
  rw [Function.iterate_succ',fderiv_comp x (smoothD f (f.selfMap.iterate n hx))
    (smoothIter f hx n)]
  rfl

theorem diffBound (hf : family f) (hx : x ∈ disk) (v : P) (n : ℕ) :
    ‖fderiv ℝ (f.toFun^[n]) x v‖ ≤ (1/2)^n*‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [diffNext f hx,pow_succ',mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hf.2.1 _ (f.selfMap.iterate n hx)).1.le ih (norm_nonneg _) (by norm_num))

end
end Spiral
end

/-! ## Geometric -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section

def pack (A : Op) (n : ℕ) (v : P) := frame A v / eig A ^ n
theorem packSub (A : Op) (n : ℕ) (u v : P) :
    pack A n u - pack A n v = pack A n (u-v) := by
  rw [pack,pack,pack,frameSub,sub_div]
theorem stepBound {A : Op} (ha : elliptic A) {u v : P} {M : ℝ} (hm : 0 ≤ M) (n : ℕ)
    (h : ‖v - A u‖ ≤ 1/1000*(1/2)^n*((1/2)^n*M)) :
    dist (pack A n u) (pack A (n+1) v) ≤ M/64*(7/8)^n := by
  have hz := eigNe ha
  have hr := norm_pos_iff.mpr hz
  have hq := eigLarge ha
  have he : pack A n u = pack A (n+1) (A u) := by
    rw [pack,pack,linearize ha,pow_succ]
    field_simp
  rw [dist_comm,dist_eq_norm,he,packSub,pack,norm_div,norm_pow,div_le_iff₀ (by positivity)]
  apply (frameBound ha _).1.trans
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans
  calc
    _ = (3/1000*M)*((1/2:ℝ)*(1/2))^n := by rw [mul_pow]; ring
    _ ≤ (‖eig A‖/64*M)*(7/8*‖eig A‖)^n := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by linarith) hm
      · exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ = _ := by rw [mul_pow,pow_succ]; ring

def controlled (u : ℕ → ℂ) (M : ℝ) :=
  ∀ n, dist (u n) (u (n+1)) ≤ M/64*(7/8)^n

theorem controlled.limit {u : ℕ → ℂ} {M : ℝ} (h : controlled u M) :
    ∃ a, Tendsto u atTop (𝓝 a) ∧ ∀ n : ℕ, ‖u n - a‖ ≤ M/8*(7/8)^n := by
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (7/8:ℝ)<1) h)
  refine ⟨a,ha,fun n => ?_⟩
  rw [← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (7/8:ℝ)<1) h ha n).trans_eq
    (by ring)

theorem controlled.near {u : ℕ → ℂ} {M : ℝ} (h : controlled u M) (hm : 0 ≤ M)
    (n : ℕ) : ‖u n - u 0‖ ≤ M/8 := by
  have aux : dist (u 0) (u n) ≤ M/8*(1-(7/8)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply (dist_triangle _ (u n) _).trans
      apply (add_le_add ih (h n)).trans_eq
      rw [pow_succ]; ring
  rw [← dist_eq_norm,dist_comm]
  exact aux.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

end
end Spiral
end

/-! ## Rates -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section
variable {f : C2SelfMap disk} {p x y : P}

def rescale (f : C2SelfMap disk) (p : P) (n : ℕ) (x : P) :=
  pack (fderiv ℝ f.toFun p) n (f.toFun^[n] x - p)
theorem scaledDiff (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p)
    (hx : x ∈ disk) (hy : y ∈ disk) :
    controlled (fun n => rescale f p n x - rescale f p n y) ‖x-y‖ := by
  intro n
  simp only [rescale,packSub,sub_sub_sub_cancel_right]
  apply stepBound (hf.2.1 p hp).2 (norm_nonneg _) n
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact (residual hf hp (f.selfMap.iterate n hx) (f.selfMap.iterate n hy)
    (orbitNear hf hp hfix hx n) (orbitNear hf hp hfix hy n)).trans
    (mul_le_mul_of_nonneg_left (orbitDiff hf hx hy n) (by positivity))

theorem scaledOrbit (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p)
    (hx : x ∈ disk) : controlled (fun n => rescale f p n x) ‖x-p‖ := by
  have h := scaledDiff hf hp hfix hx hp
  have hz (n : ℕ) : rescale f p n p = 0 := by
    rw [rescale,(hfix.iterate n).eq]
    simp [pack,frame,Complex.ext_iff]
  simpa only [hz,sub_zero] using h

theorem scaledDerivative (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p)
    (hx : x ∈ disk) (v : P) :
    controlled (fun n => pack (fderiv ℝ f.toFun p) n (fderiv ℝ (f.toFun^[n]) x v)) ‖v‖ := by
  intro n
  apply stepBound (hf.2.1 p hp).2 (norm_nonneg _) n
  rw [diffNext f hx,← sub_apply]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul _ (diffBound hf hx v n) (norm_nonneg _) (by positivity)
  exact (dMove hf hp (f.selfMap.iterate n hx)).trans
    (mul_le_mul_of_nonneg_left (orbitNear hf hp hfix hx n) (by norm_num))

theorem uniformRates (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p) :
    boundedDistortion f ‖eig (fderiv ℝ f.toFun p)‖ := by
  intro x hx
  refine ⟨1/16,16,by norm_num,by norm_num,Eventually.of_forall fun m v => ?_⟩
  let A := fderiv ℝ f.toFun p
  let y := fderiv ℝ (f.toFun^[m+1]) x v
  have ha : elliptic A := (hf.2.1 p hp).2
  have hu : ‖pack A (m+1) y - frame A v‖ ≤ ‖v‖/8 := by
    simpa [pack,A,y] using (scaledDerivative hf hp hfix hx v).near (norm_nonneg _) (m+1)
  have hu' := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hu)
  rw [pack,norm_div,norm_pow] at hu'
  have hr := norm_pos_iff.mpr (eigNe ha)
  obtain ⟨h1,h2⟩ := frameBound ha v
  obtain ⟨h3,h4⟩ := frameBound ha y
  have hl : ‖v‖ * (3/16) ≤ ‖frame A y‖ / ‖eig A‖^(m+1) := by linarith [norm_nonneg v]
  have hh : ‖frame A y‖ / ‖eig A‖^(m+1) ≤ 4*‖v‖ := by linarith [norm_nonneg v]
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_le_iff₀ (by positivity)] at hh
  change 1/16*‖eig A‖^(m+1)*‖v‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 16*‖eig A‖^(m+1)*‖v‖
  constructor <;> nlinarith [show 0 ≤ ‖v‖*‖eig A‖^(m+1) by positivity]

end
end Spiral
end

/-! ## Witness -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section
variable {f : C2SelfMap disk} {p x y : P}

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem seen (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p) :
    visible f p (phase (eig (fderiv ℝ f.toFun p))) := by
  let A := fderiv ℝ f.toFun p
  have ha : elliptic A := (hf.2.1 p hp).2
  have hv := fun x (hx : x ∈ disk) => (scaledOrbit hf hp hfix hx).limit
  choose! w hw hwe using hv
  refine spiralVisible (v:=rescale f p) (w:=w) (K:=8) (r:=7/8)
    compactD.measurableSet (earlyD hf hp hfix) (eigNe ha)
    (fun _ hx => orbitLimit hf hp hfix hx) ?_ ?_ (by norm_num) (by norm_num)
    (fun x hx => ⟨_,hwe x hx⟩)
  · intro x hx y hy
    have h := (hw x hx).sub (hw y hy)
    have hd := scaledDiff hf hp hfix hx hy
    have hn := le_of_tendsto (h.sub_const (rescale f p 0 x - rescale f p 0 y)).norm
      (Eventually.of_forall (hd.near (norm_nonneg _)))
    have he : rescale f p 0 x - rescale f p 0 y = frame A (x-y) := by
      rw [rescale,rescale,packSub,sub_sub_sub_cancel_right]
      simp [pack,A]
    rw [he] at hn
    have h1 := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hn)
    rw [dist_eq_norm,dist_eq_norm]
    norm_num
    linarith [(frameBound ha (x-y)).2,norm_nonneg (x-y)]
  · intro n x
    change (eig A ^ n * (frame A _ / eig A ^ n)).im = _
    rw [mul_div_cancel₀ _ (pow_ne_zero n (eigNe ha))]
    rfl

theorem member (hf : family f) (hp : p ∈ disk) (hfix : Function.IsFixedPt f.toFun p)
    (hi : addOrderOf (phase (eig (fderiv ℝ f.toFun p))) = 0) : f ∈ exceptionalMaps disk := by
  have ha := (hf.2.1 p hp).2
  exact exceptional (rangeD hp).1 (rangeD hp).2 hi (seen hf hp hfix) hf.1
    (topLimit compactD.measurableSet hp (fun _ hx => orbitLimit hf hp hfix hx)) _
    (spectrum (norm_pos_iff.mpr (eigNe ha)) compactD.measurableSet (uniformRates hf hp hfix))

end
end Spiral
end

/-! ## Tilt -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section

open Real
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem irrationalShift {z : ℂ} (hz : 0 < z.im) {U : Set ℝ} (hu : U ∈ 𝓝 (0:ℝ)) :
    ∃ t ∈ U, addOrderOf (phase (z + t)) = 0 := by
  let bad := fun a : ℝ => z.im * cos a / sin a - z.re
  let angles := fun q : ℤ × ℕ => (q.1:ℝ) * (2*π) / (q.2:ℝ)
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp hu
  have hN : ¬ Metric.ball (0:ℝ) ε ⊆ Set.range (bad ∘ angles) := by
    intro hs
    exact (Metric.measure_ball_pos (volume : Measure ℝ) 0 hε).ne'
      (measure_mono_null hs ((Set.countable_range _).measure_zero volume))
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hN
  refine ⟨t,hU ht,?_⟩
  by_contra hn
  let y := z + (t : ℂ)
  let m := addOrderOf (phase y)
  have h0 : m • (y.arg : Rad) = 0 := addOrderOf_nsmul_eq_zero (phase y)
  rw [← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨k,hk⟩ := h0
  rw [zsmul_eq_mul,nsmul_eq_mul] at hk
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : angles (k,m) = y.arg := by
    change (k:ℝ)*(2*π)/(m:ℝ) = _
    rw [hk,mul_div_cancel_left₀ _ hm]
  apply ht'
  refine ⟨(k,m),?_⟩
  rw [Function.comp_apply,he]
  have hi : ‖y‖ * sin y.arg = z.im := by simp [y]
  have hr : ‖y‖ * cos y.arg = z.re + t := by simp [y]
  have hsin : sin y.arg ≠ 0 := by
    intro hs
    rw [hs,mul_zero] at hi
    exact hz.ne hi
  unfold bad
  rw [sub_eq_iff_eq_add,div_eq_iff hsin,add_comm t,← hr,← hi]
  ring

def tilt (t : ℝ) : Op := t • ContinuousLinearMap.id ℝ P
theorem eigTilt (A : Op) (t : ℝ) : eig (A + tilt t) = eig A + t := by
  have hd : skewD (A + tilt t) = skewD A := by simp [skewD,tilt,axis]
  have hb : beta (A + tilt t) = beta A := by simp [beta,tilt,axis]
  have hg : gamma (A + tilt t) = gamma A := by simp [gamma,tilt,axis]
  apply Complex.ext
  · simp [eig,halfTr,tilt,axis]; ring
  · simp [eig,height,hd,hb,hg]

end
end Spiral
end

/-! ## Neighborhood -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section

abbrev Hess := P [×2]→L[ℝ] P
abbrev Jets := C(disk,P) × C(disk,Op) × C(disk,Hess)
def zone : Set Jets :=
  {j | (∀ x, j.1 x ∈ interior disk) ∧
       (∀ x, ‖j.2.1 x‖ < 1/2 ∧ elliptic (j.2.1 x)) ∧
       (∀ x, ‖j.2.2 x‖ < 1/1000)}

theorem familyZone (f : C2SelfMap disk) : family f ↔ f.jets ∈ zone := by
  simp only [family,zone,mem_ofPred_eq,Subtype.forall,C2SelfMap.jets]
  rfl

theorem openElliptic : IsOpen {A : Op | elliptic A} := by
  have h0 (i j : Fin 2) : Continuous (fun A : Op => A (axis i) j) :=
    (EuclideanSpace.proj j).continuous.comp (continuous_id.clm_apply continuous_const)
  have hd : Continuous skewD := ((h0 0 0).sub (h0 1 1)).div_const _
  have hb : Continuous beta := h0 1 0
  have hg : Continuous gamma := h0 0 1
  have hh : Continuous height := (((hd.pow 2).add (hb.mul hg)).neg).sqrt
  exact (isOpen_lt continuous_const hh).inter ((isOpen_lt hh continuous_const).inter
    ((isOpen_lt continuous_const hb).inter ((isOpen_lt hb continuous_const).inter
    (isOpen_lt hd.abs continuous_const))))

theorem openAll {E : Type} [TopologicalSpace E] {U : Set E} (hu : IsOpen U) :
    IsOpen {g : C(disk,E) | ∀ x, g x ∈ U} := by
  let : CompactSpace disk := isCompact_iff_compactSpace.mp compactD
  simpa only [MapsTo,mem_univ,forall_const] using
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ : IsCompact (univ : Set disk)) hu)

theorem openZone : IsOpen zone := by
  have h1 : IsOpen {g : C(disk,P) | ∀ x, g x ∈ interior disk} := openAll isOpen_interior
  have h2 : IsOpen {g : C(disk,Op) | ∀ x, ‖g x‖ < 1/2 ∧ elliptic (g x)} :=
    openAll ((isOpen_lt continuous_norm continuous_const).inter openElliptic)
  have h3 : IsOpen {g : C(disk,Hess) | ∀ x, ‖g x‖ < 1/1000} :=
    openAll (isOpen_lt continuous_norm continuous_const)
  exact (h1.preimage continuous_fst).inter
    (((h2.preimage continuous_fst).inter (h3.preimage continuous_snd)).preimage continuous_snd)

theorem openFamily : IsOpen {f | family f} := by
  exact isOpen_induced_iff.mpr ⟨zone,openZone,Set.ext fun f => (familyZone f).symm⟩

end
end Spiral
end

/-! ## Perturb -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section

def aff (A : Op) (p q x : P) := q + A (x-p)
theorem affSmooth (A : Op) (p q : P) : ContDiff ℝ 2 (aff A p q) :=
  contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
theorem affDeriv (A : Op) (p q x : P) : fderiv ℝ (aff A p q) x = A := by
  have h := (A.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const p)).const_add q
  exact h.fderiv
theorem affHess (A : Op) (p q x : P) : iteratedFDeriv ℝ 2 (aff A p q) x = 0 := by
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,
    show fderiv ℝ (aff A p q) = fun _ => A from funext (affDeriv A p q)]
  simp

def direction (p : P) : Jets :=
  (⟨fun x => (x:P)-p,continuous_subtype_val.sub continuous_const⟩,
   ContinuousMap.const _ (ContinuousLinearMap.id ℝ P),0)
def shifted (f : C2SelfMap disk) (p : P) (t : ℝ) := f.toFun + aff (tilt t) p 0
theorem shiftedAt (f : C2SelfMap disk) (p x : P) (t : ℝ) :
    shifted f p t x = f.toFun x + t • (x-p) := by simp [shifted,aff,tilt]
theorem shiftedSmooth (f : C2SelfMap disk) (p : P) (t : ℝ) (x : P) (hx : x ∈ disk) :
    ContDiffAt ℝ 2 (shifted f p t) x :=
  (f.smoothAt x hx).add (affSmooth _ _ _).contDiffAt
theorem shiftedDeriv (f : C2SelfMap disk) (p : P) (t : ℝ) (x : P) (hx : x ∈ disk) :
    fderiv ℝ (shifted f p t) x = fderiv ℝ f.toFun x + tilt t := by
  rw [shifted,fderiv_add (smoothD f hx)
    ((affSmooth _ _ _).differentiable (by norm_num) _),affDeriv]
set_option synthInstance.maxHeartbeats 80000 in
theorem shiftedJets (f : C2SelfMap disk) (p : P) (t : ℝ) (h : MapsTo (shifted f p t) disk disk) :
    (C2SelfMap.mk (shifted f p t) (shiftedSmooth f p t) h).jets = f.jets + t • direction p := by
  refine Prod.ext (ContinuousMap.ext fun x => shiftedAt f p x t)
    (Prod.ext (ContinuousMap.ext fun x => shiftedDeriv f p t x x.property)
      (ContinuousMap.ext fun x => ?_))
  change iteratedFDeriv ℝ 2 (f.toFun + aff (tilt t) p 0) (x:P) =
    iteratedFDeriv ℝ 2 f.toFun (x:P) + t • (0 : Hess)
  rw [iteratedFDeriv_add_apply (f.smoothAt _ x.property) (affSmooth _ _ _).contDiffAt,affHess,
    show t • (0 : Hess) = 0 by ext w; simp]

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
theorem denseInFamily {f : C2SelfMap disk} (hf : family f) :
    f ∈ closure (exceptionalMaps disk) := by
  obtain ⟨p,hp,hfix⟩ := fixedD hf
  refine mem_closure_iff.mpr fun V hv hV => ?_
  obtain ⟨U,hu,rfl⟩ := isOpen_induced_iff.mp hv
  let path : ℝ → Jets := fun t : ℝ => f.jets + t • direction p
  have hc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : path 0 ∈ U ∩ zone := by
    have he : path 0 = f.jets := by
      refine Prod.ext (ContinuousMap.ext fun x => ?_) (Prod.ext (ContinuousMap.ext fun x => ?_)
        (ContinuousMap.ext fun x => ?_))
      · simp [path,direction]
      · ext v; simp [path,direction]
      · ext w; simp [path,direction]
    rw [he]
    exact ⟨hV,(familyZone f).mp hf⟩
  have hz : 0 < (eig (fderiv ℝ f.toFun p)).im :=
    lt_trans (by norm_num) (hf.2.1 p hp).2.1
  obtain ⟨t,⟨ht,hs⟩,hθ⟩ := irrationalShift hz (((hu.inter openZone).preimage hc).mem_nhds h0)
  have hm : MapsTo (shifted f p t) disk disk := by
    intro x hx
    rw [shiftedAt]
    exact interior_subset (hs.1 ⟨x,hx⟩)
  let g := C2SelfMap.mk (shifted f p t) (shiftedSmooth f p t) hm
  have hg : g.jets = path t := shiftedJets f p t hm
  refine ⟨g,show g.jets ∈ U from hg ▸ ht,member ((familyZone g).mpr (hg ▸ hs)) hp ?_ ?_⟩
  · change shifted f p t p = p
    simp [shiftedAt,hfix.eq]
  · change addOrderOf (phase (eig (fderiv ℝ (shifted f p t) p))) = 0
    rw [shiftedDeriv f p t p hp,eigTilt]
    exact hθ

end
end Spiral
end

/-! ## Refutation -/
section
open MeasureTheory Filter Set PhysicsCommons.KaplanYorke
open scoped Topology NNReal
namespace Spiral
noncomputable section

def turn : Op := (1/3:ℝ) •
  ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).smulRight (axis 0) -
   (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).smulRight (axis 1))
theorem turnApply (v : P) : turn v 0 = v 1 / 3 ∧ turn v 1 = -v 0 / 3 := by
  simp [turn,axis,EuclideanSpace.proj]; constructor <;> ring

theorem turnSmall : ‖turn‖ ≤ 1/3 := by
  refine turn.opNorm_le_bound (by norm_num) fun v => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two,Fin.sum_univ_two,(turnApply v).1,(turnApply v).2]
  simp only [Real.norm_eq_abs,sq_abs]
  exact le_of_eq (by ring)

theorem turnElliptic : elliptic turn := by
  have hb : beta turn = 1/3 := by rw [beta,(turnApply _).1]; simp [axis]
  have hg : gamma turn = -1/3 := by rw [gamma,(turnApply _).2]; simp [axis]
  have hd : skewD turn = 0 := by
    rw [skewD,(turnApply _).1,(turnApply _).2]; simp [axis]
  have hh : height turn = 1/3 := by
    rw [height,hb,hg,hd,Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  norm_num [elliptic,hh,hb,hd]

theorem turnInward : MapsTo (aff turn origin origin) disk (interior disk) := by
  intro x hx
  rw [disk,interior_closedBall _ (by norm_num),Metric.mem_ball,dist_eq_norm,aff,add_sub_cancel_left]
  rw [disk,Metric.mem_closedBall,dist_eq_norm] at hx
  exact (turn.le_opNorm _).trans_lt ((mul_le_mul turnSmall hx (norm_nonneg _) (by norm_num)).trans_lt
    (by norm_num))

theorem familyExists : ∃ f, family f := by
  let f : C2SelfMap disk := ⟨aff turn origin origin,
    fun _ _ => (affSmooth _ _ _).contDiffAt,fun _ h => interior_subset (turnInward h)⟩
  refine ⟨f,turnInward,fun x _ => ?_,fun x _ => ?_⟩
  · change ‖fderiv ℝ (aff turn origin origin) x‖ < 1/2 ∧ elliptic _
    rw [show f.toFun = aff turn origin origin from rfl,affDeriv]
    exact ⟨turnSmall.trans_lt (by norm_num),turnElliptic⟩
  · change ‖iteratedFDeriv ℝ 2 (aff turn origin origin) x‖ < 1/1000
    rw [affHess,norm_zero]
    norm_num

theorem diskCounterexample : ¬ IsNowhereDense (exceptionalMaps disk) := by
  obtain ⟨f,hf⟩ := familyExists
  have hs : {g | family g} ⊆ closure (exceptionalMaps disk) := fun _ h => denseInFamily h
  exact Set.nonempty_iff_ne_empty.mp ⟨f,interior_maximal hs openFamily hf⟩

end
end Spiral

open PhysicsCommons.KaplanYorke in
/-- The logical negation of the universal closure of the V1 target for PC-707. -/
theorem not_kaplanYorke_exceptional_nowhereDense :
    ¬ (∀ {n : ℕ}, 0 < n → ∀ B : Set (PhaseSpace n), IsCompact B →
      (interior B).Nonempty → IsNowhereDense (exceptionalMaps B)) := by
  intro h
  apply Spiral.diskCounterexample
  apply h (by norm_num) _ Spiral.compactD
  rw [Spiral.disk,interior_closedBall _ (by norm_num)]
  exact ⟨_,Metric.mem_ball_self (by norm_num)⟩
end
