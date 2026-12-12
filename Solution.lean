module

public import SharpTails

/-!
# Sharp concentration tails for weakly reversible stochastic reaction networks

How small is the probability of reaching count VR by H in a finite weakly reversible
mass-action network? Given bounded initial concentration, fixed positive rate intervals
and 0 < ζ < 1, Theorem 2.1 gives (1+H) exp(−(1−ζ) VR log R) as an upper bound for all
V ≥ 1, H ≥ 0 and sufficiently large R. Theorem 3.1 supplies a common test. We assume
stopped compensation identities. The late-window and cut estimates are conditional.
The matching lower exponent concerns a single stationary observation.
-/

@[expose] public section

noncomputable section

namespace ReactionNetworks.Tails

open Finset Real MeasureTheory

/-- Total particle count of a nonnegative integer stock. -/
def countStock {d : ℕ} (x : Fin d → ℕ) : ℕ := ∑ i, x i

/-- Row (M) at stock l for edges (a,i) → (b,j), log pressure X and w = θX.
The sum can include every label since unavailable inputs give a zero falling factorial. -/
def factorialRow {d E : Type} [Fintype d] (edges : (d → ℕ) → Finset E)
    (a b : E → d → ℕ) (i j : E → ℕ) (X w : ℝ) (k : E → ℝ) (l : d → ℕ)
    (h : (d → ℕ) → ℝ) : ℝ :=
  ∑ e ∈ edges l, k e * (∏ t, ((l t).descFactorial (a e t) : ℝ)) * exp (X * i e) *
    (exp (w * ((j e : ℝ) - i e)) * h (l - a e + b e) - h l)

/-- Count of jumps carrying label i out of x in the interval (a,b]. -/
def markedBetween {S I : Type} [DecidableEq S] [DecidableEq I] (x : S) (i : I)
    (n : ℕ) (X : ℕ → S) (L : ℕ → I) (T : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ j ∈ range n, if x = X j ∧ i = L j ∧ a < T (j + 1) ∧ T (j + 1) ≤ b
    then (1 : ℝ) else 0

/-- Per-unit-coefficient mass action at volume V for input complex y. -/
def jumpScale {d : ℕ} (V : ℝ) (x y : Fin d → ℕ) : ℝ :=
  V * (∏ i, ((x i).descFactorial (y i) : ℝ)) / V ^ countStock y

/-- The vector of reaction intensities for a fixed coefficient row. -/
def jumpRate {d : ℕ} {I : Type} (V : ℝ) (y : I → Fin d → ℕ) (k : I → ℝ)
    (x : Fin d → ℕ) (i : I) : ℝ :=
  k i * jumpScale V x (y i)

/-- Destination after consuming and producing the two complexes.
The path law permits jumps only when the input is available. -/
def jumpDest {d : ℕ} {I : Type} (y z : I → Fin d → ℕ) (x : Fin d → ℕ)
    (i : I) : Fin d → ℕ := x - y i + z i

/-- Integrated rate for one source and one label in the observation interval
(a,b]. Each holding interval is clipped at both endpoints. -/
def jumpExposure {S : Type} [DecidableEq S] (x : S) (n : ℕ) (X : ℕ → S)
    (T : ℕ → ℝ) (rate : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), if x = X j then
    ∫ t in max a (min b (T j))..max a (min b (T (j+1))), rate t else 0

/-- A stopped mass-action law. A sample lists its finite jumps, pre-jump holding
times, and label coefficient functions k. At jump j the enabled arrow L j is
executed at T (j+1). The last interval ends at the first crossing or H. For
each source and label on each deterministic interval, the count and integral
of the actual intensity are integrable with equal expectation. This is the
first-moment consequence of compensation used here; no Markov property is
required. Unused coordinates of each path are padded measurably. -/
def StoppedMassAction {Ω I : Type} [MeasurableSpace Ω] [DecidableEq I] {d : ℕ}
    (μ : Measure Ω) (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (V R H : ℝ)
    (s : Fin d → ℕ) (n : Ω → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I)
    (T : Ω → ℕ → ℝ) (k : Ω → ℝ → I → ℝ) : Prop :=
  Measurable n ∧ (∀ j x, MeasurableSet {ω | x = X ω j}) ∧
  (∀ j i, MeasurableSet {ω | i = L ω j}) ∧ (∀ j, Measurable fun ω => T ω j) ∧
  (∀ ω, X ω 0 = s ∧ T ω 0 = 0) ∧
  (∀ ω, ∀ j < n ω, (countStock (X ω j) : ℝ) < V*R ∧ y (L ω j) ≤ X ω j ∧
    X ω (j+1) = jumpDest y z (X ω j) (L ω j) ∧ T ω j < T ω (j+1)) ∧
  (∀ ω, ∀ j ≤ n ω, 0 ≤ T ω j ∧ T ω j ≤ T ω (j+1) ∧ T ω (j+1) ≤ H) ∧
  (∀ ω, T ω (n ω + 1) =
    if V*R ≤ countStock (X ω (n ω)) then T ω (n ω) else H) ∧
  (∀ ω t i, 0 ≤ t → lo i ≤ k ω t i ∧ k ω t i ≤ hi i) ∧
  (∀ ω i a b, 0 ≤ a → a ≤ b → IntervalIntegrable (fun t => k ω t i) volume a b) ∧
  ∀ x, (countStock x : ℝ) < V*R → ∀ i a b, 0 ≤ a → a ≤ b →
    let Z := fun ω => jumpExposure x (n ω) (X ω) (T ω)
      (fun t => jumpRate V y (k ω t) x i) a b
    let J := fun ω => markedBetween x i (n ω) (X ω) (L ω) (T ω) a b
    Integrable Z μ ∧ Integrable J μ ∧ (∫ ω, J ω ∂μ) = ∫ ω, Z ω ∂μ

/-- Weak reversibility of a labelled graph on ordered complexes. -/
def jumpCycles {I S : Type} (a b : I → S) : Prop :=
  ∀ e, Relation.ReflTransGen (fun x y => ∃ i, a i = x ∧ b i = y) (b e) (a e)

/-- A localized marked jump law with stock X, label L, time U and rate coefficients k.
The initial stock is recorded at index zero, and top times represent unused entries.
For each finite radius and deadline there is a compensated finite prefix, ending
at a crossing or after all jumps through the deadline have been included.
The global sequence is allowed to accumulate in finite time. -/
def JumpLaw {Ω I : Type} [MeasurableSpace Ω] [DecidableEq I] {d : ℕ}
    (μ : Measure Ω) (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (V : ℝ)
    (s : Fin d → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I)
    (U : Ω → ℕ → WithTop ℝ) (k : Ω → ℝ → I → ℝ) : Prop :=
  (∀ ω, Monotone (U ω)) ∧
  ∀ R H : ℝ, 1 ≤ R → 0 ≤ H →
    ∃ (n : Ω → ℕ) (T : Ω → ℕ → ℝ),
      StoppedMassAction μ y z lo hi V R H s n X L T k ∧
      (∀ ω, ∀ j ≤ n ω, U ω j = ↑(T ω j)) ∧
      ∀ ω, V*R ≤ countStock (X ω (n ω)) ∨ (H : WithTop ℝ) < U ω (n ω+1)

/-- The stock reaches the count threshold by the deadline, possibly at time zero. -/
def jumpHit {Ω : Type} {d : ℕ} (V R H : ℝ) (X : Ω → ℕ → Fin d → ℕ) (U : Ω → ℕ → WithTop ℝ) : Set Ω :=
  {ω | ∃ j, U ω j ≤ (H : WithTop ℝ) ∧ V*R ≤ countStock (X ω j)}

/-- Only finitely many jumps occur through each finite deadline. -/
def jumpNonexplosive (U : ℕ → WithTop ℝ) : Prop :=
  ∀ H : ℝ, ∃ n, ∀ j ≥ n, (H : WithTop ℝ) < U j

/-- Theorem 3.1. For a finite weakly reversible graph of pairs (hidden complex,
counter) with common hidden degree, choose the tilt range before the box exp(±r).
For each permitted tilt and r ≥ 0, at each sufficiently high log pressure X one
positive test works for all stocks and all coefficient rows at once. -/
theorem uniform_finite_test {d E : Type} [Fintype d] [Fintype E]
    (a b : E → d → ℕ) (i j : E → ℕ) (p : ℕ)
    (hc : jumpCycles (fun e => (a e,i e)) (fun e => (b e,j e)))
    (hd : ∀ e, (∑ t, a e t) = p ∧ (∑ t, b e t) = p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ θ : ℝ, 1-ε₀ < θ → θ < 1 → ∀ r : ℝ, 0 ≤ r →
      ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ f : (d → ℕ) → ℝ, (∀ x, 0 < f x) ∧
        ∀ x, ∀ k : E → ℝ, (∀ e, exp (-r) ≤ k e ∧ k e ≤ exp r) →
          factorialRow (fun _ => univ) a b i j X (θ*X) k x f ≤ 0 := by
  exact @SharpTailsProofs.uniform_finite_test d E _ _ a b i j p hc hd

/-- Theorem 2.1, stopped law. With weak reversibility, positive coefficient bounds
and 0 < ζ < 1, one radius threshold works for every V ≥ 1, H ≥ 0, initial count
at most C₀V and compensated stopped law. The nonempty label set permits padding. -/
theorem jump_sharp_crossing {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {d : ℕ}
    (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (C₀ ζ : ℝ)
    (hw : jumpCycles y z) (hk : ∀ i, 0 < lo i ∧ lo i ≤ hi i)
    (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ V R H : ℝ, 1 ≤ V → R₁ ≤ R → 0 ≤ H →
      ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : Ω → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (T : Ω → ℕ → ℝ)
        (k : Ω → ℝ → I → ℝ), StoppedMassAction μ y z lo hi V R H s n X L T k →
        μ.real {ω | ∃ j ≤ n ω, V * R ≤ countStock (X ω j)} ≤
          min 1 ((1+H) * exp (-(1-ζ) * (V * R * log R))) := by
  exact @SharpTailsProofs.jump_sharp_crossing I _ _ _ d y z lo hi C₀ ζ hw hk hζ hζ'

/-- Theorem 2.1, localized law with weak reversibility, a positive rate
box, initial count at most C₀V and 0 < ζ < 1. The crossing bound holds for all
large radii and all deadlines. Almost surely each bounded interval has finitely many jumps. Given a,b > 0, a single radius bounds
the hit probability through exp(aV) by exp(−bV) at every V ≥ 1. -/
theorem jump_consequences {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {d : ℕ}
    (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (C₀ ζ : ℝ)
    (hw : jumpCycles y z) (hk : ∀ i, 0 < lo i ∧ lo i ≤ hi i)
    (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧
      (∀ V : ℝ, 1 ≤ V → ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
        ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (U : Ω → ℕ → WithTop ℝ)
          (k : Ω → ℝ → I → ℝ), JumpLaw μ y z lo hi V s X L U k →
          (∀ R H : ℝ, R₁ ≤ R → 0 ≤ H → μ.real (jumpHit V R H X U) ≤
            min 1 ((1+H) * exp (-(1-ζ) * (V*R*log R)))) ∧
          (∀ᵐ ω ∂μ, jumpNonexplosive (U ω))) ∧
      ∀ a b : ℝ, 0 < a → 0 < b → ∃ R : ℝ, R₁ ≤ R ∧
        ∀ V : ℝ, 1 ≤ V → ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
        ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (U : Ω → ℕ → WithTop ℝ)
          (k : Ω → ℝ → I → ℝ), JumpLaw μ y z lo hi V s X L U k →
          μ.real (jumpHit V R (exp (a*V)) X U) ≤ exp (-b*V) := by
  exact @SharpTailsProofs.jump_consequences I _ _ _ d y z lo hi C₀ ζ hw hk hζ hζ'

/-- Section 4. For 0 < a < b ≤ 3 assume a polynomial envelope, lookback ≥ r,
a visit bound with exponent b, halving of the missed mass through the stated block
count, and the recursive comparison at 3r/2. The supplied window estimate then gives
W ≤ (1+H) exp(−a VR log R) uniformly for V ≥ 1, t,H ≥ 0 and sufficiently large R.
The probability comparisons and lookback are inputs. -/
theorem late_from_blocks (a b C r₀ q : ℝ) (k : ℕ) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 3) (hC : 0 < C) (hq : 0 ≤ q) :
    ∃ X : ℝ, 2 ≤ X ∧ ∀ (V t H : ℝ) (p look : ℝ → ℝ) (miss : ℝ → ℕ → ℝ),
      1 ≤ V → 0 ≤ t → 0 ≤ H →
      (∀ r ≥ r₀, r ≤ look r ∧ 2 + look r ≤ C * (V * r)^k) →
      (∀ r ≥ r₀, miss r 0 ≤ 1 ∧ ∀ n < ⌈3 * (V * r * log r) / log 2⌉₊,
        miss r (n + 1) ≤ miss r n / 2) →
      (∀ r ≥ r₀, p r ≤ (1 + look r) * exp (-b * (V * r * log r)) +
        miss r ⌈3 * (V * r * log r) / log 2⌉₊ +
        (if look r < t + H then C * (V * r)^k * p (3 * r / 2) else 0)) →
      ∀ R ≥ X, ∀ W : ℝ, W ≤ p R + H * (C * (V * R)^k) * p (R - q / V) →
        W ≤ (1 + H) * exp (-a * (V * R * log R)) := by
  exact @SharpTailsProofs.late_from_blocks a b C r₀ q k ha hab hb hC hq

/-- Section 9.2. For V ≥ 1 and 0 ≤ δ ≤ 1/2 the adverse rates below give a unique
normalized nonnegative solution of adjacent balance. For any ζ > 0 and all sufficiently
large R, uniformly in V and δ, its tail at ⌈VR⌉ lies between exp(−(1+ζ) VR log R)
and exp(−(1−ζ) VR log R). This is a single observation of the level law. -/
theorem adverse_law (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ (V δ : ℝ), 1 ≤ V → 0 ≤ δ → δ ≤ 1 / 2 →
    let law := fun π₀ : ℕ → ℝ => (∀ n, 0 ≤ π₀ n) ∧ HasSum π₀ 1 ∧
      ∀ n : ℕ, π₀ n * ((1 + δ) * (2 * V + 4 * n) / 5) =
        π₀ (n+1) * ((1 - δ) * (n+1 : ℝ) * (4 * V + 2 * n) / (5 * V))
    ∃ π₀, law π₀ ∧ (∀ μ, law μ → μ = π₀) ∧ ∀ R ≥ X,
      exp (-(1+ζ) * (V * R * log R)) ≤ (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π₀ n else 0) ∧
      (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π₀ n else 0) ≤ exp (-(1-ζ) * (V * R * log R)) := by
  exact @SharpTailsProofs.adverse_law ζ hζ

/-- Section 9.2, unit steps from s ≤ N, stopped at N+1. For p ≥ 0 assume net cut
flows U(n) − D(n+1) ≥ p for s ≤ n ≤ N, U(s) ≤ W and n U(n) ≤ A D(n) for s < n ≤ N.
With A > 0, s ≤ A, nonnegative U on the cuts and D(N+1) ≥ 0, p R^N ≤ W exp(AR)
for any R > 0. In the application U and D count expected upward and downward departures. -/
theorem flux_crossing {s N : ℕ} {p A W R : ℝ} {U D : ℕ → ℝ}
    (hs : s ≤ N) (ha : 0 < A) (hsa : (s : ℝ) ≤ A)
    (hr : 0 < R) (hp : 0 ≤ p) (start : U s ≤ W)
    (pos : ∀ n, s ≤ n → n ≤ N → 0 ≤ U n)
    (endpt : 0 ≤ D (N+1))
    (cut : ∀ n, s ≤ n → n ≤ N → p ≤ U n - D (n+1))
    (ratio : ∀ n, s < n → n ≤ N → n * U n ≤ A * D n) :
    p * R^N ≤ W * exp (A*R) := by
  exact @SharpTailsProofs.flux_crossing s N p A W R U D hs ha hsa hr hp start pos endpt cut ratio

/-- Section 9.1. For i < K take positive birth rates and positive balanced weights
with d(0) = 0. Form increments D as below and let S be their partial sums. Given
the upper cut inequalities for p ≤ 1 with u(K) = 0 and total pre-hit occupation
at most T, the crossing probability is at most min(1,(T+S_i)/S_K). -/
theorem enclosure_upper (K i : ℕ) (b d w D u : ℕ → ℝ) (T p : ℝ) (hi : i < K)
    (hb : ∀ n < K, 0 < b n) (hw : ∀ n ≤ K, 0 < w n) (hd : d 0 = 0)
    (hbal : ∀ n < K, w n * b n = w (n + 1) * d (n + 1))
    (hD : ∀ n < K, D n = (∑ j ∈ range (n + 1), w j) / (w n * b n))
    (hu : u K = 0) (ht : (∑ n ∈ range K, u n) ≤ T) (hp : p ≤ 1)
    (hcut : ∀ n < K, p ≤ (if n < i then 1 else 0) +
      (b n * u n - d (n + 1) * u (n + 1))) :
    p ≤ min 1 ((T + ∑ n ∈ range i, D n) / ∑ n ∈ range K, D n) := by
  exact @SharpTailsProofs.enclosure_upper K i b d w D u T p hi hb hw hd hbal hD hu ht hp hcut

/-- Section 9.1. From level zero, use the same weights and increments with K > 0,
T,p ≥ 0 and u(K) = 0. Given exact cuts with residual r, occupation at least T(1−p)
and D-weighted residual at most B, p ≥ max(0,(T−B)/(S_K+T)). The stochastic
comparison providing B and its numerical evaluation are external. -/
theorem enclosure_lower (K : ℕ) (b d w D u r : ℕ → ℝ) (T p B : ℝ) (hK : 0 < K)
    (hb : ∀ n < K, 0 < b n) (hw : ∀ n ≤ K, 0 < w n) (hd : d 0 = 0)
    (hbal : ∀ n < K, w n * b n = w (n + 1) * d (n + 1))
    (hD : ∀ n < K, D n = (∑ j ∈ range (n + 1), w j) / (w n * b n))
    (hu : u K = 0) (hT : 0 ≤ T) (ht : T * (1 - p) ≤ ∑ n ∈ range K, u n)
    (hp : 0 ≤ p) (hcut : ∀ n < K, p + r n = b n * u n - d (n + 1) * u (n + 1))
    (hB : (∑ n ∈ range K, D n * r n) ≤ B) :
    max 0 ((T - B) / ((∑ n ∈ range K, D n) + T)) ≤ p := by
  exact @SharpTailsProofs.enclosure_lower K b d w D u r T p B hK hb hw hd hbal hD hu hT ht hp
    hcut hB

/-- Section 9.1. For V ≥ 2, 0 ≤ δ < 1 and w(0) = 1 use the adverse recursion.
If the ratio at K > 0 is below one, w is summable. The normalized mean of any
profile nonnegative through K and held constant thereafter is bounded by the
finite sum with geometric remainder below. Comparison with survivors is external. -/
theorem stationary_majorant (K : ℕ) (V δ ρ : ℝ) (w S : ℕ → ℝ) (hK : 0 < K)
    (hV : 2 ≤ V) (hd : 0 ≤ δ) (hd' : δ < 1) (hw0 : w 0 = 1)
    (hw : ∀ n : ℕ, w (n + 1) = w n *
      ((1 + δ) * V * (V + 2 * n) / ((1 - δ) * (n + 1 : ℝ) * (2 * V + n))))
    (hρ : ρ = (1 + δ) * V * (V + 2 * K) / ((1 - δ) * (K + 1 : ℝ) * (2 * V + K)))
    (hr : ρ < 1) (hS : ∀ n ≤ K, 0 ≤ S n) :
    Summable w ∧
    (∑' n, w n * S (min n K)) / (∑' n, w n) ≤
      ((∑ n ∈ range K, w n * S n) + w K / (1 - ρ) * S K) / (∑ n ∈ range K, w n) := by
  exact @SharpTailsProofs.stationary_majorant K V δ ρ w S hK hV hd hd' hw0 hw hρ hr hS

/-- Section 9.2. For a ≥ 0, ζ > 0 and nonnegative births with positive deaths
above zero, assume (n+1)b(n)/d(n+1) ≤ aV. Any normalized nonnegative balanced law
has tail at ⌈VR⌉ at most exp(−(1−ζ) VR log R) for V ≥ 1 and R ≥ exp(a/ζ). -/
theorem flux_sharp_upper (a ζ : ℝ) (ha : 0 ≤ a) (hζ : 0 < ζ) :
    ∀ (V R : ℝ), 1 ≤ V → exp (a / ζ) ≤ R → ∀ (π₀ b d : ℕ → ℝ),
    (∀ n, 0 ≤ π₀ n) → HasSum π₀ 1 → (∀ n, 0 ≤ b n) → (∀ n, 0 < d (n+1)) →
    (∀ n, π₀ n * b n = π₀ (n+1) * d (n+1)) →
    (∀ n, b n * (n+1 : ℝ) ≤ a * V * d (n+1)) →
    (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π₀ n else 0) ≤ exp (-(1-ζ) * (V * R * log R)) := by
  exact @SharpTailsProofs.flux_sharp_upper a ζ ha hζ

/-- Section 9.2. For 0 < c ≤ a, ζ > 0 and positive deaths above zero, assume
cV ≤ (n+1)b(n)/d(n+1) ≤ aV. The mass at ⌈VR⌉ gives a tail lower bound of
exp(−(1+ζ) VR log R) for every normalized nonnegative balanced law at V ≥ 1,
with a common cutoff. This is a stationary tail at one time. -/
theorem flux_sharp_lower (a c ζ : ℝ) (hc : 0 < c) (hca : c ≤ a) (hζ : 0 < ζ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ (V R : ℝ), 1 ≤ V → X ≤ R → ∀ (π₀ b d : ℕ → ℝ),
    (∀ n, 0 ≤ π₀ n) → HasSum π₀ 1 → (∀ n, 0 < d (n+1)) →
    (∀ n, π₀ n * b n = π₀ (n+1) * d (n+1)) →
    (∀ n, c * V * d (n+1) ≤ b n * (n+1 : ℝ)) →
    (∀ n, b n * (n+1 : ℝ) ≤ a * V * d (n+1)) →
    exp (-(1+ζ) * (V * R * log R)) ≤ (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π₀ n else 0) := by
  exact @SharpTailsProofs.flux_sharp_lower a c ζ hc hca hζ

end ReactionNetworks.Tails
end
