/-!
# Quadratic projection and the unit odd-run budget

The main formal statements in UnitRuns.LogSeries are

* bounded_log_degree, an explicit initial-column bound for all formal
  solutions of an Euler equation in a rational exponent class
* quadratic_obstruction and unbounded_obstruction, which prove the
  obstruction after projection, with a possible triangular change
* geometric_obstruction, including an explicit cubic example over Rat

UnitRuns.prec_euler turns a recurrence into a nonzero homogeneous equation.
The remaining sections check arithmetic margins and the two counting
identities, including all integer offsets. The weighted operator analysis,
the interpretation of the finite wave calculations, and the passage
between equations are outside Lean. No nonrecurrence theorem for the
tableau counts themselves is asserted in this file.

AI-generated for @Fierthraix. The elementary root bound and ballot-word
enumeration adapt MIT code from Fierthraix/tableau-run-cutoff v1.0.0,
tableau-run-exceptions v1.0.0 and irrational-run-budgets v1.0.0.
Copyright (c) 2026 @Fierthraix. Only implicit Init is used.
-/

/-! ## Coefficients and Euler operators -/

namespace UnitRuns
namespace LogSeries

/-- Only the indicated laws on the coefficient group are needed. For
example, ordinary addition and integer scaling on complex numbers work. -/
structure Coeff (A : Type) where
  zero : A
  add : A → A → A
  scale : Int → A → A
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  scale_zero : ∀ c, scale c zero = zero
  zero_scale : ∀ x, scale 0 x = zero
  scales : ∀ c d x, scale c (scale d x) = scale (c*d) x
  combine : ∀ c d x, add (scale c x) (scale d x) = scale (c+d) x
  faithful : ∀ c x, c ≠ 0 → x ≠ zero → scale c x ≠ zero

def integers : Coeff Int where
  zero := 0
  add := Int.add
  scale := Int.mul
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  scale_zero := Int.mul_zero
  zero_scale := Int.zero_mul
  scales := fun c d x => (Int.mul_assoc c d x).symm
  combine := fun c d x => (Int.add_mul c d x).symm
  faithful := fun _ _ => Int.mul_ne_zero

variable {A : Type} (C : Coeff A)

/-- The inner index of a column is the power of the logarithm. -/
abbrev Series (A : Type) := Nat → Nat → A

def Coeff.total (C : Coeff A) (f : Nat → A) : Nat → A
  | 0 => C.zero
  | n+1 => C.add (C.total f n) (f n)

theorem Coeff.total_zero (f : Nat → A) (n : Nat) (h : ∀ i < n, f i = C.zero) :
    C.total f n = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,h n (by omega),C.add_zero,ih (fun i hi => h i (by omega))]

theorem Coeff.total_first (f : Nat → A) (n : Nat) (h : ∀ i, 0 < i → i ≤ n → f i = C.zero) :
    C.total f (n+1) = f 0 := by
  induction n with
  | zero => rw [total,total,C.zero_add]
  | succ n ih => rw [total,h _ (by omega) (by omega),C.add_zero,ih (fun i hi hi' => h i hi (by omega))]

def value : List Int → Nat → Int
  | [], _ => 0
  | c::p, n => c + (n:Int)*value p n

def norm : List Int → Nat
  | [] => 0
  | c::p => c.natAbs + norm p

/-- An elementary root bound independent of the coefficient space. -/
theorem above_roots (p : List Int) (hp : ∃ c ∈ p, c ≠ 0)
    (n : Nat) (hn : norm p < n) : value p n ≠ 0 := by
  induction p with
  | nil => simp at hp
  | cons c p ih =>
    rw [norm] at hn
    intro h
    rw [value] at h
    have hd : (n:Int) ∣ c := by
      refine ⟨-value p n,?_⟩
      rw [Int.mul_neg]
      omega
    have hc := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast];omega)
    obtain ⟨a,ha,ha0⟩ := hp
    have ht : a ∈ p := (List.mem_cons.mp ha).resolve_left (fun e => ha0 (e.trans hc))
    rw [hc,Int.zero_add] at h
    exact Int.mul_ne_zero (Int.natCast_ne_zero.mpr (by omega))
      (ih ⟨a,ht,ha0⟩ (by omega)) h

/-- On w^(n+v/d) times a polynomial in log w, act by d*w*d/dw. -/
def euler (d v n : Nat) (f : Nat → A) (j : Nat) : A :=
  C.add (C.scale (d*n+v : Nat) (f j)) (C.scale (d*(j+1) : Nat) (f (j+1)))

def applyPoly (d v n : Nat) (f : Nat → A) : List Int → Nat → A
  | [], _ => C.zero
  | c::p, j => C.add (C.scale c (f j)) (euler C d v n (applyPoly d v n f p) j)

theorem polynomial_top (d v n : Nat) (f : Nat → A) (p : List Int)
    (j : Nat) (hf : ∀ l, j < l → f l = C.zero) :
    applyPoly C d v n f p j = C.scale (value p (d*n+v)) (f j) := by
  induction p generalizing j with
  | nil => rw [applyPoly,value,C.zero_scale]
  | cons c p ih =>
    rw [applyPoly,euler,ih j hf,ih (j+1) (fun l hl => hf l (by omega)),hf (j+1) (by omega)]
    rw [C.scale_zero,C.scale_zero,C.add_zero,C.scales,C.combine,value]

end LogSeries
end UnitRuns

/-! ## A uniform bound on logarithmic degree -/

namespace UnitRuns.LogSeries

variable {A : Type} (C : Coeff A)

/-- Every power has a polynomial (finite) logarithmic column. -/
def FiniteColumns (S : Series A) := ∀ n, ∃ k, ∀ j, k ≤ j → S n j = C.zero

def BoundedDegree (S : Series A) := ∃ k, ∀ n j, k ≤ j → S n j = C.zero

/-- Formal coefficient equations for a series in the sector v/d mod 1.
B(t) is the polynomial in the scaled Euler operator attached to w^t.
No upper bound on t is imposed. -/
def Equation (d v : Nat) (S : Series A) :=
  ∃ B : Nat → List Int, (∃ c ∈ B 0, c ≠ 0) ∧ ∀ n j : Nat,
    C.total (fun t => applyPoly C d v (n-t) (S (n-t)) (B t) j) (n+1) = C.zero

theorem finite_prefix (S : Series A) (hs : FiniteColumns C S) (N : Nat) :
    ∃ k, ∀ n, n ≤ N → ∀ j, k ≤ j → S n j = C.zero := by
  induction N with
  | zero =>
    obtain ⟨k,hk⟩ := hs 0
    exact ⟨k,fun n hn => (show n=0 by omega).symm ▸ hk⟩
  | succ N ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := hs (N+1)
    refine ⟨k+l,fun n hn j hj => ?_⟩
    by_cases h : n=N+1
    · subst n;exact hl j (by omega)
    · exact hk n (by omega) j (by omega)

theorem descend_column (f : Nat → A) (k : Nat)
    (h : ∃ M, ∀ j, M ≤ j → f j = C.zero)
    (step : ∀ j, k ≤ j → (∀ i, j < i → f i = C.zero) → f j = C.zero) :
    ∀ j, k ≤ j → f j = C.zero := by
  obtain ⟨M,hM⟩ := h
  induction M with
  | zero => exact fun j _ => hM j (by omega)
  | succ M ih =>
    by_cases hm : k ≤ M
    · apply ih
      intro j hj
      by_cases e : j=M
      · subst j;exact step M hm hM
      · exact hM j (by omega)
    · exact fun j hj => hM j (by omega)

/-- In any rational exponent class, the first norm(B₀)+1 columns already
bound every logarithmic degree of every formal solution. -/
theorem propagate (d v : Nat) (hd : 0 < d) (S : Series A)
    (hs : FiniteColumns C S) (B : Nat → List Int) (hb : ∃ c ∈ B 0, c ≠ 0)
    (eqn : ∀ n j : Nat,
      C.total (fun t => applyPoly C d v (n-t) (S (n-t)) (B t) j) (n+1) = C.zero)
    (k : Nat) (hk : ∀ n, n ≤ norm (B 0) → ∀ j, k ≤ j → S n j = C.zero) :
    ∀ n j, k ≤ j → S n j = C.zero := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ norm (B 0)
    · exact hk n h
    apply descend_column C (S n) k (hs n)
    intro j hj htop
    have eq := eqn n j
    rw [C.total_first _ n (by
      intro t ht ht'
      have low := ih (n-t) (by omega)
      rw [polynomial_top _ _ _ _ _ _ _ (fun l hl => low l (by omega)),low j hj,C.scale_zero])] at eq
    rw [Nat.sub_zero,polynomial_top _ _ _ _ _ _ _ htop] at eq
    have hu := Nat.le_mul_of_pos_left n hd
    have hv := above_roots (B 0) hb (d*n+v) (by omega)
    exact Classical.byContradiction fun hn => C.faithful _ _ hv hn eq

theorem bounded_log_degree (d v : Nat) (hd : 0 < d) (S : Series A)
    (hs : FiniteColumns C S) (he : Equation C d v S) : BoundedDegree C S := by
  obtain ⟨B,hb,eqn⟩ := he
  obtain ⟨k,hk⟩ := finite_prefix C S hs (norm (B 0))
  exact ⟨k,propagate C d v hd S hs B hb eqn k hk⟩

end UnitRuns.LogSeries

/-! ## The simple zero of the Mellin factor -/

namespace UnitRuns.LogSeries

variable {A : Type} (C : Coeff A)

/-- K p j x is the j-th derivative at p of the half-power coefficient
of the integral of (w+y²)^ν, applied to x. Only the first two jets need
a recurrence. Higher jets can be completely arbitrary zero-preserving maps. -/
abbrev Jets (A : Type) := Nat → Nat → A → A

structure Beta (K : Jets A) : Prop where
  map_zero : ∀ p j, K p j C.zero = C.zero
  vanishes : ∀ x, K 0 0 x = C.zero
  simple : ∀ x, x ≠ C.zero → K 0 1 x ≠ C.zero
  shift : ∀ p x, C.scale (2*p+3 : Nat) (K (p+1) 0 x) =
    C.scale (2*p+2 : Nat) (K p 0 x)
  derivative : ∀ p x,
    C.add (C.scale (2*p+3 : Nat) (K (p+1) 1 x)) (C.scale 2 (K (p+1) 0 x)) =
    C.add (C.scale (2*p+2 : Nat) (K p 1 x)) (C.scale 2 (K p 0 x))

variable {C} {K : Jets A}

theorem Beta.at_integer (h : Beta C K) (p : Nat) (x : A) : K p 0 x = C.zero := by
  induction p with
  | zero => exact h.vanishes _
  | succ p ih =>
    have e := h.shift p x
    rw [ih,C.scale_zero] at e
    exact Classical.byContradiction fun hn => C.faithful _ _ (by omega) hn e

theorem Beta.simple_zero (h : Beta C K) (p : Nat) (x : A) (hx : x ≠ C.zero) :
    K p 1 x ≠ C.zero := by
  induction p with
  | zero => exact h.simple x hx
  | succ p ih =>
    have e := h.derivative p x
    rw [h.at_integer,h.at_integer,C.scale_zero,C.add_zero,C.add_zero] at e
    intro hz
    rw [hz,C.scale_zero] at e
    exact C.faithful _ _ (by omega) ih e.symm

/-- Pascal recursion, including the zero values outside the triangle. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | m+1, i+1 => choose m i + choose m (i+1)

theorem choose_self (j : Nat) : choose j j = 1 ∧ choose j (j+1) = 0 := by
  have h (n i : Nat) (e : n < i) : choose n i = 0 := by
    induction n generalizing i with
    | zero => cases i with
      | zero => omega
      | succ i => rfl
    | succ n ih =>
      cases i with
      | zero => omega
      | succ i => rw [choose,ih i (by omega),ih (i+1) (by omega)]
  refine ⟨?_,h _ _ (by omega)⟩
  induction j with
  | zero => rfl
  | succ j ih => rw [choose,ih,h j (j+1) (by omega)]

theorem choose_next (j : Nat) : choose (j+1) j = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [choose,ih,(choose_self (j+1)).1]

variable (C) (K)

/-- Coefficient of log^i from differentiating the product of the
Mellin coefficient and w^ν exactly j times at ν=p. -/
def term (p j i : Nat) (x : A) : A :=
  if i ≤ j then C.scale (choose j i : Int) (K p (j-i) x) else C.zero

variable {C K}

theorem Beta.zero_term (h : Beta C K) (p j i : Nat) : term C K p j i C.zero = C.zero := by
  unfold term
  split
  · rw [h.map_zero,C.scale_zero]
  · rfl

theorem Beta.loses_one (h : Beta C K) (p j i : Nat) (x : A) (hj : j ≤ i) :
    term C K p j i x = C.zero := by
  unfold term
  split
  · rw [show j-i=0 by omega,h.at_integer,C.scale_zero]
  · rfl

theorem Beta.keeps_next (h : Beta C K) (p i : Nat) (x : A) (hx : x ≠ C.zero) :
    term C K p (i+1) i x ≠ C.zero := by
  rw [term,if_pos (by omega),choose_next,show i+1-i=1 by omega]
  exact C.faithful _ _ (by omega) (h.simple_zero _ _ hx)

end UnitRuns.LogSeries

/-! ## First occurrences after quadratic projection -/

namespace UnitRuns.LogSeries

variable {A : Type} (C : Coeff A)

/-- A p-th power of X=w+y², with additional factors w^a and log^j X. -/
abbrev Input (A : Type) := Nat → Nat → Nat → A

/-- First appearances in the X variable, with coefficients at w^0
required to survive. No condition on the log-free part is necessary. -/
structure First (H : Input A) (P : Nat → Nat) : Prop where
  increasing : ∀ i j, i < j → P i < P j
  before : ∀ a p j, p < P (j+1) → H a p (j+1) = C.zero
  first : ∀ j, H 0 (P (j+1)) (j+1) ≠ C.zero

def column (K : Jets A) (H : Input A) (a p i : Nat) : A :=
  C.total (fun j => term C K p j i (H a p j)) (p+1)

/-- Half-integral coefficients, indexed by n for exponent n+1/2.
The analytic part has integer exponents and belongs to a different sector. -/
def project (K : Jets A) (H : Input A) : Series A :=
  fun n i => C.total (fun a => column C K H a (n-a) i) (n+1)

variable {C} {H : Input A} {P : Nat → Nat} {K : Jets A}

theorem First.lower (h : First C H P) (i : Nat) : i ≤ P i := by
  induction i with
  | zero => omega
  | succ i ih => have := h.increasing i (i+1) (by omega);omega

theorem First.mono (h : First C H P) (i j : Nat) (hij : i ≤ j) : P i ≤ P j := by
  by_cases he : i=j
  · subst j;exact Nat.le_refl _
  · exact Nat.le_of_lt (h.increasing i j (by omega))

theorem First.truncate (h : First C H P) (a p j : Nat) (hj : p < j) :
    H a p j = C.zero := by
  cases j with
  | zero => omega
  | succ j => exact h.before a p j (Nat.lt_of_lt_of_le hj (h.lower _))

theorem First.early (h : First C H P) (hk : Beta C K) (a p i : Nat) (hp : p < P (i+1)) :
    column C K H a p i = C.zero := by
  apply C.total_zero
  intro j _
  by_cases he : j ≤ i
  · exact hk.loses_one _ _ _ _ he
  · cases j with
    | zero => omega
    | succ j =>
      have h₁ := h.mono (i+1) (j+1) (by omega)
      rw [h.before a p j (by omega),hk.zero_term]

theorem First.delay (h : First C H P) (hk : Beta C K) (n i : Nat) (hn : n < P (i+1)) :
    project C K H n i = C.zero := by
  apply C.total_zero
  exact fun a _ => h.early hk _ _ _ (by omega)

theorem Coeff.total_one (C : Coeff A) (f : Nat → A) (i N : Nat)
    (hi : i < N) (h : ∀ j, j < N → j ≠ i → f j = C.zero) : C.total f N = f i := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases e : n=i
    · subst n
      rw [total,C.total_zero _ _ (fun j hj => h j (by omega) (by omega)),C.zero_add]
    · rw [total,h n (by omega) e,C.add_zero,ih (by omega) (fun j hj => h j (by omega))]

theorem First.diagonal (h : First C H P) (hk : Beta C K) (i : Nat) :
    project C K H (P (i+1)) i =
      C.scale ((i+1 : Nat) : Int) (K (P (i+1)) 1 (H 0 (P (i+1)) (i+1))) := by
  have lo := h.lower (i+1)
  rw [project,C.total_first _ _ (by
    intro a ha _
    exact h.early hk _ _ _ (by omega)),Nat.sub_zero,column]
  rw [C.total_one _ (i+1) _ (by omega) (by
    intro j _ hn
    by_cases e : j ≤ i
    · exact hk.loses_one _ _ _ _ e
    · cases j with
      | zero => omega
      | succ j =>
        rw [h.before 0 _ j (h.increasing _ _ (by omega)),hk.zero_term])]
  rw [term,if_pos (by omega),choose_next,show i+1-i=1 by omega]

theorem First.survives (h : First C H P) (hk : Beta C K) (i : Nat) :
    project C K H (P (i+1)) i ≠ C.zero := by
  rw [h.diagonal hk]
  exact C.faithful _ _ (by omega) (hk.simple_zero _ _ (h.first i))

/-- Quadratic integration allows any pattern of strictly increasing
first logarithms. The power of the logarithm drops by exactly one. -/
theorem quadratic_obstruction (h : First C H P) (hk : Beta C K) :
    ¬ Equation C 2 1 (project C K H) := by
  intro he
  have finite : FiniteColumns C (project C K H) := by
    refine fun n => ⟨n, fun j hj => h.delay hk _ _ ?_⟩
    have := h.lower (j+1)
    omega
  obtain ⟨k,hk'⟩ := bounded_log_degree C 2 1 (by decide) _ finite he
  exact h.survives hk k (hk' _ _ (Nat.le_refl _))

end UnitRuns.LogSeries

/-! ## Changes of the analytic amplitude -/

namespace UnitRuns.LogSeries

variable {A : Type} (C : Coeff A)

/-- A coefficient from power r and log degree l may only increase the
power and decrease the log degree. The diagonal at w=0 must preserve
nonzero coefficients. This includes analytic factors with nonzero
constant term and a change log ρ = log X + analytic. -/
abbrev Change (A : Type) := Nat → Nat → Nat → Nat → Nat → A → A

structure Triangular (M : Change A) : Prop where
  zero : ∀ a p j r l, M a p j r l C.zero = C.zero
  triangle : ∀ a p j r l x, l < j → M a p j r l x = C.zero
  diagonal : ∀ p j x, x ≠ C.zero → M 0 p j p j x ≠ C.zero

def mix (M : Change A) (F : Series A) : Input A :=
  fun a p j => C.total (fun r =>
    C.total (fun l => M a p j r l (F r l)) (r+1)) (p+1)

structure Leading (F : Series A) (P : Nat → Nat) : Prop where
  increasing : ∀ i j, i < j → P i < P j
  before : ∀ p j, p < P (j+1) → F p (j+1) = C.zero
  first : ∀ j, F (P (j+1)) (j+1) ≠ C.zero

variable {C} {P : Nat → Nat} {M : Change A} {F : Series A}

theorem Leading.lower (h : Leading C F P) (i : Nat) : i ≤ P i := by
  induction i with
  | zero => omega
  | succ i ih => have := h.increasing i (i+1) (by omega);omega

theorem Leading.early (h : Leading C F P) (hm : Triangular C M) (a p j r : Nat)
    (hr : r < P (j+1)) :
    C.total (fun l => M a p (j+1) r l (F r l)) (r+1) = C.zero := by
  apply C.total_zero
  intro l _
  by_cases e : l < j+1
  · exact hm.triangle _ _ _ _ _ _ e
  · cases l with
    | zero => omega
    | succ l =>
      have le : P (j+1) ≤ P (l+1) := by
        by_cases b : l=j
        · subst l;exact Nat.le_refl _
        · exact Nat.le_of_lt (h.increasing _ _ (by omega))
      rw [h.before r l (by omega),hm.zero]

theorem Leading.mix_first (h : Leading C F P) (hm : Triangular C M) :
    First C (mix C M F) P := by
  refine ⟨h.increasing,?_,?_⟩
  · intro a p j hp
    apply C.total_zero
    exact fun r hr => h.early hm _ _ _ _ (by omega)
  · intro j
    have b := h.lower (j+1)
    rw [mix,C.total_one _ (P (j+1)) _ (by omega) (by
      intro r hr hn
      exact h.early hm _ _ _ _ (by omega))]
    rw [C.total_one _ (j+1) _ (by omega) (by
      intro l _ hn
      by_cases e : l < j+1
      · exact hm.triangle _ _ _ _ _ _ e
      · cases l with
        | zero => omega
        | succ l =>
          rw [h.before _ l (h.increasing _ _ (by omega)),hm.zero])]
    exact hm.diagonal _ _ _ (h.first j)

/-- Any such analytic change followed by a quadratic projection has
a half-integer sector annihilated by no nonzero formal Euler equation
with integer polynomial rows, even with arbitrarily many rows. -/
theorem transformed_obstruction {K : Jets A} (h : Leading C F P)
    (hm : Triangular C M) (hk : Beta C K) :
    ¬ Equation C 2 1 (project C K (mix C M F)) :=
  quadratic_obstruction (h.mix_first hm) hk

end UnitRuns.LogSeries

/-! ## Concrete rational series -/

namespace UnitRuns.LogSeries

/-- Rational instantiation. This lets us exhibit concrete formal series
without postulating any transfer coefficients. -/
def rationals : Coeff Rat where
  zero := 0
  add := fun x y => x+y
  scale := fun c x => (c : Rat)*x
  add_zero := Rat.add_zero
  zero_add := Rat.zero_add
  scale_zero := fun _ => Rat.mul_zero _
  zero_scale := fun _ => Rat.zero_mul _
  scales := by
    intro c d x
    rw [Rat.intCast_mul,Rat.mul_assoc]
  combine := by
    intro c d x
    rw [Rat.intCast_add,Rat.add_mul]
  faithful := by
    intro c x hc hx h
    exact hx ((Rat.mul_eq_zero.mp h).resolve_left (fun e => hc (Rat.intCast_eq_zero_iff.mp e)))

/-- The first derivative of the coefficient of w^(p+1/2), divided by 2π. -/
def betaWeight : Nat → Rat
  | 0 => 1
  | p+1 => (((2*p+2 : Nat) : Int) : Rat) * betaWeight p / (((2*p+3 : Nat) : Int) : Rat)

theorem beta_step (p : Nat) :
    (((2*p+3 : Nat) : Int) : Rat) * betaWeight (p+1) =
    (((2*p+2 : Nat) : Int) : Rat) * betaWeight p := by
  rw [betaWeight,Rat.mul_comm,Rat.div_mul_cancel]
  exact fun e => by have := Rat.intCast_eq_zero_iff.mp e;omega

/-- Higher derivatives may be changed independently without affecting
the obstruction. They influence only the lower logarithmic degrees. -/
def rationalJet (tail : Nat → Nat → Rat) (p j : Nat) (x : Rat) : Rat :=
  match j with
  | 0 => 0
  | 1 => betaWeight p * x
  | k+2 => tail p k * x

theorem beta_rational (tail : Nat → Nat → Rat) : Beta rationals (rationalJet tail) := by
  constructor
  · intro p j
    change rationalJet tail p j 0 = 0
    cases j with
    | zero => rfl
    | succ j => cases j <;> simp [rationalJet]
  · exact fun _ => rfl
  · intro x h
    change (1 : Rat)*x ≠ 0
    rw [Rat.one_mul];exact h
  · intro p x
    simp only [rationals,rationalJet,Rat.mul_zero]
  · intro p x
    simp only [rationals,rationalJet,Rat.mul_zero,Rat.add_zero]
    rw [← Rat.mul_assoc,beta_step,Rat.mul_assoc]

/-- The geometric sum of powers of X^d log X, with arbitrary higher
Mellin derivatives in its formal projection. -/
def geometric (d : Nat) : Input Rat :=
  fun a p j => if a=0 ∧ p=d*j then 1 else 0

theorem geometric_first (d : Nat) (hd : 0<d) :
    First rationals (geometric d) (fun i => d*i) := by
  constructor
  · intro i j h
    exact Nat.mul_lt_mul_of_pos_left h hd
  · intro a p j h
    rw [geometric, if_neg (fun e => Nat.ne_of_lt h e.2)]
    rfl
  · intro j
    rw [geometric, if_pos ⟨rfl,rfl⟩]
    change (1:Rat) ≠ 0
    decide

theorem geometric_obstruction (d : Nat) (hd : 0<d) (tail : Nat → Nat → Rat) :
    ¬ Equation rationals 2 1 (project rationals (rationalJet tail) (geometric d)) :=
  quadratic_obstruction (geometric_first d hd) (beta_rational tail)

theorem cubic_example :
    ¬ Equation rationals 2 1 (project rationals (rationalJet (fun _ _ => 0)) (geometric 3)) :=
  geometric_obstruction 3 (by decide) _

end UnitRuns.LogSeries

/-! ## Unbounded degree without regularly spaced records -/

namespace UnitRuns.LogSeries

variable {A : Type} {C : Coeff A} {M : Change A} {K : Jets A} {F : Series A}

/-- The coefficient of log^(j+1) is a new record at level n. Degrees
may jump and there need not be a record at each positive degree. -/
structure Record (C : Coeff A) (F : Series A) (n j : Nat) : Prop where
  previous : ∀ r, r < n → ∀ l, j < l → F r l = C.zero
  highest : ∀ l, j+1 < l → F n l = C.zero
  peak : F n (j+1) ≠ C.zero

def Supported (C : Coeff A) (F : Series A) :=
  ∀ n j, n < j → F n j = C.zero

theorem find_record (hf : Supported C F) (unb : ¬ BoundedDegree C F) (k : Nat) :
    ∃ n j, k ≤ j ∧ Record C F n j := by
  have bad : ∃ n, ∃ j, k < j ∧ F n j ≠ C.zero := by
    apply Classical.byContradiction
    intro e
    apply unb
    exact ⟨k+1,fun n j h => Classical.byContradiction fun g => e ⟨n,j,h,g⟩⟩
  obtain ⟨n,l,hl,ne⟩ := bad
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases smaller : ∃ r, r < n ∧ ∃ i, k < i ∧ F r i ≠ C.zero
    · obtain ⟨r,hr,i,hi,e⟩ := smaller
      exact ih r hr i hi e
    · have peak : ∃ j, k < j ∧ F n j ≠ C.zero ∧ ∀ i, j < i → F n i = C.zero := by
        apply Classical.byContradiction
        intro e
        apply ne
        apply descend_column C (F n) (k+1) ⟨n+1,fun i h => hf n i h⟩ _ l hl
        intro j hj top
        exact Classical.byContradiction fun g => e ⟨j,hj,g,top⟩
      obtain ⟨j,hj,g,hg⟩ := peak
      cases j with
      | zero => omega
      | succ j =>
        refine ⟨n,j,by omega,⟨?_,hg,g⟩⟩
        intro r hr i hi
        exact Classical.byContradiction fun b => smaller ⟨r,hr,i,by omega,b⟩

theorem triangular_zero (hm : Triangular C M) (a p i : Nat)
    (low : ∀ r, r ≤ p → ∀ l, i ≤ l → F r l = C.zero) :
    mix C M F a p i = C.zero := by
  apply C.total_zero
  intro r hr
  apply C.total_zero
  intro l _
  by_cases he : l < i
  · exact hm.triangle _ _ _ _ _ _ he
  · rw [low r (by omega) l (by omega),hm.zero]

theorem record_nonzero (hm : Triangular C M) (hf : Supported C F)
    {n j : Nat} (hr : Record C F n j) : mix C M F 0 n (j+1) ≠ C.zero := by
  have b : j+1 ≤ n := Nat.le_of_not_gt (fun h => hr.peak (hf n (j+1) h))
  rw [mix,C.total_one _ n _ (by omega) (by
    intro r h e
    apply C.total_zero
    intro l _
    by_cases hl : l < j+1
    · exact hm.triangle _ _ _ _ _ _ hl
    · rw [hr.previous r (by omega) l (by omega),hm.zero])]
  rw [C.total_one _ (j+1) _ (by omega) (by
    intro l _ hn
    by_cases hl : l < j+1
    · exact hm.triangle _ _ _ _ _ _ hl
    · rw [hr.highest l (by omega),hm.zero])]
  exact hm.diagonal _ _ _ hr.peak

theorem record_project (hm : Triangular C M) (hk : Beta C K) (hf : Supported C F)
    {n j : Nat} (hr : Record C F n j) :
    project C K (mix C M F) n j ≠ C.zero := by
  have b : j+1 ≤ n := Nat.le_of_not_gt (fun h => hr.peak (hf n (j+1) h))
  rw [project,C.total_first _ _ (by
    intro a ha _
    apply C.total_zero
    intro i _
    by_cases h : i ≤ j
    · exact hk.loses_one _ _ _ _ h
    · rw [triangular_zero hm _ _ _ (by
        intro r h₁ l h₂
        exact hr.previous r (by omega) l (by omega)),hk.zero_term]),Nat.sub_zero,column]
  rw [C.total_one _ (j+1) _ (by omega) (by
    intro i _ hi
    by_cases h : i ≤ j
    · exact hk.loses_one _ _ _ _ h
    · rw [triangular_zero hm _ _ _ (by
        intro r h₁ l h₂
        by_cases e : r=n
        · subst r;exact hr.highest l (by omega)
        · exact hr.previous r (by omega) l (by omega)),hk.zero_term])]
  exact hk.keeps_next _ _ _ (record_nonzero hm hf hr)

/-- A quadratic projection preceded by a triangular change cannot
hide unbounded logarithmic degree from the Euler obstruction. -/
theorem unbounded_obstruction (hf : Supported C F) (unb : ¬ BoundedDegree C F)
    (hm : Triangular C M) (hk : Beta C K) :
    ¬ Equation C 2 1 (project C K (mix C M F)) := by
  intro he
  have finite : FiniteColumns C (project C K (mix C M F)) := by
    refine fun n => ⟨n,fun j hj => ?_⟩
    apply C.total_zero
    intro a _
    apply C.total_zero
    intro i hi
    exact hk.loses_one _ _ _ _ (by omega)
  obtain ⟨k,hk'⟩ := bounded_log_degree C 2 1 (by decide) _ finite he
  obtain ⟨n,j,hj,hr⟩ := find_record hf unb k
  exact record_project hm hk hf hr (hk' _ _ hj)

end UnitRuns.LogSeries

/-! ## From a polynomial recurrence to a homogeneous Euler equation -/

namespace UnitRuns

open LogSeries (value norm above_roots)

abbrev CountSeq := Nat → Nat
abbrev FormalSeries := Nat → Int

/-- Starting at shift j, a list of polynomials stands for the sum of
p(n) times a(n+j), with j increasing by one after each term. Polynomial
lists give coefficients in order of increasing powers. -/
def recValue (a : CountSeq) (n j : Nat) : List (List Int) → Int
  | [] => 0
  | p::ps => value p n * (a (n+j):Int) + recValue a n (j+1) ps

def nontrivialRows (ps : List (List Int)) : Prop :=
  ∃ p ∈ ps, ∃ c ∈ p, c ≠ 0

def PRec (a : CountSeq) : Prop :=
  ∃ ps : List (List Int), nontrivialRows ps ∧
    ∃ N : Nat, ∀ n : Nat, N ≤ n → recValue a n 0 ps = 0

/-- A finite expression in addition, integer scalar multiplication,
multiplication by powers of z, and E = z d/dz. -/
inductive EulerOp where
  | ident
  | add (x y : EulerOp)
  | scale (c : Int) (x : EulerOp)
  | timesZ (r : Nat) (x : EulerOp)
  | deriv (x : EulerOp)

namespace EulerOp

def act : EulerOp → FormalSeries → FormalSeries
  | .ident, F, n => F n
  | .add x y, F, n => act x F n + act y F n
  | .scale c x, F, n => c * act x F n
  | .timesZ r x, F, n => if r ≤ n then act x F (n-r) else 0
  | .deriv x, F, n => (n:Int) * act x F n

/-- Left composition by E minus j. -/
def minusIndex (j : Nat) (x : EulerOp) : EulerOp :=
  .add (.deriv x) (.scale (-(j:Int)) x)

theorem act_minusIndex (j : Nat) (x : EulerOp) (F : FormalSeries) (n : Nat) :
    act (minusIndex j x) F n = ((n:Int)-j) * act x F n := by
  simp only [minusIndex,act,Int.neg_mul,Int.add_mul,Int.sub_eq_add_neg]

/-- The polynomial p(E-j), constructed by Horner's rule. -/
def polynomial (j : Nat) : List Int → EulerOp
  | [] => .scale 0 .ident
  | c::p => .add (.scale c .ident) (minusIndex j (polynomial j p))

theorem act_polynomial (p : List Int) (j : Nat) (F : FormalSeries) (n : Nat) :
    act (polynomial j p) F (n+j) = value p n * F (n+j) := by
  induction p with
  | nil => simp [polynomial,act,value]
  | cons c p ih =>
    rw [polynomial,act,act,act,act_minusIndex,ih,value,
      show ((n+j:Nat):Int)-j=(n:Int) by omega,Int.add_mul,Int.mul_assoc]

/-- For a recurrence of order d starting at zero, the summands are
z^(d-j) p_j(E-j), with j ranging from zero through d. -/
def transform (j : Nat) : List (List Int) → EulerOp
  | [] => .scale 0 .ident
  | p::ps => .add (.timesZ ps.length (polynomial j p)) (transform (j+1) ps)

def coeffs (a : CountSeq) : FormalSeries := fun n => (a n:Int)

/-- At coefficient n+j+(length ps-1) the transformed expression is
exactly the recurrence value, with no condition on a. -/
theorem act_transform (a : CountSeq) (n j : Nat) (ps : List (List Int)) :
    act (transform j ps) (coeffs a) (n+j+(ps.length-1)) = recValue a n j ps := by
  induction ps generalizing j with
  | nil => simp [transform,act,recValue]
  | cons p ps ih =>
    rw [transform,act,act,recValue,List.length_cons,Nat.add_sub_cancel,if_pos (by omega),
      Nat.add_sub_cancel,act_polynomial]
    cases ps with
    | nil => simp [transform,act,recValue,coeffs]
    | cons q qs =>
      have h := ih (j+1)
      rw [show n+j+(q::qs).length=n+(j+1)+((q::qs).length-1) by simp;omega,h]
      rfl

def mono (m : Nat) : CountSeq := fun n => if n=m then 1 else 0

private theorem rec_missed (u n j : Nat) (ps : List (List Int)) (hu : u < n+j) :
    recValue (mono u) n j ps = 0 := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    rw [recValue,ih (j+1) (by omega)]
    simp [mono,show n+j ≠ u by omega]

private theorem rec_witness (ps : List (List Int)) (hp : nontrivialRows ps)
    (j K : Nat) : ∃ n u, K ≤ n ∧ n+j ≤ u ∧ recValue (mono u) n j ps ≠ 0 := by
  induction ps generalizing j with
  | nil => simp [nontrivialRows] at hp
  | cons p ps ih =>
    obtain ⟨q,hq,hq'⟩ := hp
    rcases List.mem_cons.mp hq with rfl | hq
    · let n := K+norm q+1
      have he := above_roots q hq' n (by omega)
      refine ⟨n,n+j,by omega,Nat.le_refl _,?_⟩
      rw [recValue,rec_missed _ _ _ _ (by omega)]
      simpa [mono] using he
    · obtain ⟨n,u,hn,hu,e⟩ := ih ⟨q,hq,hq'⟩ (j+1)
      refine ⟨n,u,hn,by omega,?_⟩
      rw [recValue,show mono u (n+j)=0 by simp [mono,show n+j ≠ u by omega]]
      simpa using e

/-- Acting nontrivially on arbitrarily high monomials prevents accidental
cancellation, including when trailing recurrence polynomials vanish. -/
def nonzeroOp (x : EulerOp) : Prop :=
  ∀ K : Nat, ∃ u v : Nat, K ≤ u ∧ K ≤ v ∧ act x (coeffs (mono u)) v ≠ 0

theorem transform_nonzero (ps : List (List Int)) (hp : nontrivialRows ps) :
    nonzeroOp (transform 0 ps) := by
  intro K
  obtain ⟨n,u,hn,hu,e⟩ := rec_witness ps hp 0 K
  exact ⟨u,n+0+(ps.length-1),by omega,by omega,by rw [act_transform]; exact e⟩

/-- Multiply on the left by the product of E-i over 0 ≤ i < R. -/
def kill : Nat → EulerOp → EulerOp
  | 0, x => x
  | R+1, x => kill R (minusIndex R x)

private theorem kill_zero (R : Nat) (x : EulerOp) (F : FormalSeries) (n : Nat)
    (h : n<R ∨ act x F n=0) : act (kill R x) F n=0 := by
  induction R generalizing x with
  | zero => exact h.resolve_left (Nat.not_lt_zero _)
  | succ R ih =>
    rw [kill]
    apply ih
    by_cases hl : n<R
    · exact Or.inl hl
    right
    rw [act_minusIndex]
    rcases h with h|h
    · rw [show n=R by omega,Int.sub_self,Int.zero_mul]
    · rw [h,Int.mul_zero]

private theorem kill_high (R : Nat) (x : EulerOp) (F : FormalSeries) (n : Nat)
    (hn : R≤n) (h : act x F n≠0) : act (kill R x) F n≠0 := by
  induction R generalizing x with
  | zero => exact h
  | succ R ih =>
    rw [kill]
    apply ih _ (by omega)
    rw [act_minusIndex]
    exact Int.mul_ne_zero (by omega) h

theorem kill_nonzero (R : Nat) (x : EulerOp) (h : nonzeroOp x) :
    nonzeroOp (kill R x) := by
  intro K
  obtain ⟨u,v,hu,hv,e⟩ := h (K+R)
  exact ⟨u,v,by omega,by omega,kill_high R x _ v (by omega) e⟩

theorem homogeneous (a : CountSeq) (ps : List (List Int)) (N : Nat)
    (hr : ∀ n : Nat, N≤n → recValue a n 0 ps=0) (v : Nat) :
    act (kill (N+(ps.length-1)) (transform 0 ps)) (coeffs a) v = 0 := by
  apply kill_zero
  by_cases h : v<N+(ps.length-1)
  · exact Or.inl h
  right
  let n := v-(ps.length-1)
  rw [show v=n+0+(ps.length-1) by omega,act_transform]
  exact hr n (by omega)

end EulerOp

/-- A nontrivial eventual integer-polynomial recurrence on the counts
gives a nonzero finite Euler expression annihilating their ordinary
generating series at every coefficient, including the initial segment. -/
theorem prec_euler (a : CountSeq) (hp : PRec a) :
    ∃ x : EulerOp, x.nonzeroOp ∧ ∀ n : Nat, x.act (EulerOp.coeffs a) n=0 := by
  obtain ⟨ps,hps,N,hN⟩ := hp
  exact ⟨_, EulerOp.kill_nonzero (N+(ps.length-1)) _
    (EulerOp.transform_nonzero ps hps), EulerOp.homogeneous a ps N hN⟩

end UnitRuns

/-! ## A nonzero equation in the quadratic coordinate -/

namespace UnitRuns.Chart

open LogSeries (value norm above_roots)

abbrev Rows := List (List Int)

/-- Row k gives the polynomial in E_z multiplied on the left by z^k.
At coefficient zero only the first row occurs. -/
def run : Rows → FormalSeries → Nat → Int
  | [], _, _ => 0
  | p::_, F, 0 => value p 0 * F 0
  | p::ps, F, n+1 => value p (n+1) * F (n+1) + run ps F n

def plus : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | c::p, e::q => (c+e)::plus p q

private theorem value_plus (p q : List Int) (n : Nat) :
    value (plus p q) n = value p n + value q n := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons c p ih =>
    cases q with
    | nil => simp [plus,value]
    | cons e q => rw [plus,value,value,value,ih];grind

private theorem value_scale (p : List Int) (c : Int) (n : Nat) :
    value (p.map (c*·)) n = c * value p n := by
  induction p with
  | nil => simp [value]
  | cons e p ih => rw [List.map_cons,value,value,ih];grind

def merge : Rows → Rows → Rows
  | [], ys => ys
  | xs, [] => xs
  | p::xs, q::ys => plus p q :: merge xs ys

private theorem run_merge (xs ys : Rows) (F : FormalSeries) (n : Nat) :
    run (merge xs ys) F n = run xs F n + run ys F n := by
  induction xs generalizing ys n with
  | nil => simp [merge,run]
  | cons p xs ih =>
    cases ys with
    | nil => simp [merge,run]
    | cons q ys =>
      cases n with
      | zero => rw [merge,run,run,run,value_plus,Int.add_mul]
      | succ n => rw [merge,run,run,run,value_plus,ih];grind

private theorem run_scale (xs : Rows) (c : Int) (F : FormalSeries) (n : Nat) :
    run (xs.map fun p => p.map (c*·)) F n = c * run xs F n := by
  induction xs generalizing n with
  | nil => simp [run]
  | cons p xs ih =>
    cases n with
    | zero => rw [List.map_cons,run,run,value_scale,Int.mul_assoc]
    | succ n => rw [List.map_cons,run,run,value_scale,ih];grind

def upRows (k : Nat) : Rows → Rows
  | [] => []
  | p::ps => plus (p.map ((k:Int)*·)) (0::p) :: upRows (k+1) ps

private theorem run_up (xs : Rows) (k : Nat) (F : FormalSeries) (n : Nat) :
    run (upRows k xs) F n = ((n:Int)+k) * run xs F n := by
  induction xs generalizing n k with
  | nil => simp [upRows,run]
  | cons p xs ih =>
    cases n with
    | zero => rw [upRows,run,run,value_plus,value_scale,value];grind
    | succ n => rw [upRows,run,run,value_plus,value_scale,value,ih];grind

private theorem run_move (xs : Rows) (r : Nat) (F : FormalSeries) (n : Nat) :
    run (List.replicate r [] ++ xs) F n = if r≤n then run xs F (n-r) else 0 := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append]
    cases n with
    | zero => simp [run,value]
    | succ n => simp [run,value,ih]

def normalize : EulerOp → Rows
  | .ident => [[1]]
  | .add x y => merge (normalize x) (normalize y)
  | .scale c x => (normalize x).map fun p => p.map (c*·)
  | .timesZ r x => List.replicate r [] ++ normalize x
  | .deriv x => upRows 0 (normalize x)

/-- Normal ordering is exact on every formal input series. -/
theorem normalize_correct (x : EulerOp) (F : FormalSeries) (n : Nat) :
    run (normalize x) F n = x.act F n := by
  induction x generalizing n with
  | ident => cases n <;> simp [normalize,run,value,EulerOp.act]
  | add x y hx hy => rw [normalize,run_merge,hx,hy,EulerOp.act]
  | scale c x hx => rw [normalize,run_scale,hx,EulerOp.act]
  | timesZ r x hx => rw [normalize,run_move,hx,EulerOp.act]
  | deriv x hx => rw [normalize,run_up,hx,EulerOp.act,Int.natCast_zero,Int.add_zero]

def entry : List Int → Nat → Int
  | [], _ => 0
  | c::_, 0 => c
  | _::p, i+1 => entry p i

private theorem entry_zero (p : List Int) (i : Nat) (h : p.length ≤ i) :
    entry p i=0 := by
  induction p generalizing i with
  | nil => rfl
  | cons c p ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simpa using h)

private theorem value_zero (p : List Int) (n : Nat) (h : ∀ i, entry p i=0) :
    value p n=0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have hc : c=0 := h 0
    have hp := ih (fun i => h (i+1))
    rw [value,hc,hp,Int.mul_zero,Int.add_zero]

private theorem run_zero (xs : Rows) (F : FormalSeries) (n : Nat)
    (h : ∀ p ∈ xs, ∀ i, entry p i=0) : run xs F n=0 := by
  induction xs generalizing n with
  | nil => rfl
  | cons p ps ih =>
    have hp := value_zero p n (h _ List.mem_cons_self)
    cases n with
    | zero => rw [run,hp,Int.zero_mul]
    | succ n =>
      rw [run,hp,Int.zero_mul,Int.zero_add]
      exact ih n (fun p hp => h p (List.mem_cons_of_mem _ hp))

def Top (xs : Rows) (J : Nat) : Prop :=
  (∃ p ∈ xs, entry p J≠0) ∧ ∀ p ∈ xs, ∀ i, J<i → entry p i=0

private theorem largest (P : Nat → Prop) (h : ∃ i, P i) (M : Nat) (hm : ∀ i, P i → i≤M) :
    ∃ J, P J ∧ ∀ i, P i → i≤J := by
  induction M with
  | zero =>
    obtain ⟨i,hi⟩ := h
    have hi0 := hm i hi
    exact ⟨i,hi,fun j hj => by have := hm j hj; omega⟩
  | succ M ih =>
    by_cases e : P (M+1)
    · exact ⟨_,e,hm⟩
    · apply ih
      intro i hi
      have le := hm i hi
      have ne : i ≠ M+1 := fun h' => e (h' ▸ hi)
      omega

theorem top_exists (x : EulerOp) (hx : x.nonzeroOp) : ∃ J, Top (normalize x) J := by
  let xs := normalize x
  let P := fun i => ∃ p ∈ xs, entry p i ≠ 0
  have hit : ∃ i, P i := by
    apply Classical.byContradiction
    intro e
    obtain ⟨u,v,_,_,huv⟩ := hx 0
    apply huv
    rw [← normalize_correct]
    apply run_zero
    intro p hp i
    exact Classical.byContradiction fun hn => e ⟨i,p,hp,hn⟩
  have bnd (ys : Rows) : ∃ M, ∀ p ∈ ys, List.length p ≤ M := by
    induction ys with
    | nil => exact ⟨0,by simp⟩
    | cons p ps ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨p.length+m,fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl|h
      · omega
      · have := hm q h; omega
  obtain ⟨M,hM⟩ := bnd xs
  obtain ⟨J,hJ,hmax⟩ := largest P hit M (by
    rintro i ⟨p,hp,he⟩
    have := hM p hp
    by_cases hi : i≤M
    · exact hi
    · exact (he (entry_zero _ _ (by omega))).elim)
  refine ⟨J,hJ,fun p hp i hi => ?_⟩
  exact Classical.byContradiction fun e => Nat.not_le_of_gt hi (hmax i ⟨p,hp,e⟩)

/-- A polynomial linear in the formal jets y_i = X^i Y, where
X = 2 w d/dw. The only variable coefficient primitive is multiplication
by w. Every expression is therefore a polynomial over the integers. -/
inductive Jet where
  | var (i : Nat)
  | add (f g : Jet)
  | scale (c : Int) (f : Jet)
  | wmul (f : Jet)

namespace Jet

def eval (w : Int) (y : Nat → Int) : Jet → Int
  | .var i => y i
  | .add f g => eval w y f + eval w y g
  | .scale c f => c * eval w y f
  | .wmul f => w * eval w y f

/-- Total differentiation. The last clause is X(wf)=w(2f+Xf). -/
def X : Jet → Jet
  | .var i => .var (i+1)
  | .add f g => .add (X f) (X g)
  | .scale c f => .scale c (X f)
  | .wmul f => .wmul (.add (.scale 2 f) (X f))

def order : Jet → Nat
  | .var i => i
  | .add f g => max (order f) (order g)
  | .scale _ f => order f
  | .wmul f => order f

theorem order_X (f : Jet) : f.X.order = f.order+1 := by
  induction f <;> simp only [X,order] <;> omega

theorem jet_zero (f : Jet) (w : Int) (y : Nat → Int)
    (h : ∀ i, i≤f.order → y i=0) : eval w y f=0 := by
  induction f with
  | var i => exact h i (Nat.le_refl _)
  | add f g hf hg =>
    rw [order] at h
    rw [eval,hf (fun i hi => h _ (by omega)),hg (fun i hi => h _ (by omega)),Int.zero_add]
  | scale c f ih => rw [eval,ih h,Int.mul_zero]
  | wmul f ih => rw [eval,ih h,Int.mul_zero]

theorem X_on_top (f : Jet) (w : Int) (y : Nat → Int)
    (h : ∀ i, i≤f.order → y i=0) :
    eval w y f.X=eval w (fun i => y (i+1)) f := by
  induction f with
  | var i => rfl
  | add f g hf hg =>
    rw [order] at h
    rw [X,eval,hf (fun i hi => h _ (by omega)),hg (fun i hi => h _ (by omega)),eval]
  | scale c f ih => rw [X,eval,ih h,eval]
  | wmul f ih =>
    rw [X,eval,eval,eval,jet_zero f w y h,Int.mul_zero,Int.zero_add,ih h,eval]

def unitMul (f : Jet) := add f (wmul f)

theorem eval_unitMul (w : Int) (y : Nat → Int) (f : Jet) :
    eval w y (unitMul f) = (1+w)*eval w y f := by
  rw [unitMul,eval,eval,Int.add_mul,Int.one_mul]

/-- Q_j = (4w)^j E_z^j after z = 1/[24(1+w)^2]. Since
E_z = -(1+w) X/(4w) and X((4w)^j)=2j(4w)^j, the next cleared
numerator is -(1+w)(X Q_j - 2j Q_j). -/
def Q : Nat → Jet
  | 0 => .var 0
  | j+1 => .scale (-1) (unitMul (.add (Q j).X (.scale (-(2*(j:Int))) (Q j))))

theorem order_Q (j : Nat) : (Q j).order=j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Q]
    simp only [order,unitMul,order_X,ih]
    omega

theorem eval_Q_next (w : Int) (y : Nat → Int) (j : Nat) :
    eval w y (Q (j+1)) =
      -(1+w)*(eval w y (Q j).X - 2*(j:Int)*eval w y (Q j)) := by
  rw [Q,eval,eval_unitMul,eval,eval]
  grind

theorem eval_Q_top (j : Nat) (w : Int) (y : Nat → Int)
    (h : ∀ i, i<j → y i=0) :
    eval w y (Q j) = (-(1+w))^j * y j := by
  induction j generalizing y with
  | zero => simp [Q,eval]
  | succ j ih =>
    have hh : ∀ i, i≤(Q j).order → y i=0 := by rw [order_Q]; intro i hi; exact h i (by omega)
    rw [eval_Q_next,jet_zero _ _ _ hh,Int.mul_zero,Int.sub_zero,X_on_top _ _ _ hh,
      ih (fun i => y (i+1)) (fun i hi => h _ (by omega)),Int.pow_succ]
    ac_rfl

/-- H_j = (4w)^j times p(E_z) truncated after degree j. -/
def row (p : List Int) : Nat → Jet
  | 0 => .scale (entry p 0) (Q 0)
  | j+1 => .add (.scale 4 (.wmul (row p j))) (.scale (entry p (j+1)) (Q (j+1)))

theorem row_order (p : List Int) (J : Nat) : (row p J).order=J := by
  induction J with
  | zero => rfl
  | succ j ih => rw [row]; simp only [order,ih,order_Q]; omega

theorem row_top (p : List Int) (J : Nat) (w : Int) (y : Nat → Int)
    (h : ∀ i, i<J → y i=0) :
    eval w y (row p J) = entry p J * ((-(1+w))^J * y J) := by
  cases J with
  | zero => rw [row,eval,eval_Q_top _ _ _ h]
  | succ j =>
    have hh : ∀ i, i≤(row p j).order → y i=0 := by
      rw [row_order]
      exact fun i hi => h i (by omega)
    rw [row,eval,eval,eval,eval,jet_zero _ _ _ hh,Int.mul_zero,Int.mul_zero,
      Int.zero_add,eval_Q_top _ _ _ h]

/-- Z(w) = 24(1+w)^2 is the reciprocal of z. -/
def Z (w : Nat) : Nat := 24*(1+w)^2

def timesZ : Nat → Jet → Jet
  | 0, f => f
  | i+1, f => .scale 24 (unitMul (unitMul (timesZ i f)))

theorem timesZ_eval (k : Nat) (f : Jet) (w : Nat) (y : Nat → Int) :
    eval w y (timesZ k f) = (Z w : Int)^k * eval w y f := by
  induction k with
  | zero => simp [timesZ]
  | succ k ih =>
    rw [timesZ,eval,eval_unitMul,eval_unitMul,ih,Int.pow_succ]
    have h : (Z w:Int) = 24*(1+(w:Int))*(1+w) := by
      unfold Z
      rw [Nat.pow_succ,Nat.pow_one]
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      grind
    rw [h]
    ac_rfl

theorem timesZ_order (k : Nat) (f : Jet) : (timesZ k f).order=f.order := by
  induction k with
  | zero => rfl
  | succ k ih => rw [timesZ];simp [order,unitMul,ih]

/-- Clear the z powers in a polynomial-coefficient operator of order J.
The common denominator for nonempty rows is
Z(w)^(length xs-1) (4w)^J. -/
def clearRows (J : Nat) : Rows → Jet
  | [] => .scale 0 (.var 0)
  | p::ps => .add (timesZ ps.length (row p J)) (clearRows J ps)

theorem clearRows_order (J : Nat) (xs : Rows) : (clearRows J xs).order ≤ J := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [clearRows,order,timesZ_order,row_order]
    omega

def symbol (xs : Rows) (J : Nat) : List Int := (xs.map fun p => entry p J).reverse

private theorem value_snoc (p : List Int) (c : Int) (n : Nat) :
    value (p++[c]) n=value p n + (n:Int)^p.length*c := by
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    rw [List.cons_append,value,value,ih,List.length_cons,Int.pow_succ]
    grind

/-- The order-J coefficient, obtained by setting lower jets to zero. -/
theorem clearRows_symbol (J : Nat) (xs : Rows) (w : Nat) (y : Nat → Int)
    (h : ∀ i, i<J → y i=0) :
    eval w y (clearRows J xs) =
      value (symbol xs J) (Z w) * ((-(1+(w:Int)))^J * y J) := by
  induction xs with
  | nil => simp [clearRows,eval,symbol,value]
  | cons p ps ih =>
    rw [clearRows,eval,timesZ_eval,row_top _ _ _ _ h,ih]
    have hs : symbol (p::ps) J=symbol ps J ++ [entry p J] := by
      simp [symbol]
    have hl : (symbol ps J).length=ps.length := by simp [symbol]
    rw [hs,value_snoc,hl]
    grind

/-- The top row at infinitely many positive integer chart coordinates is nonzero. -/
theorem clearRows_nonzero (J : Nat) (xs : Rows) (ht : Top xs J) (K : Nat) :
    ∃ w : Nat, K<w ∧ eval w (fun i => if i=J then 1 else 0) (clearRows J xs) ≠ 0 := by
  let w := K + norm (symbol xs J) + 1
  have hl : w ≤ Z w := by
    unfold Z
    rw [Nat.pow_succ,Nat.pow_one]
    have h1 := Nat.le_mul_of_pos_right (1+w) (by omega : 0 < 1+w)
    have h2 := Nat.le_mul_of_pos_left ((1+w)*(1+w)) (by decide : 0<24)
    omega
  have hp : ∃ c ∈ symbol xs J, c≠0 := by
    obtain ⟨p,hp,he⟩ := ht.1
    exact ⟨entry p J,List.mem_reverse.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩),he⟩
  have hsym := above_roots _ hp (Z w) (by omega)
  refine ⟨w,by omega,?_⟩
  rw [clearRows_symbol _ _ _ _ (fun i hi => if_neg (by omega)),if_pos rfl,Int.mul_one]
  apply Int.mul_ne_zero hsym
  exact Int.pow_ne_zero (by omega)

/-- X acting on the denominator T^j for T=4w.
This recursion is the ordinary Leibniz rule with XT=2T. -/
def poleX (w : Int) : Nat → Int
  | 0 => 0
  | j+1 => poleX w j * (4*w) + (4*w)^j * (2*(4*w))

theorem poleX_eq (w : Int) (j : Nat) :
    poleX w j = 2*(j:Int)*(4*w)^j := by
  induction j with
  | zero => simp [poleX]
  | succ j ih => rw [poleX,ih,Int.pow_succ,Int.natCast_succ]; grind

/-- Cross multiplication of the ordinary quotient rule for
-(1+w)/T times X(Q_j / T^j), with no division or sign assumptions.
The right side contains the full quotient-rule numerator. -/
theorem quotient_rule (w : Int) (j : Nat) (y : Nat → Int) :
    eval w y (Q (j+1)) * (4*w)^j =
      -(1+w)*(eval w y (Q j).X * (4*w)^j - eval w y (Q j)*poleX w j) := by
  rw [eval_Q_next,poleX_eq]
  grind

/-- On z = 1/Z(w) the denominator satisfies
(1+w) X Z = (4w) Z. This checks the factor in E_z=-(1+w) X/(4w). -/
theorem coordinate_factor (w : Int) :
    (1+w)*(2*w*(24*(2*(1+w)))) = (4*w)*(24*(1+w)^2) := by
  grind

/-- Evaluate an ordinary polynomial in X on the supplied jets. -/
def linear (y : Nat → Int) : List Int → Int
  | [] => 0
  | c::p => c*y 0 + linear (fun i => y (i+1)) p

def byPower (w : Int) (y : Nat → Int) : Rows → Int
  | [] => 0
  | p::ps => linear y p + w * byPower w y ps

private theorem linear_plus (y : Nat → Int) (p q : List Int) :
    linear y (plus p q) = linear y p + linear y q := by
  induction p generalizing y q with
  | nil => simp [plus,linear]
  | cons c p ih =>
    cases q with
    | nil => simp [plus,linear]
    | cons e q => rw [plus,linear,linear,linear,ih]; grind

private theorem linear_scale (y : Nat → Int) (p : List Int) (c : Int) :
    linear y (p.map (c*·)) = c * linear y p := by
  induction p generalizing y with
  | nil => simp [linear]
  | cons e p ih => rw [List.map_cons,linear,linear,ih];grind

private theorem byPower_merge (w : Int) (y : Nat → Int) (xs ys : Rows) :
    byPower w y (merge xs ys) = byPower w y xs + byPower w y ys := by
  induction xs generalizing ys with
  | nil => simp [merge,byPower]
  | cons p xs ih =>
    cases ys with
    | nil => simp [merge,byPower]
    | cons q ys => rw [merge,byPower,byPower,byPower,linear_plus,ih]; grind

private theorem byPower_scale (w : Int) (y : Nat → Int) (xs : Rows) (c : Int) :
    byPower w y (xs.map fun p => p.map (c*·)) = c * byPower w y xs := by
  induction xs with
  | nil => simp [byPower]
  | cons p xs ih =>
    rw [List.map_cons,byPower,byPower,linear_scale,ih]
    grind

private theorem linear_var (y : Nat → Int) (i : Nat) :
    linear y (List.replicate i 0 ++ [1]) = y i := by
  induction i generalizing y with
  | zero => simp [linear]
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,linear,ih,Int.zero_mul,Int.zero_add]

/-- Convert a polynomial in w and the jets to the coefficient rows of
sum w^t B_t(X) in standard order. -/
def rows : Jet → Rows
  | .var i => [List.replicate i 0 ++ [1]]
  | .add f g => merge f.rows g.rows
  | .scale c f => f.rows.map fun p => p.map (c*·)
  | .wmul f => [] :: f.rows

theorem rows_correct (f : Jet) (w : Int) (y : Nat → Int) :
    byPower w y f.rows=eval w y f := by
  induction f with
  | var i => rw [rows,byPower,byPower,linear_var,Int.mul_zero,Int.add_zero,eval]
  | add f g ihf ihg => rw [rows,byPower_merge,ihf,ihg,eval]
  | scale c f ih => rw [rows,byPower_scale,ih,eval]
  | wmul f ih => rw [rows,byPower,linear,Int.zero_add,ih,eval]

private theorem linear_zero (p : List Int) (h : ¬ ∃ c ∈ p, c ≠ 0) (y : Nat → Int) :
    linear y p=0 := by
  induction p generalizing y with
  | nil => rfl
  | cons c p ih =>
    have hc : c=0 := Classical.byContradiction fun e => h ⟨c,List.mem_cons_self,e⟩
    have hp : ¬ ∃ e ∈ p, e ≠ 0 := by
      rintro ⟨e,he,he'⟩
      exact h ⟨e,List.mem_cons_of_mem _ he,he'⟩
    rw [linear,hc,Int.zero_mul,Int.zero_add,ih hp]

/-- Remove the common power of w, retaining a nonzero constant row. -/
theorem primitive (xs : Rows) (w : Int) (y : Nat → Int) (h : byPower w y xs ≠ 0) :
    ∃ (s : Nat) (p : List Int) (ps : Rows), (∃ c ∈ p, c ≠ 0) ∧
      ∀ (u : Int) (v : Nat → Int), byPower u v xs = u^s * byPower u v (p::ps) := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons a xs ih =>
    by_cases ha : ∃ c ∈ a, c ≠ 0
    · exact ⟨0,a,xs,ha,fun u v => by rw [Int.pow_zero,Int.one_mul]⟩
    rw [byPower,linear_zero a ha,Int.zero_add] at h
    obtain ⟨s,p,ps,hp,e⟩ := ih (fun he => h (by rw [he,Int.mul_zero]))
    refine ⟨s+1,p,ps,hp,fun u v => ?_⟩
    rw [byPower,linear_zero a ha,Int.zero_add,e u v,Int.pow_succ]
    ac_rfl

private def partialValue (p : List Int) (b : Nat → Int) : Nat → Int
  | 0 => entry p 0 * b 0
  | j+1 => partialValue p b j + entry p (j+1) * b (j+1)

private theorem partial_cons (c : Int) (p : List Int) (b : Nat → Int) (J : Nat) :
    partialValue (c::p) b (J+1) =
      c*b 0 + partialValue p (fun i => b (i+1)) J := by
  induction J with
  | zero => rfl
  | succ j ih =>
    rw [partialValue,ih,partialValue,entry,Int.add_assoc]

private theorem partial_full (p : List Int) (b : Nat → Int) (J : Nat)
    (h : ∀ i, J<i → entry p i=0) : partialValue p b J = linear b p := by
  induction p generalizing J b with
  | nil =>
    induction J with
    | zero => simp [partialValue,entry,linear]
    | succ j ih => rw [partialValue,entry,Int.zero_mul,Int.add_zero,ih (by intros; rfl)]
  | cons c p ih =>
    cases J with
    | zero =>
      have hp : ∀ i, entry p i=0 := fun i => h (i+1) (Nat.succ_pos i)
      have hh := ih (fun i => b (i+1)) 0 (fun i _ => hp i)
      rw [partialValue,hp,Int.zero_mul] at hh
      rw [linear,← hh,Int.add_zero,partialValue,entry]
    | succ J =>
      rw [partial_cons,linear,ih _ J (fun i hi => h (i+1) (by omega))]

/-- Old jets b_i/M and new jets y_i are related by
Q_i(w,y)/(4w)^i = b_i/M. This predicate is a cross product so the
identities hold over integers before division. -/
def Related (J : Nat) (w M : Int) (y b : Nat → Int) :=
  ∀ i, i≤J → eval w y (Q i) * M = (4*w)^i * b i

private theorem row_scaled (p : List Int) (J : Nat) (w M : Int) (y b : Nat → Int)
    (h : Related J w M y b) :
    eval w y (row p J)*M = (4*w)^J * partialValue p b J := by
  induction J with
  | zero =>
    rw [row,eval,Int.mul_assoc,h 0 (Nat.le_refl _),partialValue]
    ac_rfl
  | succ j ih =>
    have he := ih (fun i hi => h i (by omega))
    rw [row,eval,eval,eval,eval,partialValue]
    calc
      _ = 4*w * (eval w y (row p j)*M) +
          entry p (j+1) * (eval w y (Q (j+1))*M) := by grind
      _ = _ := by rw [he,h (j+1) (Nat.le_refl _),Int.pow_succ]; grind

/-- The old operator evaluated at z=1/D on jets b, multiplied by
D^(length xs-1). This is homogenized Horner evaluation in z. -/
def reciprocal (D : Int) (b : Nat → Int) : Rows → Int
  | [] => 0
  | p::ps => D^ps.length * linear b p + reciprocal D b ps

theorem clearRows_scaled (J : Nat) (xs : Rows) (w : Nat) (M : Int) (y b : Nat → Int)
    (h : Related J w M y b) (ht : ∀ p ∈ xs, ∀ i, J<i → entry p i=0) :
    eval w y (clearRows J xs)*M = (4*(w:Int))^J * reciprocal (Z w) b xs := by
  induction xs with
  | nil => simp [clearRows,eval,reciprocal]
  | cons p ps ih =>
    have he := row_scaled p J w M y b h
    rw [partial_full _ _ _ (ht p List.mem_cons_self)] at he
    rw [clearRows,eval,timesZ_eval,Int.add_mul,Int.mul_assoc,he,
      ih (fun q hq => ht q (List.mem_cons_of_mem _ hq)),reciprocal,Int.mul_add]
    ac_rfl

/-- The old jets can always be represented with the common denominator
(4w)^J. This keeps the cross-product rule applicable to arbitrary new
integer jet data. -/
theorem related_exists (J : Nat) (w : Int) (y : Nat → Int) :
    Related J w ((4*w)^J) y (fun i => (4*w)^(J-i)*eval w y (Q i)) := by
  intro i hi
  rw [← Int.mul_assoc,← Int.pow_add,Nat.add_sub_of_le hi,Int.mul_comm]

end Jet

open Jet (Z byPower eval reciprocal clearRows Related)

/-- The source is in z-Euler normal form of order J. After clearing
denominators, w^s is the common factor removed to leave a nonzero
constant polynomial in the new Euler operator X. -/
structure Certificate (xs : Rows) (J s : Nat) (p : List Int) (ps : Rows) : Prop where
  source : Top xs J
  head : ∃ c ∈ p, c ≠ 0
  polynomial : ∀ (w : Int) (y : Nat → Int),
    eval w y (clearRows J xs) = w^s * byPower w y (p::ps)
  identity : ∀ (w : Nat) (M : Int) (y b : Nat → Int), Related J w M y b →
    ((w:Int)^s * byPower w y (p::ps)) * M =
      (4*(w:Int))^J * reciprocal (Z w) b xs

/-- The pullback of any nonzero Euler expression has a nonzero primitive
row at w=0. No assumption on the function being differentiated occurs. -/
theorem pullback (x : EulerOp) (hx : x.nonzeroOp) :
    ∃ (J s : Nat) (p : List Int) (ps : Rows), Certificate (normalize x) J s p ps := by
  obtain ⟨J,hJ⟩ := top_exists x hx
  obtain ⟨w,_,hw⟩ := Jet.clearRows_nonzero J (normalize x) hJ 0
  rw [← Jet.rows_correct] at hw
  obtain ⟨s,p,ps,hp,he⟩ := Jet.primitive _ _ _ hw
  have hpoly (u : Int) (y : Nat → Int) :
      eval u y (clearRows J (normalize x)) = u^s * byPower u y (p::ps) :=
    (Jet.rows_correct _ u y).symm.trans (he u y)
  refine ⟨J,s,p,ps,hJ,hp,hpoly,?_⟩
  intro u M y b hr
  rw [← hpoly]
  exact Jet.clearRows_scaled _ _ _ _ _ _ hr hJ.2

/-- At any positive integer chart coordinate with integer data representing
the jets, a zero of the old expression gives a zero of the new one. -/
theorem Certificate.transfer {xs : Rows} {J s : Nat} {p : List Int} {ps : Rows}
    (h : Certificate xs J s p ps) (w : Nat) (M : Int) (y b : Nat → Int)
    (hw : 0<w) (hM : M ≠ 0) (hr : Related J w M y b)
    (he : reciprocal (Z w) b xs = 0) : byPower w y (p::ps) = 0 := by
  have hh := h.identity w M y b hr
  rw [he,Int.mul_zero] at hh
  have ht := (Int.mul_eq_zero.mp hh).resolve_right hM
  exact (Int.mul_eq_zero.mp ht).resolve_left
    (Int.pow_ne_zero (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hw)))

/-- The starting recurrence and all finite normal-order and pullback
calculations are combined here. Analytic substitution of an actual
function and asymptotic coefficient comparison remain separate steps. -/
theorem prec_pullback (a : CountSeq) (hp : PRec a) :
    ∃ (xs : Rows) (J s : Nat) (p : List Int) (ps : Rows),
      (∀ n : Nat, run xs (EulerOp.coeffs a) n = 0) ∧ Certificate xs J s p ps := by
  obtain ⟨x,hx,hzero⟩ := prec_euler a hp
  obtain ⟨J,s,p,ps,h⟩ := pullback x hx
  exact ⟨normalize x,J,s,p,ps,fun n => (normalize_correct _ _ n).trans (hzero n),h⟩

end UnitRuns.Chart

/-! ## Corner inequalities for the three specified field elements -/

namespace UnitRuns

/-- A triple (a,b,c) denotes (a + b√57)/c. All comparisons below
include proofs that the denominators are positive. -/
structure Surd where
  a : Int
  b : Int
  c : Int

namespace Surd

def rat (a c : Int) : Surd := ⟨a,0,c⟩

def prod (x y : Surd) : Surd :=
  ⟨x.a*y.a + 57*x.b*y.b, x.a*y.b + x.b*y.a, x.c*y.c⟩

def plus (x y : Surd) : Surd :=
  ⟨x.a*y.c + x.c*y.a, x.b*y.c + x.c*y.b, x.c*y.c⟩

/-- Decide positivity of a+b√57 by signs, squaring only opposite signs. -/
def pos (a b : Int) : Prop :=
  if 0 < b then 0 ≤ a ∨ a*a < 57*b*b
  else 0 < a ∧ 57*b*b < a*a

instance (a b : Int) : Decidable (pos a b) := by unfold pos; infer_instance

def lt (x y : Surd) : Prop :=
  0 < x.c ∧ 0 < y.c ∧ pos (y.a*x.c - x.a*y.c) (y.b*x.c - x.b*y.c)

instance (x y : Surd) : Decidable (lt x y) := by unfold lt; infer_instance

def eqv (x y : Surd) : Prop :=
  0 < x.c ∧ 0 < y.c ∧ x.a*y.c = y.a*x.c ∧ x.b*y.c = y.b*x.c

instance (x y : Surd) : Decidable (eqv x y) := by unfold eqv; infer_instance

end Surd

namespace Corner

open Surd

def p0 : Surd := ⟨27743211,-2653169,2572125⟩

def g : Surd :=
  ⟨-207536673514163348237964912,27558172209835443153768272,
   51117242990100064463953125⟩

def b2 : Surd :=
  ⟨-541187277877213519603980479930589645257,
   71682032974708781453250782039169482149,
   401164432730299364609250343296000000⟩

def C : Int := 9

theorem p0_interval : lt (rat 299 100) p0 ∧ lt p0 (rat 301 100) := by decide
theorem g_interval : lt (rat 102 10000) g ∧ lt g (rat 103 10000) := by decide
theorem b2_interval : lt (rat 50 100000) b2 ∧ lt b2 (rat 51 100000) := by decide

/-- The two strict margins for the three stated triples. -/
theorem margins :
    lt (prod (rat (C*C) 1) b2) (prod (rat 2 1) (prod p0 p0)) ∧
    lt (prod (rat C 1) b2) g := by decide

def inner : Surd := ⟨-11,1,8⟩
def outer : Surd := ⟨-11,-1,8⟩

theorem roots :
    eqv (plus inner outer) (rat (-11) 4) ∧
    eqv (prod inner outer) (rat 1 1) ∧
    lt (rat (-4) 1) outer ∧ lt outer (rat (-1) 1) ∧
    lt (rat (-1) 1) inner ∧ lt inner (rat 0 1) := by decide

/-- Numerator identity for the critical symbol at X=x/y, with common
denominator 3*y*(4*y+x). -/
theorem symbol_split (x y : Int) :
    2*x*(4*y+x)-5*x*y = 3*x*y+2*x*x := by grind

/-- With product 1, the equation for the sum s=x/y of the two
multipliers factors after clearing denominators. -/
theorem pair_factor (x y : Int) :
    (2*x-2*y)*(17*y+4*x)-5*y*(4*x+2*y) =
    2*(x-2*y)*(4*x+11*y) := by grind

/-- The interpolation identity left after cancelling d(u)d(v). -/
theorem wall_identity (u v b m n : Int) :
    (u-b)*(m+n*v) - (v-b)*(m+n*u) + (v-u)*(m+n*b) = 0 := by grind

/-- For q=x/y, M=17*y+8*x, the Fourier multiplier contribution
1/3 - Re r(exp(i theta)) has numerator N over 3*y*M. -/
def M (x y : Int) := 17*y + 8*x
def N (x y : Int) := M x y*(y-2*x) + 5*y*(4*x+y)

theorem coercive_identity (x y : Int) :
    C*N x y - 6*M x y*(y-x) = 96*(y-x)*(y+x) := by
  unfold C N M
  grind

/-- The per-direction lower bound (2/C)*(1-q) after clearing
the positive denominator 3*y*M. -/
theorem coercive (x y : Int) (hy : 0 < y) (lo : -y ≤ x) (hi : x ≤ y) :
    C = 9 ∧ 0 < M x y ∧ 6*M x y*(y-x) ≤ C*N x y := by
  refine ⟨rfl,by unfold M; omega,?_⟩
  have h := coercive_identity x y
  have h0 : 0 ≤ 96*(y-x)*(y+x) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)
  omega

end Corner
end UnitRuns

/-! ## Root, wave, residual, and pairing certificates -/

namespace UnitRuns.Extract
open Surd

def reduce (x : Surd) : Surd :=
  let g := Int.ofNat (Nat.gcd x.a.natAbs (Nat.gcd x.b.natAbs x.c.natAbs))
  if g = 0 then x else ⟨x.a / g, x.b / g, x.c / g⟩

instance : Neg Surd := ⟨fun x => ⟨-x.a,-x.b,x.c⟩⟩
instance : Add Surd := ⟨fun a b => reduce (plus a b)⟩
instance : Mul Surd := ⟨fun a b => reduce (prod a b)⟩
instance : Sub Surd := ⟨fun x y => x + (-y)⟩

def reciprocal (x : Surd) : Surd :=
  let t := x.a*x.a - 57*x.b*x.b
  if x.c = 0 then ⟨0,0,0⟩ else if t < 0 then ⟨-x.a*x.c,x.b*x.c,-t⟩ else ⟨x.a*x.c,-x.b*x.c,t⟩

structure Jet where
  u : Surd
  v : Surd
  w : Surd
  z : Surd

def const (a : Surd) : Jet := ⟨a,rat 0 1,rat 0 1,rat 0 1⟩
def integer (i : Int) : Jet := const (rat i 1)

instance : Add Jet := ⟨fun x y => ⟨x.u+y.u,x.v+y.v,x.w+y.w,x.z+y.z⟩⟩
instance : Neg Jet := ⟨fun x => ⟨-x.u,-x.v,-x.w,-x.z⟩⟩
instance : Sub Jet := ⟨fun x y => x + (-y)⟩
instance : Mul Jet := ⟨fun x y =>
  ⟨x.u*y.u, x.u*y.v+x.v*y.u,
    x.u*y.w+x.v*y.v+x.w*y.u,
    x.u*y.z+x.v*y.w+x.w*y.v+x.z*y.u⟩⟩

def inv (x : Jet) : Jet :=
  let a := reduce (reciprocal x.u)
  let b := -a*(x.v*a)
  let c := -a*(x.v*b+x.w*a)
  let d := -a*(x.v*c+x.w*b+x.z*a)
  ⟨a,b,c,d⟩

instance : Div Jet := ⟨fun x y => x * inv y⟩

def x : Jet := ⟨rat 1 1,rat 1 1,rat 0 1,rat 0 1⟩
def y := integer 1
def z := inv x

def symbol (a : Jet) : Jet :=
  (integer 3*a + integer 2*a*a)/(integer 3*(integer 4+a))

def ell (u v : Jet) : Jet :=
  const (rat (-3) 2)*(integer 1 + const (rat 1 6)*u*v - symbol u - symbol v)-u-v

def newton (u v b : Jet) : Jet :=
  b - (b*b-ell u v*b+u*v)/(integer 2*b-ell u v)

def root (u v : Jet) : Jet :=
  newton u v (newton u v (const Corner.outer))

def same (a b : Jet) : Prop :=
  eqv a.u b.u ∧ eqv a.v b.v ∧ eqv a.w b.w ∧ eqv a.z b.z

instance (a b : Jet) : Decidable (same a b) := by unfold same; infer_instance

def d0 (u : Jet) := u / (integer 1 + const (rat 1 4)*u)

def F (u v : Jet) := d0 u * (u-root u v)

def reflect (u v : Jet) := d0 u * d0 v * (v-u) / d0 (root u v)

def scale := inv (F y y * F y y * F y y)

structure Wave where
  w : Jet
  X : Jet
  Y : Jet

def normal (u v w : Jet) (sgn : Int) : Wave :=
  ⟨integer sgn * scale * F u v * F u w * F v w, u, inv w⟩

def left (u v w : Jet) (sgn : Int) : Wave :=
  ⟨integer sgn * scale * reflect u v * F u w * F v w, (u*v)/root u v, inv w⟩

def right (u v w : Jet) (sgn : Int) : Wave :=
  ⟨integer sgn * scale * F u v * F u w * reflect v w, u, inv (root v w)⟩

def phi : List Wave :=
  [normal x y z 1, normal y z x 1, normal z x y 1,
   normal y x z (-1), normal z y x (-1), normal x z y (-1),
   left x y z 1, left y z x 1, left x z y (-1),
   right x y z 1, right z x y 1, right y x z (-1)]

def p0Sum : List Wave → Surd
  | [] => rat 0 1
  | a::l => a.w.z + p0Sum l

def linear (a : Jet) := const (rat 2 3)*a

def pole (a : Jet) := const (rat (-5) 3)*a/(integer 4+a)

def eLeft (a : Wave) : List Wave :=
  let w := inv a.Y
  [⟨a.w*linear w, a.X, integer 0⟩, ⟨a.w*pole w, a.X, const (rat (-1) 4)⟩]

def eRight (a : Wave) : List Wave :=
  let w := a.Y/a.X
  [⟨a.w*linear w, integer 0, a.Y⟩, ⟨a.w*pole w, const (rat (-1) 4)*a.Y, a.Y⟩]

def errorTerms : List Wave :=
  eLeft (left x y z 1) ++ eLeft (left y z x 1) ++ eLeft (left x z y (-1)) ++
  eRight (right x y z 1) ++ eRight (right z x y 1) ++ eRight (right y x z (-1))

def swap (a : Wave) : Wave := ⟨a.w,a.Y,a.X⟩
def tailTerm (a : Wave) : Wave := ⟨a.w/(integer 1-a.X),a.X,a.Y⟩

/-- Product of a series in s alone and one in h alone. -/
structure Grid where
  u : Jet
  v : Jet
  w : Jet
  z : Jet

def tensor (x y : Jet) : Grid :=
  ⟨const x.u*y,const x.v*y,const x.w*y,const x.z*y⟩

/-- Divide A(s,h) by 1-X(s)U(h) via the four ascending s orders. -/
def divideGrid (a : Grid) (X U : Jet) : Grid :=
  let t := inv (integer 1 - const X.u*U)
  let b := const X.v*U
  let c := const X.w*U
  let d := const X.z*U
  let y0 := a.u*t
  let y1 := (a.v + b*y0)*t
  let y2 := (a.w + b*y1 + c*y0)*t
  let y3 := (a.z + b*y2 + c*y1 + d*y0)*t
  ⟨y0,y1,y2,y3⟩

def pair (a b : Wave) : Surd :=
  (divideGrid (divideGrid (tensor a.w b.w) a.X b.X) a.Y b.Y).z.z

def row (a : Wave) : List Wave → Surd
  | [] => rat 0 1
  | b::t => pair a b + row a t

def pairing : List Wave → List Wave → Surd
  | [], _ => rat 0 1
  | a::l,v => row a v + pairing l v

set_option maxHeartbeats 6000000 in
theorem origin : eqv (p0Sum phi) Corner.p0 := by decide +kernel

def rootCheck (u v : Jet) : Prop :=
  let b := root u v
  let a := (u*v)/b
  eqv b.u Corner.outer ∧ eqv a.u Corner.inner ∧
    same (a*b) (u*v) ∧ same (a+b) (ell u v) ∧
    same (symbol a + symbol b) (symbol u + symbol v)

instance (u v : Jet) : Decidable (rootCheck u v) := by
  unfold rootCheck; dsimp only; infer_instance

set_option maxHeartbeats 3000000 in
theorem roots_correct :
    rootCheck x y ∧ rootCheck x z ∧ rootCheck y z ∧ rootCheck y y ∧
    rootCheck y x ∧ rootCheck z x ∧ rootCheck z y := by decide +kernel
deriving instance DecidableEq for Surd
deriving instance DecidableEq for Jet
deriving instance DecidableEq for Wave

/- The following finite tables serve only as rewrite witnesses.
Every entry is checked from the jet formulas above. -/

def p00 : Wave := ⟨⟨⟨1,0,1⟩,⟨247,-5,95⟩,⟨361611,-15893,162450⟩,⟨1490531,-114511,2572125⟩⟩,⟨⟨1,0,1⟩,⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,1⟩,⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def p01 : Wave := ⟨⟨⟨1,0,1⟩,⟨-247,5,190⟩,⟨269955,-7373,162450⟩,⟨-31006005,1024763,15432750⟩⟩,⟨⟨1,0,1⟩,⟨-1,0,1⟩,⟨1,0,1⟩,⟨-1,0,1⟩⟩,⟨⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def p02 : Wave := ⟨⟨⟨1,0,1⟩,⟨-247,5,190⟩,⟨243963,-3893,162450⟩,⟨-24830853,199403,15432750⟩⟩,⟨⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,1⟩,⟨-1,0,1⟩,⟨1,0,1⟩,⟨-1,0,1⟩⟩⟩
def p03 : Wave := ⟨⟨⟨-1,0,1⟩,⟨-247,5,190⟩,⟨-29385,1549,81225⟩,⟨37145,5003,2572125⟩⟩,⟨⟨1,0,1⟩,⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def p04 : Wave := ⟨⟨⟨-1,0,1⟩,⟨247,-5,95⟩,⟨-783981,24443,162450⟩,⟨58887213,-2259493,7716375⟩⟩,⟨⟨1,0,1⟩,⟨-1,0,1⟩,⟨1,0,1⟩,⟨-1,0,1⟩⟩,⟨⟨1,0,1⟩,⟨-1,0,1⟩,⟨1,0,1⟩,⟨-1,0,1⟩⟩⟩
def p05 : Wave := ⟨⟨⟨-1,0,1⟩,⟨-247,5,190⟩,⟨-16389,-191,81225⟩,⟨243257,-22357,2572125⟩⟩,⟨⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,1⟩,⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def p06 : Wave := ⟨⟨⟨0,0,1⟩,⟨57,-7,95⟩,⟨17214,-2038,27075⟩,⟨-6270,17798,7716375⟩⟩,⟨⟨1,0,1⟩,⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨-741,-17,2280⟩,⟨3249,-43,81225⟩,⟨-185193,-7229,23149125⟩⟩⟩
def p07 : Wave := ⟨⟨⟨0,0,1⟩,⟨57,-7,95⟩,⟨-33459,4033,27075⟩,⟨14435535,-1712437,7716375⟩⟩,⟨⟨1,0,1⟩,⟨-1,0,1⟩,⟨1,0,1⟩,⟨-1,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨741,17,2280⟩,⟨-185193,-5189,649800⟩,⟨46853829,1634737,185193000⟩⟩⟩
def p08 : Wave := ⟨⟨⟨0,0,1⟩,⟨-114,14,95⟩,⟨57,-7,95⟩,⟨-919619,119213,2572125⟩⟩,⟨⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩⟩
def p09 : Wave := ⟨⟨⟨0,0,1⟩,⟨57,-7,95⟩,⟨38874,-5030,27075⟩,⟨7059279,-940885,7716375⟩⟩,⟨⟨-11,1,8⟩,⟨-1197,151,1140⟩,⟨3249,-43,81225⟩,⟨-740772,19484,23149125⟩⟩,⟨⟨1,0,1⟩,⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def p10 : Wave := ⟨⟨⟨0,0,1⟩,⟨57,-7,95⟩,⟨-55119,7025,27075⟩,⟨33847284,-4376560,7716375⟩⟩,⟨⟨-11,1,8⟩,⟨1197,-151,1140⟩,⟨-328149,42863,324900⟩,⟨92781693,-12244871,92596500⟩⟩,⟨⟨1,0,1⟩,⟨-1,0,1⟩,⟨1,0,1⟩,⟨-1,0,1⟩⟩⟩
def p11 : Wave := ⟨⟨⟨0,0,1⟩,⟨-114,14,95⟩,⟨57,-7,95⟩,⟨-1876307,245981,2572125⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩,⟨⟨1,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def pList : List Wave := [p00, p01, p02, p03, p04, p05, p06, p07, p08, p09, p10, p11]
set_option maxHeartbeats 6000000 in
theorem pEQ : phi.map swap = pList := by decide +kernel

def e00 : Wave := ⟨⟨⟨0,0,1⟩,⟨114,-14,285⟩,⟨1938,-86,81225⟩,⟨-564870,60106,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨-741,-17,2280⟩,⟨3249,-43,81225⟩,⟨-185193,-7229,23149125⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def e01 : Wave := ⟨⟨⟨0,0,1⟩,⟨-57,7,285⟩,⟨-4218,442,81225⟩,⟨967974,-118574,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨-741,-17,2280⟩,⟨3249,-43,81225⟩,⟨-185193,-7229,23149125⟩⟩,⟨⟨-1,0,4⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def e02 : Wave := ⟨⟨⟨0,0,1⟩,⟨114,-14,285⟩,⟨-34428,4076,81225⟩,⟨9799440,-1126064,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨741,17,2280⟩,⟨-185193,-5189,649800⟩,⟨46853829,1634737,185193000⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def e03 : Wave := ⟨⟨⟨0,0,1⟩,⟨-57,7,285⟩,⟨20463,-2437,81225⟩,⟨-6066111,701941,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨741,17,2280⟩,⟨-185193,-5189,649800⟩,⟨46853829,1634737,185193000⟩⟩,⟨⟨-1,0,4⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def e04 : Wave := ⟨⟨⟨0,0,1⟩,⟨-228,28,285⟩,⟨114,-14,285⟩,⟨-1839238,238426,7716375⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def e05 : Wave := ⟨⟨⟨0,0,1⟩,⟨114,-14,285⟩,⟨-57,7,285⟩,⟨919619,-119213,7716375⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩,⟨⟨-1,0,4⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def e06 : Wave := ⟨⟨⟨0,0,1⟩,⟨-513,67,570⟩,⟨-339435,44993,162450⟩,⟨-5791827,767161,4629825⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨-1197,151,1140⟩,⟨3249,-43,81225⟩,⟨-740772,19484,23149125⟩⟩⟩
def e07 : Wave := ⟨⟨⟨0,0,1⟩,⟨76,-10,57⟩,⟨47025,-6233,16245⟩,⟨7294404,-965522,4629825⟩⟩,⟨⟨11,-1,32⟩,⟨1197,-151,4560⟩,⟨-3249,43,324900⟩,⟨185193,-4871,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨-1197,151,1140⟩,⟨3249,-43,81225⟩,⟨-740772,19484,23149125⟩⟩⟩
def e08 : Wave := ⟨⟨⟨0,0,1⟩,⟨-513,67,570⟩,⟨242820,-32044,81225⟩,⟨-58612929,7751939,9259650⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨1197,-151,1140⟩,⟨-328149,42863,324900⟩,⟨92781693,-12244871,92596500⟩⟩⟩
def e09 : Wave := ⟨⟨⟨0,0,1⟩,⟨76,-10,57⟩,⟨-68685,9083,16245⟩,⟨40271754,-5330582,4629825⟩⟩,⟨⟨11,-1,32⟩,⟨-1197,151,4560⟩,⟨328149,-42863,1299600⟩,⟨-92781693,12244871,370386000⟩⟩,⟨⟨-11,1,8⟩,⟨1197,-151,1140⟩,⟨-328149,42863,324900⟩,⟨92781693,-12244871,92596500⟩⟩⟩
def e10 : Wave := ⟨⟨⟨0,0,1⟩,⟨513,-67,285⟩,⟨-513,67,570⟩,⟨4162615,-551781,3086550⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩⟩
def e11 : Wave := ⟨⟨⟨0,0,1⟩,⟨-152,20,57⟩,⟨76,-10,57⟩,⟨-11443776,1516382,4629825⟩⟩,⟨⟨11,-1,32⟩,⟨0,0,1⟩,⟨57,-11,1900⟩,⟨-57,11,1900⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩⟩
def eList : List Wave := [e00, e01, e02, e03, e04, e05, e06, e07, e08, e09, e10, e11]
set_option maxHeartbeats 6000000 in
theorem eEQ : errorTerms = eList := by decide +kernel

def b00 : Wave := ⟨⟨⟨0,0,1⟩,⟨36,-4,285⟩,⟨-144,80,81225⟩,⟨-159540,7796,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨-741,-17,2280⟩,⟨3249,-43,81225⟩,⟨-185193,-7229,23149125⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def b01 : Wave := ⟨⟨⟨0,0,1⟩,⟨-18,2,285⟩,⟨-954,74,81225⟩,⟨317802,-32170,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨-741,-17,2280⟩,⟨3249,-43,81225⟩,⟨-185193,-7229,23149125⟩⟩,⟨⟨-1,0,4⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def b02 : Wave := ⟨⟨⟨0,0,1⟩,⟨36,-4,285⟩,⟨-10116,1060,81225⟩,⟨2682480,-271504,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨741,17,2280⟩,⟨-185193,-5189,649800⟩,⟨46853829,1634737,185193000⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def b03 : Wave := ⟨⟨⟨0,0,1⟩,⟨-18,2,285⟩,⟨6084,-644,81225⟩,⟨-1688028,172460,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨741,17,2280⟩,⟨-185193,-5189,649800⟩,⟨46853829,1634737,185193000⟩⟩,⟨⟨-1,0,4⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def b04 : Wave := ⟨⟨⟨0,0,1⟩,⟨-72,8,285⟩,⟨36,-4,285⟩,⟨-408764,48924,7716375⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def b05 : Wave := ⟨⟨⟨0,0,1⟩,⟨36,-4,285⟩,⟨-18,2,285⟩,⟨204382,-24462,7716375⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩,⟨⟨-1,0,4⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
def b06 : Wave := ⟨⟨⟨0,0,1⟩,⟨-513,67,570⟩,⟨-339435,44993,162450⟩,⟨-5791827,767161,4629825⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨-1197,151,1140⟩,⟨3249,-43,81225⟩,⟨-740772,19484,23149125⟩⟩⟩
def b07 : Wave := ⟨⟨⟨0,0,1⟩,⟨1083,-143,342⟩,⟨2094351,-277459,194940⟩,⟨620996551,-82247851,37038600⟩⟩,⟨⟨11,-1,32⟩,⟨1197,-151,4560⟩,⟨-3249,43,324900⟩,⟨185193,-4871,23149125⟩⟩,⟨⟨-11,1,8⟩,⟨-1197,151,1140⟩,⟨3249,-43,81225⟩,⟨-740772,19484,23149125⟩⟩⟩
def b08 : Wave := ⟨⟨⟨0,0,1⟩,⟨-513,67,570⟩,⟨242820,-32044,81225⟩,⟨-58612929,7751939,9259650⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨1197,-151,1140⟩,⟨-328149,42863,324900⟩,⟨92781693,-12244871,92596500⟩⟩⟩
def b09 : Wave := ⟨⟨⟨0,0,1⟩,⟨1083,-143,342⟩,⟨-2711661,358969,194940⟩,⟨1534138831,-203169171,37038600⟩⟩,⟨⟨11,-1,32⟩,⟨-1197,151,4560⟩,⟨328149,-42863,1299600⟩,⟨-92781693,12244871,370386000⟩⟩,⟨⟨-11,1,8⟩,⟨1197,-151,1140⟩,⟨-328149,42863,324900⟩,⟨92781693,-12244871,92596500⟩⟩⟩
def b10 : Wave := ⟨⟨⟨0,0,1⟩,⟨513,-67,285⟩,⟨-513,67,570⟩,⟨4162615,-551781,3086550⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩⟩
def b11 : Wave := ⟨⟨⟨0,0,1⟩,⟨-1083,143,171⟩,⟨1083,-143,342⟩,⟨-64725685,8574881,9259650⟩⟩,⟨⟨11,-1,32⟩,⟨0,0,1⟩,⟨57,-11,1900⟩,⟨-57,11,1900⟩⟩,⟨⟨-11,1,8⟩,⟨0,0,1⟩,⟨-57,11,475⟩,⟨57,-11,475⟩⟩⟩
def bList : List Wave := [b00, b01, b02, b03, b04, b05, b06, b07, b08, b09, b10, b11]
set_option maxHeartbeats 6000000 in
theorem bEQ : errorTerms.map tailTerm = bList := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem prow00 : row p00 eList = ⟨23632016005060195383,-3130135905455826011,42870559061250000⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow01 : row p01 eList = ⟨-36511077619384553961,4835990441522170565,42870559061250000⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow02 : row p02 eList = ⟨-605805182288631,78779819218651,595424431406250⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow03 : row p03 eList = ⟨-18682442056903870071,2474543603040303515,42870559061250000⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow04 : row p04 eList = ⟨45080102708298800073,-5970851322383828261,42870559061250000⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow05 : row p05 eList = ⟨-2476945478701533,328128017267113,1786273294218750⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow06 : row p06 eList = ⟨-61874108490263916,8195422227772732,535881988265625⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow07 : row p07 eList = ⟨-107083112338914006,14183520853759102,535881988265625⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow08 : row p08 eList = ⟨427646189929181,-56644394839273,178627329421875⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow09 : row p09 eList = ⟨-3359463933563628385398336,444967876898224773262912,9466156109277789715546875⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow10 : row p10 eList = ⟨-47977872608972057548374936,6361971284136983159456392,9466156109277789715546875⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem prow11 : row p11 eList = ⟨79956300101333662563816,-10590359739970091479288,60293987957183373984375⟩ := by decide +kernel

theorem g_value : eqv (pairing (phi.map swap) errorTerms) Corner.g := by
  rw [pEQ, eEQ]
  change eqv (pairing [p00, p01, p02, p03, p04, p05, p06, p07, p08, p09, p10, p11] eList) Corner.g
  simp only [pairing,prow00, prow01, prow02, prow03, prow04, prow05, prow06, prow07, prow08, prow09, prow10, prow11]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem brow00 : row b00 bList = ⟨-11717319791305425124969554,1563521529825767262434986,971227616811901224815109375⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow01 : row b01 bList = ⟨27311230446235801597550445675,-3617655812227605602707300799,29136828504357036744453281250⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow02 : row b02 bList = ⟨1571745311213825586443587296,-208058438625777101889902624,971227616811901224815109375⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow03 : row b03 bList = ⟨-57747160528135898478379329075,7647862298060708494623301223,14568414252178518372226640625⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow04 : row b04 bList = ⟨-788159356559097862451462,104393177312291331658638,2062054388135671390265625⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow05 : row b05 bList = ⟨34160604360536264492950465,-4524679395909130936528317,61861631644070141707968750⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow06 : row b06 bList = ⟨2377807211098032,-314948817525296,1607645964796875⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow07 : row b07 bList = ⟨-1312638671506291159594142402054854985,173863241587197771873088875077373733,2815189001616135891994739251200000⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow08 : row b08 bList = ⟨69433998376794072,-9196764455478776,1607645964796875⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow09 : row b09 bList = ⟨-9235226276904281796147436853215046835,1223235621415519518121372150789247719,8445567004848407675984217753600000⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow10 : row b10 bList = ⟨-7383033174179416,977906867048632,535881988265625⟩ := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem brow11 : row b11 bList = ⟨43488070228780844063426043572645,-5760135692350633394892293315089,240149198272532065399915200000⟩ := by decide +kernel

theorem b2_value : eqv (pairing (errorTerms.map tailTerm) (errorTerms.map tailTerm)) Corner.b2 := by
  rw [bEQ]
  change eqv (pairing [b00, b01, b02, b03, b04, b05, b06, b07, b08, b09, b10, b11] bList) Corner.b2
  simp only [pairing,brow00, brow01, brow02, brow03, brow04, brow05, brow06, brow07, brow08, brow09, brow10, brow11]
  decide +kernel

/-- All corner quantities here are functions of the twelve waves. The numbers
in the margin calculations are used only as the targets of proved equalities. -/
def computedP := p0Sum phi
def computedG := pairing (phi.map swap) errorTerms
def computedB2 := pairing (errorTerms.map tailTerm) (errorTerms.map tailTerm)

set_option maxHeartbeats 6000000 in
theorem computedP_eq : computedP = Corner.p0 := by decide +kernel

theorem computedG_eq : computedG = Corner.g := by
  unfold computedG
  rw [pEQ,eEQ]
  simp only [pList,pairing,prow00,prow01,prow02,prow03,prow04,prow05,
    prow06,prow07,prow08,prow09,prow10,prow11]
  decide +kernel

theorem computedB2_eq : computedB2 = Corner.b2 := by
  unfold computedB2
  rw [bEQ]
  change pairing [b00,b01,b02,b03,b04,b05,b06,b07,b08,b09,b10,b11] bList = _
  simp only [pairing,brow00,brow01,brow02,brow03,brow04,brow05,
    brow06,brow07,brow08,brow09,brow10,brow11]
  decide +kernel

theorem intervals :
    (lt (rat 299 100) computedP ∧ lt computedP (rat 301 100)) ∧
    (lt (rat 102 10000) computedG ∧ lt computedG (rat 103 10000)) ∧
    lt (rat 50 100000) computedB2 ∧ lt computedB2 (rat 51 100000) := by
  rw [computedP_eq,computedG_eq,computedB2_eq]
  exact ⟨Corner.p0_interval,Corner.g_interval,Corner.b2_interval⟩

theorem strict_margins :
    lt (prod (rat (Corner.C*Corner.C) 1) computedB2)
      (prod (rat 2 1) (prod computedP computedP)) ∧
    lt (prod (rat Corner.C 1) computedB2) computedG := by
  rw [computedP_eq,computedG_eq,computedB2_eq]
  exact Corner.margins

/-- Every wave has the same bulk frequency multiplier through order three. -/
def spectrum (w : Wave) : Jet := symbol w.X + symbol (w.Y/w.X) + symbol (inv w.Y)

/-- The two lost directions of each wave, before cancelling any terms. -/
def raw : List Wave := phi.flatMap (fun a => eLeft a ++ eRight a)

def negative (w : Wave) : Wave := ⟨-w.w,w.X,w.Y⟩

def sameBase (a b : Wave) := decide (a.X = b.X ∧ a.Y = b.Y)

/-- Remove one common spatial base at each step, checking that its
amplitudes sum to zero. The fuel-zero case only accepts an empty list. -/
def cancels : Nat → List Wave → Bool
  | _, [] => true
  | 0, _::_ => false
  | n+1, w::v =>
    decide ((v.filter (sameBase w)).foldl (fun u a => u+a.w) w.w = integer 0) &&
    cancels n (v.filter fun a => !(sameBase w a))

private theorem restorePhi : phi = pList.map swap := by
  rw [← pEQ]
  rfl

set_option maxHeartbeats 6000000 in
theorem common_symbol : phi.all (fun a => decide
    (spectrum a = symbol x + symbol y + symbol z)) = true := by
  rw [restorePhi]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem wall_cancellation :
    cancels 60 (raw ++ errorTerms.map negative) = true := by
  unfold raw
  rw [restorePhi,eEQ]
  decide +kernel

end UnitRuns.Extract

/-! ## Ballot words and maximal runs -/

namespace UnitRuns

abbrev Run (k : Nat) := Fin k × Nat

variable {k : Nat}

def Clean : List (Run k) → Prop
  | [] => True
  | a::as => 0<a.2 ∧ (∀ b ∈ as.head?, a.1≠b.1) ∧ Clean as

def expand : List (Run k) → List (Fin k)
  | [] => []
  | a::as => List.replicate a.2 a.1 ++ expand as

def bad (d : Nat) (rs : List (Run k)) : Nat :=
  (rs.filter (fun a => a.2 % d != 0)).length

def pushLetter (c : Fin k) : List (Run k) → List (Run k)
  | [] => [(c,1)]
  | a::as => if c=a.1 then (c,a.2+1)::as else (c,1)::a::as

def parse : List (Fin k) → List (Run k)
  | [] => []
  | c::cs => pushLetter c (parse cs)

private theorem pushLetter_clean (c : Fin k) (rs : List (Run k)) (h : Clean rs) :
    Clean (pushLetter c rs) := by
  cases rs with
  | nil => simp [pushLetter, Clean]
  | cons a as =>
    rw [pushLetter]
    split
    next e => simp only [Clean] at h; exact ⟨by simp, e.symm ▸ h.2.1, h.2.2⟩
    next e => exact ⟨by simp, by simpa using e, h⟩

theorem parse_clean (w : List (Fin k)) : Clean (parse w) := by
  induction w with
  | nil => trivial
  | cons c cs ih => exact pushLetter_clean c _ ih

private theorem expand_pushLetter (c : Fin k) (rs : List (Run k)) :
    expand (pushLetter c rs) = c::expand rs := by
  cases rs with
  | nil => rfl
  | cons a as =>
    rw [pushLetter]
    split
    next e => simp [expand, e, List.replicate_succ]
    next => rfl

theorem expand_parse (w : List (Fin k)) : expand (parse w) = w := by
  induction w with
  | nil => rfl
  | cons c cs ih => rw [parse, expand_pushLetter, ih]

theorem parse_prefix (c : Fin k) (n : Nat) (hn : 0<n) (w : List (Fin k)) :
    parse (List.replicate n c ++ w) =
      match parse w with
      | [] => [(c,n)]
      | a::as => if c=a.1 then (c,a.2+n)::as else (c,n)::a::as := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero =>
      rw [List.replicate_succ, List.cons_append, parse, List.replicate_zero, List.nil_append]
      cases parse w <;> rfl
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, parse, ih]
      cases parse w with
      | nil => simp [pushLetter]
      | cons a as => by_cases h : c=a.1 <;> simp [h, pushLetter, Nat.add_assoc]

theorem parse_expand (rs : List (Run k)) (h : Clean rs) : parse (expand rs) = rs := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    rw [Clean] at h
    rw [expand, parse_prefix _ _ h.1, ih h.2.2]
    cases as with
    | nil => rfl
    | cons b bs => simp [h.2.1 b (by simp)]

end UnitRuns
namespace UnitRuns

open Classical
abbrev Word (k : Nat) := List (Fin k)
variable {k : Nat}

def Ballot (w : Word k) : Prop :=
  ∀ u v : Word k, w = u ++ v → ∀ i j : Fin k, i<j → u.count j ≤ u.count i

def Rect (m : Nat) (w : Word k) : Prop :=
  Ballot w ∧ ∀ i : Fin k, w.count i=m

def Accept (d b n : Nat) (w : Word k) := Rect n w ∧ bad d (parse w) ≤ b

def words (k : Nat) : Nat → List (Word k)
  | 0 => [[]]
  | n+1 => (List.finRange k).flatMap fun i => (words k n).map (i :: ·)

noncomputable def full (k m : Nat) :=
  (words k (k*m)).filter fun w => decide (Rect m w)

noncomputable def selected (k d b n : Nat) :=
  (words k (k*n)).filter fun w => decide (Accept d b n w)

noncomputable def F (k m : Nat) := (full k m).length
noncomputable def A (k d b n : Nat) := (selected k d b n).length

end UnitRuns
namespace UnitRuns
open Classical
variable {k : Nat}

theorem alphabet_mem (i : Fin k) : i ∈ List.finRange k :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem alphabet_nodup (k : Nat) : (List.finRange k).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · simp [List.mem_map, Fin.succ_ne_zero]
    · simpa [List.Nodup,List.pairwise_map] using ih

theorem flat_length {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ a ∈ l, (f a).length=n) : (l.flatMap f).length=l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,h _ (by simp),
      ih (fun b hb => h b (by simp [hb])),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem words_length (k n : Nat) : (words k n).length=k^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,flat_length _ _ (k^n),List.length_finRange,Nat.pow_succ,Nat.mul_comm]
    intro i _
    simp [ih]

theorem words_nodup (k n : Nat) : (words k n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro i _
      simpa [List.pairwise_map,List.Nodup] using ih
    · apply List.Pairwise.imp _ (alphabet_nodup k)
      intro i j hij u hu v hv
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      simp [hij]

theorem words_mem (n : Nat) (w : Word k) : w ∈ words k n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words,List.mem_flatMap]
    | cons i w => simp [words,List.mem_flatMap,ih,alphabet_mem]

theorem full_mem (m : Nat) (w : Word k) :
    w ∈ full k m ↔ w.length=k*m ∧ Rect m w := by
  simp [full,words_mem]

theorem selected_mem (d b n : Nat) (w : Word k) :
    w ∈ selected k d b n ↔ w.length=k*n ∧ Accept d b n w := by
  simp [selected,words_mem]

theorem full_nodup (k m : Nat) : (full k m).Nodup :=
  List.Nodup.sublist (List.filter_sublist) (words_nodup _ _)

theorem selected_nodup (k d b n : Nat) : (selected k d b n).Nodup :=
  List.Nodup.sublist (List.filter_sublist) (words_nodup _ _)

theorem subset_length {α : Type} {l r : List α} (h : l.Nodup) (g : ∀ a ∈ l, a ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have hr := g a (by simp)
    have hn : r ≠ [] := by intro e; simp [e] at hr
    have hlen : 0 < r.length := by cases r <;> simp_all
    have hh := ih (r:=r.erase a) hl (by
      intro b hb
      have e : b≠a := by rintro rfl;exact ha hb
      exact (List.mem_erase_of_ne e).mpr (g b (by simp [hb])))
    rw [List.length_erase_of_mem hr] at hh
    simp only [List.length_cons];omega

theorem inject_length {α β : Type} (l : List α) (r : List β) (f : α → β)
    (h : l.Nodup) (hm : ∀ a ∈ l, f a ∈ r)
    (hi : ∀ a ∈ l, ∀ b ∈ l, f a=f b → a=b) : l.length ≤ r.length := by
  rw [←List.length_map (as:=l) f]
  apply subset_length
  · rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun a b e he => e (hi _ a _ b he)) h
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact hm a ha

end UnitRuns
namespace UnitRuns

def oddCount (w : Word 3) := bad 2 (parse w)

def Exact (n h : Nat) (w : Word 3) := Rect n w ∧ oddCount w = h

open Classical
noncomputable def layer (n h : Nat) :=
  (words 3 (3*n)).filter fun w => decide (Exact n h w)

noncomputable def E (n h : Nat) := (layer n h).length

end UnitRuns

/-! ## Extracting the two diagonals -/

namespace UnitRuns

/-- The coefficient after retaining a single odd-run layer. -/
noncomputable def exactDiagonal (n cap : Nat) : Nat :=
  ((List.range (cap+1)).map (fun h => if h=cap then E n h else 0)).sum

/-- The extra geometric factor 1/(1-u²) supplies a slack variable q. -/
noncomputable def slackDiagonal (n cap : Nat) : Nat :=
  ((List.range (cap+1)).map (fun h => ((List.range (cap+1)).map
    (fun q => if h+2*q=cap then E n h else 0)).sum)).sum

namespace Diagonal
open Classical

theorem run_parity (rs : List (Run 3)) : bad 2 rs % 2 = (expand rs).length % 2 := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [expand,List.length_append,List.length_replicate]
    unfold bad at ih ⊢
    rw [List.filter_cons]
    split
    · next h => simp at h;rw [List.length_cons];omega
    · next h => simp at h;omega

theorem parity (w : Word 3) : oddCount w % 2 = w.length % 2 := by
  simpa only [expand_parse] using run_parity (parse w)

theorem outside (n h : Nat) (hneq : h % 2 ≠ n % 2) : E n h = 0 := by
  have ht : layer n h = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw e
    have h1 := (words_mem _ _).mp hw
    have h2 := (of_decide_eq_true e).2
    have h3 := parity w
    omega
  rw [E,ht];rfl

theorem absent (l : List Nat) (f : Nat → Nat) (hf : ∀ i ∈ l, f i=0) :
    (l.map f).sum=0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp hf
    rw [List.map_cons,List.sum_cons,h1,ih h2]

theorem unique (l : List Nat) (f : Nat → Nat) (i : Nat) (hn : l.Nodup)
    (hi : i ∈ l) (hf : ∀ j, j≠i → f j=0) : (l.map f).sum=f i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with he|he
    · subst j
      rw [absent _ _ (fun j h => hf j (by rintro rfl;exact hj h)),Nat.add_zero]
    · rw [hf j (by rintro rfl;exact hj he),ih hl he,Nat.zero_add]

theorem inner (n cap h : Nat) (hc : cap%2=n%2) (hh : h ≤ cap) :
    ((List.range (cap+1)).map
      (fun q => if h+2*q=cap then E n h else 0)).sum = E n h := by
  by_cases hp : h%2=n%2
  · let q := (cap-h)/2
    have hq : h+2*q=cap := by unfold q;omega
    rw [unique _ _ q List.nodup_range (List.mem_range.mpr (by omega)) (by
      intro j hj
      exact if_neg (by omega))]
    exact if_pos hq
  · rw [outside n h hp]
    exact absent _ _ (by simp)

theorem sum_join (l : List Nat) (i : Nat) : (l++[i]).sum=l.sum+i := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Nat.add_assoc]

theorem split (w : List (Word 3)) (n b : Nat) :
    (w.filter (fun a => decide (Accept 2 (b+1) n a))).length =
    (w.filter (fun a => decide (Accept 2 b n a))).length +
    (w.filter (fun a => decide (Exact n (b+1) a))).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h1 : Accept 2 (b+1) n a ↔ Accept 2 b n a ∨ Exact n (b+1) a := by
      unfold Accept Exact oddCount
      by_cases h : Rect n a <;> simp [h] <;> omega
    have h2 : Accept 2 b n a → ¬Exact n (b+1) a := by
      rintro ⟨_,h⟩ ⟨_,e⟩
      unfold oddCount at e
      omega
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> grind

theorem cumulative (n cap : Nat) :
    ((List.range (cap+1)).map (E n)).sum = A 3 2 cap n := by
  induction cap with
  | zero =>
    have e : layer n 0 = selected 3 2 0 n := by
      unfold layer selected
      apply List.filter_congr
      intro w _
      apply Bool.eq_iff_iff.mpr
      simp [Accept,Exact,oddCount]
    change ([E n 0] : List Nat).sum = A 3 2 0 n
    simp [E,A,e]
  | succ b ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,sum_join,ih]
    exact (split (words 3 (3*n)) n b).symm

end Diagonal

theorem exact_layer (n cap : Nat) : exactDiagonal n cap = E n cap := by
  rw [exactDiagonal,Diagonal.unique _ _ cap List.nodup_range (List.mem_range.mpr (by omega))
      (fun j hj => if_neg hj)]
  exact if_pos rfl

theorem exact_diagonal (n : Nat) : exactDiagonal n n = E n n := exact_layer n n

theorem slack_of_parity (n cap : Nat) (hc : cap%2=n%2) :
    slackDiagonal n cap = A 3 2 cap n := by
  rw [slackDiagonal,←Diagonal.cumulative]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h hh
  exact Diagonal.inner _ _ _ hc (by have := List.mem_range.mp hh;omega)

theorem slack_shifted (n r : Nat) :
    slackDiagonal n (n+2*r) = A 3 2 (n+2*r) n := slack_of_parity _ _ (by omega)

theorem slack_diagonal (n : Nat) :
    slackDiagonal n n = A 3 2 n n := slack_of_parity _ _ rfl

theorem total_exponent (n h q r : Nat) (he : h+2*q=n+2*r) :
    3*n+h+2*q=4*n+2*r := by omega

end UnitRuns

/-! ## Signed offsets and the parity exception -/

namespace UnitRuns

/-- Negative cutoffs give zero. The exact and cumulative counts use the
literal layer and ballot-word enumerations, respectively. -/
noncomputable def countAt (exact : Bool) (n : Nat) (b : Int) :=
  if b < 0 then 0 else if exact then E n b.toNat else A 3 2 b.toNat n

noncomputable def diagonalAt (exact : Bool) (n : Nat) (b : Int) :=
  if b < 0 then 0 else if exact then exactDiagonal n b.toNat else slackDiagonal n b.toNat

theorem signed_diagonal (exact : Bool) (n : Nat) (r : Int) :
    diagonalAt exact n ((n:Int)+2*r) = countAt exact n ((n:Int)+2*r) := by
  unfold diagonalAt countAt
  split
  · rfl
  · cases exact
    · exact slack_of_parity _ _ (by omega)
    · exact exact_layer _ _

/-- Every surviving frequency after convolution gives the same power
of s. The formal Laurent factor u^(-2r) cancels the whole offset. -/
theorem signed_exponent (n h q : Nat) (r : Int) (he : (h:Int)+2*(q:Int)=(n:Int)+2*r) :
    3*(n:Int)+h+2*q-2*r=4*n := by omega

theorem signed_slack (n h : Nat) (r : Int) (hp : h%2=n%2) :
    (∃ q : Nat, (h:Int)+2*(q:Int)=(n:Int)+2*r) ↔ (h:Int)≤(n:Int)+2*r := by
  constructor
  · rintro ⟨q,hq⟩
    omega
  · intro hle
    exact ⟨(((n:Int)+2*r-h)/2).toNat,by omega⟩

theorem signed_unique (n h a b : Nat) (r : Int)
    (ha : (h:Int)+2*(a:Int)=(n:Int)+2*r) (hb : (h:Int)+2*(b:Int)=(n:Int)+2*r) : a=b := by
  omega

theorem exact_odd_offset (n : Nat) (r : Int) :
    countAt true n ((n:Int)+2*r+1) = 0 := by
  unfold countAt
  split
  · rfl
  · exact Diagonal.outside _ _ (by omega)

theorem consecutive (n h : Nat) :
    A 3 2 (h+1) n = A 3 2 h n + E n (h+1) := by
  exact Diagonal.split _ _ _

theorem cumulative_odd_offset (n : Nat) (r : Int) :
    countAt false n ((n:Int)+2*r+1) = countAt false n ((n:Int)+2*r) := by
  let b := (n:Int)+2*r
  have e := exact_odd_offset n r
  change countAt true n (b+1) = 0 at e
  change countAt false n (b+1) = countAt false n b
  by_cases neg : b+1 < 0
  · simp only [countAt,if_pos neg,if_pos (by omega : b < 0)]
  have he : E n (b+1).toNat = 0 := by simpa [countAt,neg] using e
  by_cases hn : b < 0
  · have eq : (b+1).toNat=0 := by omega
    have z : A 3 2 0 n = E n 0 := by
      rw [←Diagonal.cumulative]
      rfl
    simp only [countAt,if_pos hn,if_neg neg,Bool.false_eq_true,if_false,eq,z]
    rw [eq] at he
    exact he
  · simp only [countAt,if_neg hn,if_neg neg,Bool.false_eq_true,if_false]
    rw [show (b+1).toNat=b.toNat+1 by omega,consecutive]
    rw [show (b+1).toNat=b.toNat+1 by omega] at he
    rw [he,Nat.add_zero]

end UnitRuns

/-! ## Inspection -/

#print UnitRuns.LogSeries.Coeff
#print UnitRuns.LogSeries.applyPoly
#print UnitRuns.LogSeries.Equation
#print UnitRuns.LogSeries.BoundedDegree
#print UnitRuns.LogSeries.Beta
#print UnitRuns.LogSeries.project
#print UnitRuns.LogSeries.First
#print UnitRuns.LogSeries.Triangular
#print UnitRuns.LogSeries.Supported
#print UnitRuns.PRec
#print UnitRuns.EulerOp.nonzeroOp
#print UnitRuns.Corner.g
#print UnitRuns.Corner.b2
#print UnitRuns.Ballot
#print UnitRuns.Rect
#print UnitRuns.oddCount
#print UnitRuns.E
#print UnitRuns.A
#print UnitRuns.countAt
#print UnitRuns.diagonalAt
#check UnitRuns.LogSeries.bounded_log_degree
#check UnitRuns.LogSeries.First.diagonal
#check UnitRuns.LogSeries.quadratic_obstruction
#check UnitRuns.LogSeries.transformed_obstruction
#check UnitRuns.LogSeries.geometric_obstruction
#check UnitRuns.LogSeries.cubic_example
#check UnitRuns.LogSeries.unbounded_obstruction
#check UnitRuns.prec_euler
#check UnitRuns.Chart.prec_pullback
#check UnitRuns.Extract.roots_correct
#check UnitRuns.Extract.wall_cancellation
#check UnitRuns.Extract.common_symbol
#check UnitRuns.Extract.intervals
#check UnitRuns.Extract.strict_margins
#check UnitRuns.Corner.margins
#check UnitRuns.Corner.coercive
#check UnitRuns.slack_diagonal
#check UnitRuns.exact_diagonal
#check UnitRuns.signed_diagonal
#check UnitRuns.signed_exponent
#check UnitRuns.exact_odd_offset
#check UnitRuns.cumulative_odd_offset
#print axioms UnitRuns.LogSeries.Coeff.total_zero
#print axioms UnitRuns.LogSeries.Coeff.total_first
#print axioms UnitRuns.LogSeries.above_roots
#print axioms UnitRuns.LogSeries.polynomial_top
#print axioms UnitRuns.LogSeries.finite_prefix
#print axioms UnitRuns.LogSeries.descend_column
#print axioms UnitRuns.LogSeries.propagate
#print axioms UnitRuns.LogSeries.bounded_log_degree
#print axioms UnitRuns.LogSeries.Beta.at_integer
#print axioms UnitRuns.LogSeries.Beta.simple_zero
#print axioms UnitRuns.LogSeries.choose_self
#print axioms UnitRuns.LogSeries.choose_next
#print axioms UnitRuns.LogSeries.Beta.zero_term
#print axioms UnitRuns.LogSeries.Beta.loses_one
#print axioms UnitRuns.LogSeries.Beta.keeps_next
#print axioms UnitRuns.LogSeries.First.lower
#print axioms UnitRuns.LogSeries.First.mono
#print axioms UnitRuns.LogSeries.First.truncate
#print axioms UnitRuns.LogSeries.First.early
#print axioms UnitRuns.LogSeries.First.delay
#print axioms UnitRuns.LogSeries.Coeff.total_one
#print axioms UnitRuns.LogSeries.First.diagonal
#print axioms UnitRuns.LogSeries.First.survives
#print axioms UnitRuns.LogSeries.quadratic_obstruction
#print axioms UnitRuns.LogSeries.Leading.lower
#print axioms UnitRuns.LogSeries.Leading.early
#print axioms UnitRuns.LogSeries.Leading.mix_first
#print axioms UnitRuns.LogSeries.transformed_obstruction
#print axioms UnitRuns.LogSeries.beta_step
#print axioms UnitRuns.LogSeries.beta_rational
#print axioms UnitRuns.LogSeries.geometric_first
#print axioms UnitRuns.LogSeries.geometric_obstruction
#print axioms UnitRuns.LogSeries.cubic_example
#print axioms UnitRuns.LogSeries.find_record
#print axioms UnitRuns.LogSeries.triangular_zero
#print axioms UnitRuns.LogSeries.record_nonzero
#print axioms UnitRuns.LogSeries.record_project
#print axioms UnitRuns.LogSeries.unbounded_obstruction
#print axioms UnitRuns.EulerOp.act_minusIndex
#print axioms UnitRuns.EulerOp.act_polynomial
#print axioms UnitRuns.EulerOp.act_transform
#print axioms UnitRuns.EulerOp.rec_missed
#print axioms UnitRuns.EulerOp.rec_witness
#print axioms UnitRuns.EulerOp.transform_nonzero
#print axioms UnitRuns.EulerOp.kill_zero
#print axioms UnitRuns.EulerOp.kill_high
#print axioms UnitRuns.EulerOp.kill_nonzero
#print axioms UnitRuns.EulerOp.homogeneous
#print axioms UnitRuns.prec_euler
#print axioms UnitRuns.Chart.value_plus
#print axioms UnitRuns.Chart.value_scale
#print axioms UnitRuns.Chart.run_merge
#print axioms UnitRuns.Chart.run_scale
#print axioms UnitRuns.Chart.run_up
#print axioms UnitRuns.Chart.run_move
#print axioms UnitRuns.Chart.normalize_correct
#print axioms UnitRuns.Chart.entry_zero
#print axioms UnitRuns.Chart.value_zero
#print axioms UnitRuns.Chart.run_zero
#print axioms UnitRuns.Chart.largest
#print axioms UnitRuns.Chart.top_exists
#print axioms UnitRuns.Chart.Jet.order_X
#print axioms UnitRuns.Chart.Jet.jet_zero
#print axioms UnitRuns.Chart.Jet.X_on_top
#print axioms UnitRuns.Chart.Jet.eval_unitMul
#print axioms UnitRuns.Chart.Jet.order_Q
#print axioms UnitRuns.Chart.Jet.eval_Q_next
#print axioms UnitRuns.Chart.Jet.eval_Q_top
#print axioms UnitRuns.Chart.Jet.row_order
#print axioms UnitRuns.Chart.Jet.row_top
#print axioms UnitRuns.Chart.Jet.timesZ_eval
#print axioms UnitRuns.Chart.Jet.timesZ_order
#print axioms UnitRuns.Chart.Jet.clearRows_order
#print axioms UnitRuns.Chart.Jet.value_snoc
#print axioms UnitRuns.Chart.Jet.clearRows_symbol
#print axioms UnitRuns.Chart.Jet.clearRows_nonzero
#print axioms UnitRuns.Chart.Jet.poleX_eq
#print axioms UnitRuns.Chart.Jet.quotient_rule
#print axioms UnitRuns.Chart.Jet.coordinate_factor
#print axioms UnitRuns.Chart.Jet.linear_plus
#print axioms UnitRuns.Chart.Jet.linear_scale
#print axioms UnitRuns.Chart.Jet.byPower_merge
#print axioms UnitRuns.Chart.Jet.byPower_scale
#print axioms UnitRuns.Chart.Jet.linear_var
#print axioms UnitRuns.Chart.Jet.rows_correct
#print axioms UnitRuns.Chart.Jet.linear_zero
#print axioms UnitRuns.Chart.Jet.primitive
#print axioms UnitRuns.Chart.Jet.partial_cons
#print axioms UnitRuns.Chart.Jet.partial_full
#print axioms UnitRuns.Chart.Jet.row_scaled
#print axioms UnitRuns.Chart.Jet.clearRows_scaled
#print axioms UnitRuns.Chart.Jet.related_exists
#print axioms UnitRuns.Chart.pullback
#print axioms UnitRuns.Chart.Certificate.transfer
#print axioms UnitRuns.Chart.prec_pullback
#print axioms UnitRuns.Corner.p0_interval
#print axioms UnitRuns.Corner.g_interval
#print axioms UnitRuns.Corner.b2_interval
#print axioms UnitRuns.Corner.margins
#print axioms UnitRuns.Corner.roots
#print axioms UnitRuns.Corner.symbol_split
#print axioms UnitRuns.Corner.pair_factor
#print axioms UnitRuns.Corner.wall_identity
#print axioms UnitRuns.Corner.coercive_identity
#print axioms UnitRuns.Corner.coercive
#print axioms UnitRuns.Extract.origin
#print axioms UnitRuns.Extract.roots_correct
#print axioms UnitRuns.Extract.pEQ
#print axioms UnitRuns.Extract.eEQ
#print axioms UnitRuns.Extract.bEQ
#print axioms UnitRuns.Extract.prow00
#print axioms UnitRuns.Extract.prow01
#print axioms UnitRuns.Extract.prow02
#print axioms UnitRuns.Extract.prow03
#print axioms UnitRuns.Extract.prow04
#print axioms UnitRuns.Extract.prow05
#print axioms UnitRuns.Extract.prow06
#print axioms UnitRuns.Extract.prow07
#print axioms UnitRuns.Extract.prow08
#print axioms UnitRuns.Extract.prow09
#print axioms UnitRuns.Extract.prow10
#print axioms UnitRuns.Extract.prow11
#print axioms UnitRuns.Extract.g_value
#print axioms UnitRuns.Extract.brow00
#print axioms UnitRuns.Extract.brow01
#print axioms UnitRuns.Extract.brow02
#print axioms UnitRuns.Extract.brow03
#print axioms UnitRuns.Extract.brow04
#print axioms UnitRuns.Extract.brow05
#print axioms UnitRuns.Extract.brow06
#print axioms UnitRuns.Extract.brow07
#print axioms UnitRuns.Extract.brow08
#print axioms UnitRuns.Extract.brow09
#print axioms UnitRuns.Extract.brow10
#print axioms UnitRuns.Extract.brow11
#print axioms UnitRuns.Extract.b2_value
#print axioms UnitRuns.Extract.computedP_eq
#print axioms UnitRuns.Extract.computedG_eq
#print axioms UnitRuns.Extract.computedB2_eq
#print axioms UnitRuns.Extract.intervals
#print axioms UnitRuns.Extract.strict_margins
#print axioms UnitRuns.Extract.restorePhi
#print axioms UnitRuns.Extract.common_symbol
#print axioms UnitRuns.Extract.wall_cancellation
#print axioms UnitRuns.pushLetter_clean
#print axioms UnitRuns.parse_clean
#print axioms UnitRuns.expand_pushLetter
#print axioms UnitRuns.expand_parse
#print axioms UnitRuns.parse_prefix
#print axioms UnitRuns.parse_expand
#print axioms UnitRuns.alphabet_mem
#print axioms UnitRuns.alphabet_nodup
#print axioms UnitRuns.flat_length
#print axioms UnitRuns.words_length
#print axioms UnitRuns.words_nodup
#print axioms UnitRuns.words_mem
#print axioms UnitRuns.full_mem
#print axioms UnitRuns.selected_mem
#print axioms UnitRuns.full_nodup
#print axioms UnitRuns.selected_nodup
#print axioms UnitRuns.subset_length
#print axioms UnitRuns.inject_length
#print axioms UnitRuns.Diagonal.run_parity
#print axioms UnitRuns.Diagonal.parity
#print axioms UnitRuns.Diagonal.outside
#print axioms UnitRuns.Diagonal.absent
#print axioms UnitRuns.Diagonal.unique
#print axioms UnitRuns.Diagonal.inner
#print axioms UnitRuns.Diagonal.sum_join
#print axioms UnitRuns.Diagonal.split
#print axioms UnitRuns.Diagonal.cumulative
#print axioms UnitRuns.exact_layer
#print axioms UnitRuns.exact_diagonal
#print axioms UnitRuns.slack_of_parity
#print axioms UnitRuns.slack_shifted
#print axioms UnitRuns.slack_diagonal
#print axioms UnitRuns.total_exponent
#print axioms UnitRuns.signed_diagonal
#print axioms UnitRuns.signed_exponent
#print axioms UnitRuns.signed_slack
#print axioms UnitRuns.signed_unique
#print axioms UnitRuns.exact_odd_offset
#print axioms UnitRuns.consecutive
#print axioms UnitRuns.cumulative_odd_offset
