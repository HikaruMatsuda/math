import Std
/-!
Weight-independent final arithmetic step in the two-slope lemma.
No p-adic or modular-form API is used: these are consequences of the
coefficient inequalities in the paper, which are hypotheses here.
-/
set_option grind.warning false
namespace TwoSlopes

/-- Allowed first slopes and multiplicities, after the trace/e₂ test. -/
def firstType (s h : Nat) : Prop :=
  (s=3 ∧ h=1) ∨ (s=4 ∧ h=1) ∨ (s=5 ∧ h=1) ∨ (s=6 ∧ h=2)

/-- If m is the multiplicity of the second distinct slope t, encode t
    as z/m, where z=v₂(e_{h+m})−h*s.  The coefficient lower bounds
    are imposed only at the vertex j=h+m. -/
def lower (s h m z : Nat) : Prop :=
  (h+m = 2 → 2*s+3 ≤ h*s+z) ∧
  (h+m = 3 → 21 ≤ h*s+z) ∧
  (h+m = 4 → 37 ≤ h*s+z) ∧
  (5 ≤ h+m → 3*(h+m)*(h+m) + (h+m) ≤ 2*(h*s+z))

/-- There is a non-leading coefficient past the first vertex whose
    valuation has the indicated upper bound.  No equality at that point
    of the Newton polygon is assumed. -/
def upper (s h m z : Nat) : Prop :=
  (h=1 ∧ s*m+z ≤ 13*m) ∨
  (h=1 ∧ s*m+2*z ≤ 25*m) ∨
  (h=1 ∧ s*m+3*z ≤ 40*m) ∨
  (h=2 ∧ 2*s*m+z ≤ 25*m) ∨
  (h=2 ∧ 2*s*m+2*z ≤ 40*m)

private theorem tail (j : Nat) (hj : 5 ≤ j) : 18*j ≤ 3*j*j+j+12 := by
  have h : 3*j*5 ≤ 3*j*j := Nat.mul_le_mul_left _ hj
  have h' : 2*j ≤ 3*j*j - 3*j*5 + 10 := by
    have haux := Nat.mul_le_mul_right (j-5) (show 2 ≤ 3*j by omega)
    rw [Nat.mul_sub_left_distrib (3*j) j 5] at haux
    omega
  omega

theorem sharp_gap (s h m z : Nat)
    (hm : 0 < m) (hf : firstType s h) (hl : lower s h m z) (hu : upper s h m z) :
    (s+3)*m ≤ z ∧ z ≤ 14*m := by
  obtain ⟨h2,h3,h4,h5⟩ := hl
  have hj : 5 ≤ h+m → 18*(h+m) ≤ 2*(h*s+z)+12 := by
    intro ge
    have H := tail (h+m) ge
    have H' := h5 ge
    omega
  unfold upper at hu
  rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- If two nonzero eigenvalue products could coincide, comparing the two
    valuations gives A = B + r * gap after clearing denominators.
    Such an exponent is unique and its size is bounded. -/
theorem exceptional_exponent (A B s h m z r r' : Nat)
    (hm : 0 < m) (hf : firstType s h) (hl : lower s h m z) (hu : upper s h m z)
    (hr : A = B + r * (z - s*m))
    (hr' : A = B + r' * (z - s*m)) :
    r = r' ∧ r * (3*m) ≤ A := by
  have lo := (sharp_gap s h m z hm hf hl hu).1
  rw [Nat.add_mul] at lo
  have gap : 3*m ≤ z - s*m := by omega
  have hg : 0 < z - s*m := by omega
  have ee : r * (z-s*m) = r' * (z-s*m) := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hg ee,
    Nat.le_trans (Nat.mul_le_mul_left r gap) (by omega)⟩

#print axioms sharp_gap
#print axioms exceptional_exponent

/-! Leading-valuation proof for the Hecke recurrence.
The relation V x n means x has *finite* valuation n (after a common
denominator is cleared), so zero need not be given an artificial valuation.
No ring laws beyond the explicitly listed valuation rules are required. -/

structure ValuationRules (K : Type) where
  one : K
  mul : K → K → K
  sub : K → K → K
  V : K → Nat → Prop
  oneVal : V one 0
  unique : ∀ {x a b}, V x a → V x b → a = b
  mulVal : ∀ {x y a b}, V x a → V y b → V (mul x y) (a+b)
  subVal : ∀ {x y a b}, V x a → V y b → a < b → V (sub x y) a

namespace ValuationRules

variable {K : Type} (R : ValuationRules K)
def hecke (P x : K) : Nat → K
  | 0 => R.one
  | 1 => x
  | n+2 => R.sub (R.mul x (hecke P x (n+1))) (R.mul P (hecke P x n))

theorem small_slope {P x : K} {c s : Nat} (hP : R.V P c) (hx : R.V x s)
    (hs : 2*s < c) (r : Nat) : R.V (R.hecke P x r) (r*s) := by
  let F (n : Nat) := R.V (R.hecke P x n) (n*s)
  have base : F 0 := by simpa [F, hecke] using R.oneVal
  have first : F 1 := by simpa [F, hecke] using hx
  have step (j : Nat) (h0 : F j) (h1 : F (j+1)) : F (j+2) := by
    have bound : s+(j+1)*s < c+j*s := by rw [Nat.succ_mul]; omega
    have out := R.subVal (R.mulVal hx h1) (R.mulVal hP h0) bound
    unfold F
    rw [hecke, Nat.succ_mul, Nat.add_comm ((j+1)*s)]
    exact out
  have pair (n : Nat) : F n ∧ F (n+1) := by
    induction n with
    | zero => exact ⟨base,first⟩
    | succ j ih => exact ⟨ih.2, step j ih.1 ih.2⟩
  exact (pair r).1

theorem collision {P x y u v : K} {c s t a b r : Nat}
    (hP : R.V P c) (hx : R.V x s) (hy : R.V y t)
    (hu : R.V u a) (hv : R.V v b)
    (hst : s < t) (ht : 2*t < c)
    (h : R.mul (R.hecke P x r) u = R.mul (R.hecke P y r) v) :
    a = b + r*(t-s) := by
  have ex := R.mulVal (R.small_slope hP hx (by omega) r) hu
  have ey := R.mulVal (R.small_slope hP hy ht r) hv
  rw [h] at ex
  have sum := R.unique ex ey
  have e : r*t = r*s + r*(t-s) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : s ≤ t)]
  omega

theorem at_most_one {P x y u v : K} {c s t a b r r' : Nat}
    (hP : R.V P c) (hx : R.V x s) (hy : R.V y t)
    (hu : R.V u a) (hv : R.V v b)
    (hst : s < t) (ht : 2*t < c)
    (h : R.mul (R.hecke P x r) u = R.mul (R.hecke P y r) v)
    (h' : R.mul (R.hecke P x r') u = R.mul (R.hecke P y r') v) : r = r' := by
  have e := R.collision hP hx hy hu hv hst ht h
  have e' := R.collision hP hx hy hu hv hst ht h'
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < t-s) (by omega)

theorem equal_cofactor_values {P x y u v : K} {c s t a r : Nat}
    (hP : R.V P c) (hx : R.V x s) (hy : R.V y t)
    (hu : R.V u a) (hv : R.V v a)
    (hst : s < t) (ht : 2*t < c) (hr : 0 < r) :
    R.mul (R.hecke P x r) u ≠ R.mul (R.hecke P y r) v := by
  intro h
  have e := R.collision hP hx hy hu hv hst ht h
  have pos := Nat.mul_pos hr (by omega : 0 < t-s)
  omega

#print axioms small_slope
#print axioms at_most_one
#print axioms equal_cofactor_values
end ValuationRules

/-- A two-transitive action and equivariance turn one separated pair
    into global injectivity. Neither finite cardinality nor a chosen
    presentation of the acting group is needed in this implication. -/
theorem orbit_injective {Omega K G : Type} (p : G → Omega → Omega)
    (q : G → K → K) (f : Omega → K)
    (trans : ∀ x y u v : Omega, x ≠ y → u ≠ v → ∃ g, p g x = u ∧ p g y = v)
    (equiv : ∀ g x, f (p g x) = q g (f x))
    {u v : Omega} (hne : f u ≠ f v) :
    ∀ x y, f x = f y → x = y := by
  intro x y he
  by_cases h : x = y
  · exact h
  · obtain ⟨g,hg,hg'⟩ := trans x y u v h (fun eq => hne (congrArg f eq))
    apply False.elim
    apply hne
    rw [← hg, ← hg', equiv, equiv, he]

#print axioms orbit_injective
end TwoSlopes

