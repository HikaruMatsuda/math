import Std
/-!
# Weight 30: a uniform modular obstruction for an exceptional exponent class

Lean 4.21.0, Std only. Run: lean Maeda30.lean
D₀(X)=1, D₁(X)=X, Dₙ₊₂(X)=X Dₙ₊₁(X)−131072 Dₙ(X).

For every t congruent to 3 modulo 6 the two modular evaluations of D_{32768t}
are unequal. The linear coordinate of the integer quadratic-ring remainder is
therefore nonzero. The six residue checks, period identities, and their link
to the recurrence are kernel-checked. No prime-field API or division in the
residue ring is needed. The separate factor-pair test confirms primality.

This file does not identify D with a Hecke recurrence or prove that this
class of exponents is the only one needing examination. See the paper for
the modular interpretation and the other reductions.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option grind.warning false

namespace Maeda30

def L : Int := 1179649
def Q : Int := 131072
def a : Int := 790082
def b : Int := 389702
def f : Int := 1042034
def g : Int := 927697
def h : Int := 668608
def i : Int := 900743

theorem splitting :
    (a+b) % L = 135 % L ∧ (a*b) % L = (-110979) % L ∧
    (f+g) % L = a % L ∧ (f*g) % L = Q % L ∧
    (h+i) % L = b % L ∧ (h*i) % L = Q % L := by
  decide +kernel

def D (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | n+2 => x * D x (n+1) - Q * D x n

private theorem cmul {u v x y : Int} (hu : u % L = x % L) (hv : v % L = y % L) :
    (u*v)%L = (x*y)%L := by rw [Int.mul_emod u v, Int.mul_emod x y, hu, hv]
private theorem csub {u v x y : Int} (hu : u % L = x % L) (hv : v % L = y % L) :
    (u-v)%L = (x-y)%L := by rw [Int.sub_emod u v, Int.sub_emod x y, hu, hv]

private theorem ipow_add (x : Int) (m n : Nat) : x^(m+n) = x^m * x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ x n, Int.mul_assoc]

private theorem ipow_mul (x : Int) (m n : Nat) : x^(m*n) = (x^m)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ipow_add, ih, Int.pow_succ]

private theorem ipow_cong {x y : Int} (hxy : x % L = y % L) (n : Nat) :
    x^n % L = y^n % L := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ, Int.pow_succ]; exact cmul ih hxy

private theorem ione_pow (n : Nat) : (1 : Int)^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ, ih]; rfl

def sq (x : Int) : Nat → Int
  | 0 => x % L
  | n + 1 => (sq x n * sq x n) % L

theorem sq_spec (x : Int) (n : Nat) : sq x n = x^(2^n) % L := by
  induction n with
  | zero => simp [sq]; rw [show (1 : Nat) = 0 + 1 by rfl, Int.pow_succ]; simp
  | succ n ih =>
    rw [sq, ih, ← Int.mul_emod, Nat.pow_succ, Nat.mul_two, ipow_add]

def block (x : Int) (t : Nat) : Int := (sq x 15 ^ t * x) % L

theorem block_spec (x : Int) (t : Nat) : block x t = x^(32768*t + 1) % L := by
  rw [block, Int.pow_succ x (32768*t), ipow_mul x 32768 t, sq_spec]
  exact cmul (ipow_cong (Int.emod_emod (x^(2^15)) L) t) rfl

theorem periods :
    sq f 15 ^ 36 % L = 1 ∧ sq g 15 ^ 36 % L = 1 ∧
    sq h 15 ^ 36 % L = 1 ∧ sq i 15 ^ 36 % L = 1 := by decide +kernel

theorem periodic (x : Int) (hx : sq x 15 ^ 36 % L = 1) (t : Nat) :
    block x t = block x (t % 36) := by
  have e : (sq x 15) ^ (36 * (t / 36)) % L = 1 % L := by
    rw [ipow_mul]
    have test := ipow_cong (show (sq x 15)^36 % L = 1 % L by rw [hx]; decide) (t / 36)
    rwa [ione_pow] at test
  unfold block
  apply cmul _ rfl
  conv => lhs; rw [← Nat.div_add_mod t 36, ipow_add]
  simpa only [Int.one_mul] using cmul e (show (sq x 15)^(t%36) % L = (sq x 15)^(t%36) % L from rfl)

theorem closed_form (x y z : Int)
    (hx : (y+z) % L = x % L) (hq : (y*z) % L = Q % L)
    (n : Nat) : (D x n * (y-z)) % L = (y^(n+1) - z^(n+1)) % L := by
  let P (j : Nat) := (D x j * (y-z)) % L = (y^(j+1) - z^(j+1)) % L
  have base : P 0 := by
    change (1 * (y-z)) % L = (y^(0+1) - z^(0+1)) % L
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.pow_zero]
    simp
  have first : P 1 := by
    change (x * (y-z)) % L = (y^(1+1) - z^(1+1)) % L
    refine (cmul hx.symm (show (y-z) % L = (y-z) % L from rfl)).trans ?_
    rw [Int.pow_succ y 1, Int.pow_succ z 1, Int.pow_succ y 0, Int.pow_succ z 0]
    congr 1
    grind
  have step (j : Nat) (h0 : P j) (h1 : P (j+1)) : P (j+2) := by
    unfold P
    rw [D, Int.sub_mul, Int.mul_assoc x, Int.mul_assoc Q]
    refine (csub (cmul hx.symm h1) (cmul hq.symm h0)).trans ?_
    rw [Int.pow_succ y (j+2), Int.pow_succ z (j+2),
        Int.pow_succ y (j+1), Int.pow_succ z (j+1)]
    congr 1
    grind
  have pair (j : Nat) : P j ∧ P (j+1) := by
    induction j with
    | zero => exact ⟨base, first⟩
    | succ k ih => exact ⟨ih.2, step k ih.1 ih.2⟩
  exact (pair n).1

def left (t : Nat) := ((block f t - block g t)*(h-i)) % L
def right (t : Nat) := ((block h t - block i t)*(f-g)) % L

theorem six_checks : ∀ j : Fin 6, left (6*j.val + 3) ≠ right (6*j.val + 3) := by
  decide +kernel

theorem unequal (t : Nat) (ht : t % 6 = 3) : left t ≠ right t := by
  obtain ⟨hf,hg,hh,hi⟩ := periods
  let j : Fin 6 := ⟨(t%36)/6, by omega⟩
  have he : t % 36 = 6 * j.val + 3 := by
    dsimp [j]
    omega
  unfold left right
  rw [periodic f hf t, periodic g hg t, periodic h hh t, periodic i hi t, he]
  exact six_checks j

theorem recurrence_obstruction (t : Nat) (ht : t % 6 = 3) :
    D a (32768*t) % L ≠ D b (32768*t) % L := by
  intro he
  apply unequal t ht
  obtain ⟨_,_,hfg,sfg,hhi,shi⟩ := splitting
  have eq1 : (D a (32768*t) * (f-g)) % L = (block f t - block g t) % L := by
    rw [closed_form a f g hfg sfg, block_spec f, block_spec g, ← Int.sub_emod]
  have eq2 : (D b (32768*t) * (h-i)) % L = (block h t - block i t) % L := by
    rw [closed_form b h i hhi shi, block_spec h, block_spec i, ← Int.sub_emod]
  unfold left right
  refine (cmul eq1.symm rfl).trans (Eq.trans ?_ (cmul eq2.symm rfl).symm)
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (f-g)]
  exact cmul he rfl

#print axioms splitting
#print axioms periods
#print axioms six_checks
#print axioms recurrence_obstruction

/-- Coordinates of the remainder of D_n(X) modulo X² − 135X − 110979
    in the basis (1, X), with each multiplication by X reduced. -/
def remD : Nat → Int × Int
  | 0 => (1,0)
  | 1 => (0,1)
  | n+2 =>
    let v := remD (n+1)
    let w := remD n
    (110979 * v.2 - Q * w.1, v.1 + 135 * v.2 - Q * w.2)

def evaluate (x : Int) (v : Int × Int) : Int := v.1 + v.2 * x

private theorem cadd {u v x y : Int} (hu : u % L = x % L) (hv : v % L = y % L) :
    (u+v)%L = (x+y)%L := by rw [Int.add_emod u v, Int.add_emod x y, hu, hv]

theorem eval_remD (x : Int) (hx : (x*x) % L = (135*x+110979) % L)
    (n : Nat) : D x n % L = evaluate x (remD n) % L := by
  let P (j : Nat) := D x j % L = evaluate x (remD j) % L
  have base : P 0 := by simp [P,D,evaluate,remD]
  have first : P 1 := by simp [P,D,evaluate,remD]
  have step (j : Nat) (h0 : P j) (h1 : P (j+1)) : P (j+2) := by
    unfold P
    rw [D, remD]
    refine (csub (cmul rfl h1) (cmul rfl h0)).trans ?_
    have helper (v w : Int × Int) :
        (x * evaluate x v - Q * evaluate x w) % L =
        evaluate x (110979 * v.2 - Q * w.1, v.1 + 135 * v.2 - Q * w.2) % L := by
      have e : x * evaluate x v - Q * evaluate x w =
          v.2 * (x*x) + (x*v.1 - Q * evaluate x w) := by unfold evaluate; grind
      rw [e]
      refine (cadd (cmul rfl hx) rfl).trans ?_
      congr 1
      simp only [evaluate]
      grind
    exact helper (remD (j+1)) (remD j)
  have pair (j : Nat) : P j ∧ P (j+1) := by
    induction j with
    | zero => exact ⟨base, first⟩
    | succ k ih => exact ⟨ih.2, step k ih.1 ih.2⟩
  exact (pair n).1

theorem linear_term_nonzero (t : Nat) (ht : t % 6 = 3) :
    (remD (32768*t)).2 ≠ 0 := by
  intro hz
  apply recurrence_obstruction t ht
  rw [eval_remD a (by decide +kernel), eval_remD b (by decide +kernel)]
  simp [evaluate, hz]

#print axioms linear_term_nonzero
/-- Primality in elementary factor-pair form. Not needed by the obstruction. -/
theorem no_small_divisor :
    ∀ d : Fin 1087, 2 ≤ d.val → 1179649 % d.val ≠ 0 := by decide +kernel

theorem modulus_prime (u v : Nat) (huv : u*v = 1179649) : u = 1 ∨ v = 1 := by
  have big (x y : Nat) (e : x*y = 1179649) (h : x ≠ 1) : 1087 ≤ x := by
    by_cases hx : 1087 ≤ x
    · exact hx
    have hn : x ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at e; omega
    have hd : x ∣ 1179649 := ⟨y, e.symm⟩
    exact False.elim (no_small_divisor ⟨x, by omega⟩ (by change 2 ≤ x; omega)
      (Nat.dvd_iff_mod_eq_zero.mp hd))
  by_cases hu : u = 1
  · exact Or.inl hu
  by_cases hv : v = 1
  · exact Or.inr hv
  have he := Nat.mul_le_mul (big u v huv hu) (big v u (by rwa [Nat.mul_comm]) hv)
  omega

#print axioms modulus_prime
end Maeda30

