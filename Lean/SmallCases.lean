import Std

/-! Finite parity and arithmetic checks. Each natural-number bit represents one
coefficient over F₂, the constant term is bit 0. The infinite-series
interpretation and the period via Frobenius are external to this file. -/
namespace SmallCases
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- Multiply by the binomials (1+q^d), 1 ≤ d ≤ k, truncating to 32 bits. -/
def eulerStep (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 =>
    let w := eulerStep v k
    (w ^^^ (w <<< (k+1))) % (2^32)

def etaJet : Nat → Nat
  | 0 => 1
  | t+1 => eulerStep (etaJet t) 31

def witnesses (t : Nat) : List Nat :=
  (List.range 4).map fun j =>
    ((List.range 32).find? fun n =>
      n ≥ 4 && n % 4 == j && (etaJet t >>> n) % 2 == 1).getD 32

theorem first_support :
    (List.range 32).filter (fun n => (etaJet 1 >>> n) % 2 == 1) =
    [0,1,2,5,7,12,15,22,26] := by decide +kernel

theorem table :
    (List.range 16).map (fun i => witnesses (2*i+1)) =
    [[12,5,22,7], [28,21,6,15], [4,13,6,7], [4,5,6,7],
     [8,5,10,7], [8,9,6,11], [4,9,6,7], [4,5,6,7],
     [12,5,18,7], [16,17,6,15], [4,13,6,7], [4,5,6,7],
     [8,5,10,7], [8,9,6,11], [4,9,6,7], [4,5,6,7]] := by decide +kernel

theorem period_test : etaJet 32 = 1 := by decide +kernel

theorem progression_test :
  (List.range 16).all (fun i => (List.range 4).all fun r =>
    (List.range 8).any fun n =>
       (4*n+r+2 < 32) && (etaJet (2*i+1) >>> (4*n+r+2)) % 2 == 1) = true := by
  decide +kernel

/-- A witness on each required progression, for the actual 16 odd jets. -/
theorem progression (i r : Nat) (hi : i < 16) (hr : r < 4) :
    ∃ n, 4*n+r+2 < 32 ∧ (etaJet (2*i+1) >>> (4*n+r+2)) % 2 = 1 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp progression_test i
    (List.mem_range.mpr hi)) r (List.mem_range.mpr hr)
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp h
  exact ⟨n, by simpa using hn⟩

def primeCheck (p : Nat) : Bool :=
  (1 < p) && (p < 84 * 84) &&
    (List.range 84).all fun d => (d < 2) || (p ≤ d) || (p % d != 0)

theorem no_composite (p : Nat) (hp : primeCheck p = true) :
    1 < p ∧ ∀ a b : Nat, a*b = p → a = 1 ∨ b = 1 := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨h1,h2⟩,h3⟩ := hp
  have aux (a b : Nat) (ha : 1 < a) (hb : 1 < b) (hab : a*b = p) : 84 ≤ a := by
    apply Classical.byContradiction
    intro h
    have he := List.all_eq_true.mp h3 a (List.mem_range.mpr (by omega))
    have hlt : a < p := by
      rw [← hab]
      simpa using Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < a)
    have hmod : p % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b, hab.symm⟩
    simp [show ¬a < 2 by omega, show ¬p ≤ a by omega, hmod] at he
  refine ⟨h1, ?_⟩
  intro a b hab
  apply Classical.byContradiction
  intro h
  have ha0 : a ≠ 0 := by intro e; simp [e] at hab; omega
  have hb0 : b ≠ 0 := by intro e; simp [e] at hab; omega
  have ha : 1 < a := by omega
  have hb : 1 < b := by omega
  have hh := Nat.mul_le_mul (aux a b ha hb hab) (aux b a hb ha (by rw [Nat.mul_comm]; exact hab))
  omega

theorem primes :
    [691,6911,2,1381,3,4583,5,89,23,271].all primeCheck = true := by decide +kernel

theorem orders :
    6911 % 691 = 1 ∧ 2*3*5*23*691 = 476790 ∧
    [(2,1381),(3,4583),(5,89),(23,271)].all (fun (e,p) =>
      p^e % 691 == 1 && (List.range (e-1)).all fun j => p^(j+1) % 691 != 1) = true := by
  decide +kernel

/-- Nonnegative absolute coordinates; 31² = 961, 216·3² > 961. -/
def primitivePairs (m : Nat) : List (Nat × Nat) :=
  ((List.range 32).flatMap fun x => (List.range 3).map fun y => (x,y)).filter
    fun (x,y) => x*x + 216*y*y == m && Nat.gcd x y == 1

theorem pairs :
    primitivePairs 49 = [] ∧ primitivePairs 961 = [] ∧
    primitivePairs 217 = [(1,1)] := by decide +kernel

theorem bounds {m x y : Nat} (hm : m ≤ 961) (h : x*x + 216*y*y = m) :
    x < 32 ∧ y < 3 := by
  constructor
  · apply Classical.byContradiction
    intro e
    have hx : 32 ≤ x := by omega
    have := Nat.mul_le_mul hx hx
    omega
  · apply Classical.byContradiction
    intro e
    have hy : 3 ≤ y := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 216 hy) hy
    omega

#print axioms first_support
#print axioms table
#print axioms period_test
#print axioms progression
#print axioms no_composite
#print axioms primes
#print axioms orders
#print axioms pairs
#print axioms bounds
end SmallCases
