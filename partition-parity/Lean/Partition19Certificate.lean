import Std
/-!
Finite computation for the 19-regular partition parity series at p=31.
All operations on packed polynomials are in F₂, bit n recording [q^n].
The generating function is ∏_{19∤d} (1-q^d)⁻¹. In characteristic two,
(1-X)⁻¹ = ∏_{j≥0} (1+X^(2^j)), and 19 is odd. Equivalently, if
F=∏_{19∤d}(1+q^d), then F=(∏_{d odd,19∤d}(1+q^d)) F², so the
odd-index product equals F⁻¹. This interpretation, modularity and Sturm's
theorem are external; the finite product and Hecke test are checked here.
-/
namespace Partition19Certificate
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def mulBinomial (v d : Nat) : Nat := (v ^^^ (v <<< d)) % (2^775)

def oddProduct : Nat → Nat
  | 0 => 1
  | i+1 =>
    let d := 2*i+1
    let v := oddProduct i
    if d % 19 == 0 then v else mulBinomial v d

def jet : Nat := 114998544557325918491000838687674120674160352092554779462745102538951182839162864256321209987163970601277330250279840097587588149987389039307516611875623266577965680339504340298986047048776385119296893919485717899353682693559300354299

theorem computed : oddProduct 387 = jet := by decide +kernel

/-- Multiply by every eligible denominator factor, without using the
odd-index shortcut. Checking that the result is one is a second certificate. -/
def applyDenominator (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 =>
    let w := applyDenominator v i
    if (i+1) % 19 == 0 then w else mulBinomial w (i+1)

theorem inverse_check : applyDenominator (oddProduct 387) 774 = 1 := by
  rw [computed]
  decide +kernel

/-- The term at 8m+3 is b₁₉(2m) mod 2. -/
def coeff (v n : Nat) : Nat :=
  if n % 8 == 3 then (v >>> ((n - 3) / 4)) % 2 else 0

def check (v p n : Nat) : Bool :=
  coeff v (p*n) == (if n % p == 0 then coeff v (n/p) else 0)

theorem test : (List.range 101).all (check (oddProduct 387) 31) = true := by
  rw [computed]
  decide +kernel

theorem hecke31 (n : Nat) (hn : n ≤ 100) :
    coeff (oddProduct 387) (31*n) =
    (if n % 31 == 0 then coeff (oddProduct 387) (n/31) else 0) := by
  have h := List.all_eq_true.mp test n (List.mem_range.mpr (by omega))
  exact eq_of_beq h

theorem precision (n : Nat) (hn : n ≤ 100) : (31*n - 3) / 4 ≤ 774 := by omega

#print axioms computed
#print axioms inverse_check
#print axioms hecke31
#print axioms precision
end Partition19Certificate
