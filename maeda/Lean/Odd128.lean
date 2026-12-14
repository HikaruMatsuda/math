import Std
/-!
Odd-index Eisenstein congruences: finite jet check for all 16 weight
representatives. Std + kernel only. The level-4 valence argument reducing
the full q-series to these 120 checks is not formalized here.
Delta is computed via (E4^3 - E6^2)/1728, in contrast to the Python
check that uses the product formula.
-/
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Odd128
abbrev Jet := List Int

def mul (f g : Jet) : Jet :=
  (List.range 24).map fun n =>
    ((List.range (n+1)).map fun i => f[i]! * g[n-i]!).sum

def sq (f : Jet) := mul f f
def cube (f : Jet) := mul (sq f) f

def sigma (k n : Nat) : Int :=
  ((List.range n).map fun j =>
    if n % (j+1) = 0 then (Int.ofNat (j+1)) ^ k else 0).sum

def E4 : Jet := 1 :: (List.range 23).map fun t => 240 * sigma 3 (t+1)
def E6 : Jet := 1 :: (List.range 23).map fun t => -504 * sigma 5 (t+1)

def Delta : Jet :=
  List.zipWith (fun u v => (u-v)/1728) (cube E4) (sq E6)

def form (b : Nat) : Nat → Jet
  | 0 => if b = 1 then mul Delta E6 else Delta
  | a+1 => mul (form b a) E4

def weight (b a : Nat) := 12 + 4*a + 6*b

theorem jet_check :
    ∀ b : Fin 2, ∀ a : Fin 8, ∀ j : Fin 12,
    2*j.val+1 ≤ weight b.val a.val / 2 →
    ((form b.val a.val)[2*j.val+1]! - sigma (weight b.val a.val-1) (2*j.val+1)) % 128 = 0 := by
  decide +kernel

#print axioms jet_check
end Odd128

