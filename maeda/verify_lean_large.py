"""Generate the deterministic Lean kernel certificate for degree-type logic."""
import json
from pathlib import Path
data=json.loads(Path("maeda-large-certificates.json").read_text())
header="""import Std
/-! The recorded factor-degree types are inputs. This file verifies their
combinatorial certificate, not the modular matrices or Jordan's theorem. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

namespace MaedaLarge

def sums : List Nat → Nat
  | [] => 1
  | m :: ms =>
      let b := sums ms
      b ||| (b <<< m)

def common (d : Nat) (ls : List (List Nat)) : Nat :=
  ls.foldl (fun b cs => b &&& sums cs) ((1 <<< (d + 1)) - 1)

def smallPrime (n : Nat) : Bool :=
  2 ≤ n && n < 170 * 170 && (List.range (170)).all (fun a => a < 2 || n == a || n % a != 0)

def blockOK (d b : Nat) (ds : List Nat) : Bool :=
  ds.all (fun a => (List.range (d/b+1)).any (fun t => t > 0 && a%t == 0 && a/t ≤ b))

def classify (d : Nat) (rows : List (Nat × List Nat)) : Bool :=
  rows.all (fun (p, ds) => smallPrime p && ds.sum == d && ds.all (fun x => x > 0)) &&
  common d (rows.map Prod.snd) == (1 ||| (1 <<< d)) &&
  d < 35 * 35 &&
  (List.range 35).all (fun b => b ≤ 1 || d%b != 0 ||
    (rows.any (fun (_,ds) => !(blockOK d b ds)) &&
     rows.any (fun (_,ds) => !(blockOK d (d/b) ds)))) &&
  rows.any (fun (_, ds) => ds.any (fun x => x+3 ≤ d && smallPrime x &&
    (ds.filter (fun y => y%x == 0)).length == 1)) &&
  rows.any (fun (_, ds) => (d-ds.length)%2 == 1)

"""
out=[header]
for row in data:
    k,d,types=row["weight"],row["dimension"],row["types"]
    terms=", ".join(f"({p}, {ds})" for p,ds in types)
    out.append(f"theorem k{k} : classify {d} [{terms}] = true := by\n  decide +kernel\n\n#print axioms k{k}\n")
primes = [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163]
out.append(f"""
theorem small_prime_product :
    let ps : List Nat := {primes}
    ps.Nodup ∧ ps.all smallPrime = true ∧
      ps.all (fun p => 7 ≤ p && (p+1)*(p+1) ≤ 2*14000-8) = true ∧
      3*10^60 < 2*(ps.foldl (· * ·) 1) := by
  decide +kernel

#print axioms small_prime_product
""")
out.append("\nend MaedaLarge\n")
Path("MaedaLarge.lean").write_text("".join(out))
