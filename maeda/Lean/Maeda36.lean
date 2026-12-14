import Std
/-!
# Weight-36 arithmetic certificate for Maeda's conjecture at T₂

Tested with Lean 4.21.0; no Mathlib, external tactics, or native evaluation.
Run: lean Maeda36.lean

The proven statements concern finite Fourier jets, explicit matrices, and
integer identities. The modular interpretation of the jets and the use of
the cubic Galois criterion are not formalized here. This is not a proof in
all weights. The final theorems print their axiom dependencies.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option grind.warning false

namespace Maeda36

def F (a b : Int) : Int := a*a*a - 139656*a*a*b - 59208339456*a*b*b - 1467625047588864*b*b*b

private theorem cmul {a b c d m : Int} (h : a%m = c%m) (k : b%m = d%m) :
     (a*b)%m = (c*d)%m := by rw [Int.mul_emod a b, Int.mul_emod c d, h, k]
private theorem csub {a b c d m : Int} (h : a%m = c%m) (k : b%m = d%m) :
     (a-b)%m = (c-d)%m := by rw [Int.sub_emod a b, Int.sub_emod c d, h, k]

theorem Fcong (a b m : Int) : F a b % m = F (a%m) (b%m) % m := by
  unfold F
  repeat' first | rfl | apply csub | apply cmul | exact (Int.emod_emod _ _).symm

theorem table : ∀ a b : Fin 37, F a.val b.val % 37 = 0 → a.val = 0 ∧ b.val = 0 := by
  decide +kernel

#print axioms table

/-- Infinite descent on the absolute value of the denominator.
    It is enough that a zero with both coordinates divisible by m descends,
    and that every projective residue class (mod m) is obstructed. -/
theorem homogeneous_obstruction
    (P : Int → Int → Int) (m : Nat) (hm : 1 < m)
    (hres : ∀ a b : Int, P a b % m = P (a % m) (b % m) % m)
    (hdesc : ∀ a b : Int, P (m * a) (m * b) = 0 → P a b = 0)
    (htab : ∀ a b : Fin m, P a.val b.val % m = 0 → a.val = 0 ∧ b.val = 0)
    (u v : Int) (hv : v ≠ 0) : P u v ≠ 0 := by
  intro h
  generalize heq : v.natAbs = n
  induction n using Nat.strongRecOn generalizing u v with
  | ind n ih =>
    have hu0 := Int.emod_lt_of_pos u (show 0 < (m : Int) by omega)
    have hv0 := Int.emod_lt_of_pos v (show 0 < (m : Int) by omega)
    let r : Fin m := ⟨(u % m).toNat, by omega⟩
    let s : Fin m := ⟨(v % m).toNat, by omega⟩
    have hr : (r.val : Int) = u % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hs : (s.val : Int) = v % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    obtain ⟨hr0, hs0⟩ := htab r s (by rw [hr, hs, ← hres, h, Int.zero_emod])
    obtain ⟨u', hu'⟩ := Int.dvd_of_emod_eq_zero (show u % (m : Int) = 0 by omega)
    obtain ⟨v', hv'⟩ := Int.dvd_of_emod_eq_zero (show v % (m : Int) = 0 by omega)
    have hv'0 : v' ≠ 0 := by
      intro e
      rw [e, Int.mul_zero] at hv'
      exact hv hv'
    have hlt : v'.natAbs < n := by
      rw [← heq, hv', Int.natAbs_mul, Int.natAbs_natCast]
      have hvpos : 0 < v'.natAbs := Int.natAbs_pos.mpr hv'0
      have hmul := Nat.mul_lt_mul_of_pos_right hm hvpos
      rwa [Nat.one_mul] at hmul
    rw [hu', hv'] at h
    exact ih v'.natAbs hlt u' v' hv'0 (hdesc u' v' h) rfl

theorem no_rational_root (u v : Int) (hv : v ≠ 0) : F u v ≠ 0 := by
  apply homogeneous_obstruction F 37 (by decide) (fun a b => Fcong a b 37) _ table u v hv
  intro a b h
  have he : F ((37 : Nat) * a) ((37 : Nat) * b) = 50653 * F a b := by unfold F; grind
  rw [he] at h
  omega

def D : Int := 606037485049196709344808901017600
def G (a b : Int) := a*a - D*b*b

theorem tableD : ∀ a b : Fin 29, G a.val b.val % 29 = 0 → a.val = 0 ∧ b.val = 0 := by
  decide +kernel

theorem D_not_rational_square (u v : Int) (hv : v ≠ 0) : u*u ≠ D*v*v := by
  intro e
  have hz : G u v = 0 := by unfold G; rw [e, Int.sub_self]
  refine homogeneous_obstruction G 29 (by decide) ?_ ?_ tableD u v hv hz
  · intro a b
    unfold G
    repeat' first | rfl | apply csub | apply cmul | exact (Int.emod_emod _ _).symm
  · intro a b h
    have he : G ((29 : Nat) * a) ((29 : Nat) * b) = 841 * G a b := by unfold G; grind
    rw [he] at h
    omega

#print axioms no_rational_root
#print axioms D_not_rational_square

/-- There is no identity h F(X,Y) = (aX+bY)(cX²+dXY+eY²)
    with integers h ≠ 0. This is the cleared-denominator form of
    excluding linear times quadratic factorizations over the rationals. -/
theorem no_linear_times_quadratic (h a b c d e : Int) (hh : h ≠ 0) :
    ¬ ∀ x y : Int, h * F x y =
      (a*x + b*y)*(c*x*x + d*x*y + e*y*y) := by
  intro H
  have ha : a ≠ 0 := by
    intro h0
    have h1 := H 1 0
    rw [show F 1 0 = 1 by decide, h0] at h1
    simp at h1
    exact hh h1
  have h2 := H (-b) a
  rw [show a * -b + b*a = 0 by grind, Int.zero_mul] at h2
  exact no_rational_root (-b) a ha ((Int.mul_eq_zero.mp h2).resolve_left hh)

#print axioms no_linear_times_quadratic

/-- A row (or column) of 3 scalar entries. -/
structure V3 where
  a : Int
  b : Int
  c : Int
deriving DecidableEq, Repr

/-- Row-major 3-by-3 matrix. -/
structure M3 where
  r : V3
  s : V3
  t : V3
deriving DecidableEq, Repr

def V3.dot (v w : V3) : Int := v.a * w.a + v.b * w.b + v.c * w.c
def M3.trans (m : M3) : M3 :=
  ⟨⟨m.r.a,m.s.a,m.t.a⟩, ⟨m.r.b,m.s.b,m.t.b⟩, ⟨m.r.c,m.s.c,m.t.c⟩⟩

def V3.times (v : V3) (m : M3) : V3 :=
  ⟨v.dot m.trans.r, v.dot m.trans.s, v.dot m.trans.t⟩

def M3.mul (l m : M3) : M3 :=
  ⟨l.r.times m, l.s.times m, l.t.times m⟩

def M3.det (m : M3) : Int :=
  m.r.a * (m.s.b * m.t.c - m.s.c * m.t.b)
  - m.r.b * (m.s.a * m.t.c - m.s.c * m.t.a)
  + m.r.c * (m.s.a * m.t.b - m.s.b * m.t.a)

/-- xI − yM. -/
def M3.pencil (m : M3) (x y : Int) : M3 :=
  ⟨⟨x-y*m.r.a, -y*m.r.b, -y*m.r.c⟩,
   ⟨-y*m.s.a, x-y*m.s.b, -y*m.s.c⟩,
   ⟨-y*m.t.a, -y*m.t.b, x-y*m.t.c⟩⟩

def A : M3 := ⟨⟨1,0,0⟩, ⟨1416,1,0⟩, ⟨842652,672,1⟩⟩
def B : M3 := ⟨⟨1416,1,0⟩, ⟨34631125056,145800,-72⟩, ⟨5356057835232,-233907300,-54528⟩⟩
def M : M3 := ⟨⟨1416,1,0⟩, ⟨34629120000,144384,-72⟩, ⟨-17915904000000,-331776000,-6144⟩⟩

theorem change_of_basis : A.det = 1 ∧ A.mul M = B := by decide +kernel

theorem char_form (x y : Int) : (M.pencil x y).det = F x y := by
  simp only [M3.det, M3.pencil, M, F]
  grind

/-- Discriminant of X³ + aX² + bX + c. -/
def disc (a b c : Int) : Int :=
  a*a*b*b - 4*b*b*b - 4*a*a*a*c - 27*c*c + 18*a*b*c

theorem disc_value : disc (-139656) (-59208339456) (-1467625047588864) = D := by
  decide +kernel

theorem valuations :
    ((139656 : Nat) % 16 = 8) ∧
    ((59208339456 : Nat) % 8192 = 4096) ∧
    ((1467625047588864 : Nat) % 4194304 = 2097152) := by decide +kernel

theorem main_certificate :
    A.det = 1 ∧ A.mul M = B ∧
    (∀ x y : Int, (M.pencil x y).det = F x y) ∧
    (∀ x y : Int, y ≠ 0 → (M.pencil x y).det ≠ 0) ∧
    disc (-139656) (-59208339456) (-1467625047588864) = D ∧
    (∀ x y : Int, y ≠ 0 → x*x ≠ D*y*y) := by
  refine ⟨change_of_basis.1, change_of_basis.2, char_form, ?_, disc_value, D_not_rational_square⟩
  intro x y hy
  rw [char_form]
  exact no_rational_root x y hy

#print axioms main_certificate
#print axioms valuations

/-! Truncated Fourier-series calculation, indices 0 through 6.
    These lists are formal jets; identifying them with holomorphic modular
    forms is a separate mathematical step, not a claim about this formalization. -/

abbrev Jet := List Int

def qmul (f g : Jet) : Jet :=
  (List.range 7).map fun n =>
    ((List.range (n+1)).map fun i => f[i]! * g[n-i]!).sum

def qsq (f : Jet) := qmul f f
def qcube (f : Jet) := qmul (qsq f) f

def E4 : Jet := 1 :: (List.range 6).map fun t =>
  240 * (((List.range (t+1)).map fun j =>
    if (t+1) % (j+1) = 0 then (Int.ofNat (j+1)) ^ 3 else 0).sum)

def factor (n : Nat) : Jet := (List.range 7).map fun i =>
  if i = 0 then 1 else if i = n then -1 else 0

def pow24 (f : Jet) : Jet := qsq (qsq (qsq (qcube f)))
def Delta : Jet :=
  ([1,2,3,4,5] : List Nat).foldl (fun v n => qmul v (pow24 (factor n))) [0,1,0,0,0,0,0]

theorem jet_E4 : E4 = [1,240,2160,6720,17520,30240,60480] := by decide +kernel
theorem jet_Delta : Delta = [0,1,-24,252,-1472,4830,-6048] := by decide +kernel

def f1 := qmul Delta (qsq (qcube E4))
def f2 := qmul (qsq Delta) (qcube E4)
def f3 := qcube Delta

def first3 (f : Jet) : V3 := ⟨f[1]!, f[2]!, f[3]!⟩
def hecke2 (f : Jet) : V3 := ⟨f[2]!, f[4]! + 2^35 * f[1]!, f[6]!⟩
def columns (op : Jet → V3) : M3 := M3.trans ⟨op f1,op f2,op f3⟩

theorem from_q_expansions : columns first3 = A ∧ columns hecke2 = B := by
  unfold columns f1 f2 f3
  rw [jet_E4, jet_Delta]
  decide +kernel

#print axioms from_q_expansions

end Maeda36

