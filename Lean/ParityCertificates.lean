import Std

/-!
# Elementary parity arguments

Only Lean 4.21.0 and Std.  Coefficients modulo two are represented by Bool
(true = odd).  There are no assumptions about the existence or modularity of
any eta product in the arithmetic equivalence.  The support arguments below
state explicitly which Hecke matching and finiteness inputs they use.
-/

namespace Parity

abbrev Series := Nat → Bool

/-- The good-prime, trivial-character coefficient rule modulo two. -/
def hecke (p : Nat) (a : Series) (n : Nat) : Bool :=
  a (p*n) ^^ (if p ∣ n then a (n/p) else false)

def Killed (p : Nat) (a : Series) : Prop := ∀ n, hecke p a n = false

theorem killed_iff {p : Nat} (hp : 0 < p) (a : Series) :
    Killed p a ↔ ∀ n, (a (p*n) = true ↔ ∃ u, n = p*u ∧ a u = true) := by
  have xorFalse (x y : Bool) : (x ^^ y) = false ↔ (x = true ↔ y = true) := by
    cases x <;> cases y <;> decide
  unfold Killed hecke
  simp only [xorFalse]
  apply forall_congr'
  intro n
  apply iff_congr Iff.rfl
  by_cases h : p ∣ n
  · obtain ⟨u, rfl⟩ := h
    rw [if_pos (Nat.dvd_mul_right p u), Nat.mul_div_cancel_left u hp]
    constructor
    · exact fun hu => ⟨u, rfl, hu⟩
    · rintro ⟨v, hv, ha⟩
      rwa [Nat.mul_left_cancel hp hv]
  · rw [if_neg h]
    exact ⟨by simp, fun ⟨u, hu, _⟩ => (h ⟨u, hu⟩).elim⟩

namespace B19

/-- A shifted dilation of the even subsequence, not a modular form definition. -/
def lift (b : Series) (m : Nat) : Bool :=
  if m % 8 = 3 then b (2*(m/8)) else false

theorem lift_iff (b : Series) (m : Nat) :
    lift b m = true ↔ ∃ n, m = 8*n+3 ∧ b (2*n) = true := by
  unfold lift
  constructor
  · split
    · exact fun h => ⟨m/8, by omega, h⟩
    · simp
  · rintro ⟨n, rfl, hn⟩
    rwa [if_pos (by omega), show (8*n+3)/8 = n by omega]

/-- The coefficientwise meaning of q^δ sum_k b(2k) q^(pk) modulo two. -/
def SelfSimilar (p γ δ : Nat) (b : Series) : Prop :=
  ∀ j, (b (2*(p*j+γ)) = true ↔ ∃ k, j = p*k+δ ∧ b (2*k) = true)

private theorem cancel8 {p m n : Nat} (hp : p % 2 = 1)
    (h : p*m % 8 = p*n % 8) : m % 8 = n % 8 := by
  have table : ∀ x y z : Fin 8, x.val % 2 = 1 →
      x.val*y.val % 8 = x.val*z.val % 8 → y.val = z.val := by decide +kernel
  rw [Nat.mul_mod, Nat.mul_mod p n] at h
  exact table ⟨p%8, by omega⟩ ⟨m%8, by omega⟩ ⟨n%8, by omega⟩ (by simp; omega) h

/-- Exact reindexing. The arithmetic conditions are satisfied when p>3
is prime and γ in [0,p) solves 8γ+3 ≡ 0 (mod p). -/
theorem selfSimilar_iff {p γ : Nat} (hp : p % 2 = 1) (hg : γ < p)
    (hd : p ∣ 8*γ + 3) (b : Series) :
    SelfSimilar p γ (3*p/8) b ↔ Killed p (lift b) := by
  let δ := 3*p/8
  have hpos : 0 < p := by omega
  obtain ⟨c, hc⟩ := hd
  have hc8 : c < 8 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    omega
  have hδ : 3*p = 8*δ+c := by
    have h : c % 8 = 3*p % 8 := by
      apply cancel8 hp
      rw [← hc, Nat.mul_mod p (3*p), Nat.mul_mod 3 p]
      have table : ∀ x : Fin 8, x.val % 2 = 1 →
          x.val * ((3%8)*x.val%8)%8 = 3 := by decide +kernel
      have hx := table ⟨p%8, by omega⟩ (by simp; omega)
      change p%8*((3%8)*(p%8)%8)%8 = 3 at hx
      omega
    unfold δ
    omega
  have left (j : Nat) : p*(8*j+c) = 8*(p*j+γ)+3 := by
    rw [Nat.mul_add, Nat.mul_left_comm p, ← hc, Nat.mul_add]
    omega
  have right (k : Nat) : p*(8*k+3) = 8*(p*k+δ)+c := by
    rw [Nat.mul_add, Nat.mul_left_comm p, Nat.mul_comm p 3, hδ, Nat.mul_add]
    omega
  rw [killed_iff hpos]
  simp only [lift_iff]
  constructor
  · intro hs m
    constructor
    · rintro ⟨n, hn, hb⟩
      have hm : m % 8 = c % 8 := cancel8 hp (by rw [hn, ← hc]; omega)
      have hm' : m = 8*(m/8)+c := by omega
      rw [hm', left] at hn
      have hn' : n = p*(m/8)+γ := by omega
      rw [hn'] at hb
      obtain ⟨k, hk, hbk⟩ := (hs (m/8)).mp hb
      exact ⟨8*k+3, by rw [right]; unfold δ; omega, k, rfl, hbk⟩
    · rintro ⟨u, rfl, k, rfl, hb⟩
      rw [right, left]
      exact ⟨_, rfl, (hs _).mpr ⟨k, rfl, hb⟩⟩
  · intro h j
    specialize h (8*j+c)
    rw [left] at h
    constructor
    · intro hb
      obtain ⟨u, hu, k, rfl, hk⟩ := h.mp ⟨_, rfl, hb⟩
      rw [right] at hu
      exact ⟨k, by unfold δ at hu; omega, hk⟩
    · rintro ⟨k, hk, hb⟩
      obtain ⟨n, hn, hbn⟩ := h.mpr ⟨8*k+3, by rw [right]; unfold δ; omega, k, rfl, hb⟩
      rwa [show p*j+γ = n by omega]

theorem p31 (b : Series) : SelfSimilar 31 19 11 b ↔ Killed 31 (lift b) :=
  selfSimilar_iff (p := 31) (γ := 19) (by decide) (by decide) (by decide) b

end B19

namespace Eta

/-- Multiply by 1 - q^d in characteristic two. -/
def step (d : Nat) (a : Series) : Series :=
  fun n => if d ≤ n then a n ^^ a (n-d) else a n

/-- Multiply by (1 - q^d)^t. -/
def block (d : Nat) (a : Series) : Nat → Series
  | 0 => a
  | t+1 => step d (block d a t)

/-- Product over d = 1,...,N of (1 - q^d)^t, modulo two. -/
def jet (t : Nat) : Nat → Series
  | 0 => fun n => decide (n = 0)
  | D+1 => block (D+1) (jet t D) t

def coeff (t n : Nat) := jet t n n

theorem below (d : Nat) (a : Series) (t n : Nat) (hn : n < d) :
    block d a t n = a n := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [block, step, if_neg (by omega : ¬ d ≤ n)] using ih

/-- Infinite product coefficients are well defined by truncation. -/
theorem stable (t D n : Nat) (h : n ≤ D) : jet t D n = coeff t n := by
  induction D with
  | zero => rw [show n = 0 by omega]; rfl
  | succ D ih =>
    by_cases hn : n = D+1
    · rw [hn]; rfl
    · rw [jet, below _ _ _ _ (by omega), ih (by omega)]

theorem constant (t : Nat) : coeff t 0 = true := rfl

theorem linear (t : Nat) : coeff t 1 = decide (t % 2 = 1) := by
  change block 1 (fun n => decide (n = 0)) t 1 = _
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [block, step, if_pos (by decide), ih, below _ _ _ _ (by decide)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [h, show (t+1)%2 = 1 by omega]; rfl
    · rw [h, show (t+1)%2 = 0 by omega]; rfl

/-- Both residue classes mod 2 have a witness, uniformly in odd t. -/
theorem modTwo (t : Nat) (ht : t % 2 = 1) (r : Nat) :
    ∃ n, n ≤ 1 ∧ n % 2 = r % 2 ∧ coeff t n = true := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · exact ⟨0, by decide, by omega, constant t⟩
  · exact ⟨1, by decide, by omega, by rw [linear, ht]; rfl⟩

private theorem step_sq (d : Nat) (a : Series) : step d (step d a) = step (2*d) a := by
  funext n
  unfold step
  rw [Nat.sub_sub, ← Nat.two_mul]
  split <;> split <;> simp_all <;> try omega
  all_goals split <;> first | omega | simp [Bool.xor_assoc] | grind

theorem block_double (d : Nat) (a : Series) (t : Nat) :
    block d a (2*t) = block (2*d) a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, block, block, ih, step_sq, block]

theorem block_pow (d h t : Nat) (a : Series) :
    block d a (2^h*t) = block (2^h*d) a t := by
  induction h generalizing d with
  | zero => simp
  | succ h ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^h) 2, Nat.mul_assoc, block_double]
    rw [Nat.mul_comm 2 (2^h), Nat.mul_assoc]
    exact ih (d := 2*d)

private theorem evenBlock {a : Series} (ha : ∀ n, n % 2 = 1 → a n = false)
    (d t n : Nat) (hn : n % 2 = 1) : block (2*d) a t n = false := by
  induction t generalizing n with
  | zero => exact ha n hn
  | succ t ih =>
    rw [block, step]
    split
    · rw [ih n hn, ih _ (by omega)]; rfl
    · exact ih n hn

/-- Even powers have zero coefficients at every odd index. -/
theorem evenExponent (t n : Nat) (hn : n % 2 = 1) : coeff (2*t) n = false := by
  have h (D : Nat) : ∀ j, j % 2 = 1 → jet (2*t) D j = false := by
    induction D with
    | zero =>
      intro j hj
      simp [jet, show j ≠ 0 by omega]
    | succ D ih =>
      intro j hj
      rw [jet, block_double]
      exact evenBlock ih (D+1) t j hj
  exact h n n hn

private theorem block_add (d t u : Nat) (a : Series) :
    block d a (t+u) = block d (block d a t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [← Nat.add_assoc, block, ih, block]

private theorem step_comm (d e : Nat) (a : Series) :
    step d (step e a) = step e (step d a) := by
  funext n
  unfold step
  rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm d e]
  have x3 (w x y : Bool) : (w ^^ x ^^ y) = (w ^^ y ^^ x) := by
    cases w <;> cases x <;> cases y <;> rfl
  have x4 (w x y z : Bool) : ((w ^^ x) ^^ (y ^^ z)) = ((w ^^ y) ^^ (x ^^ z)) := by
    cases w <;> cases x <;> cases y <;> cases z <;> rfl
  split <;> split <;> first | rfl | (split <;> try omega)
  all_goals first | rfl | (split <;> first | omega | exact x3 _ _ _ | exact x4 _ _ _ _)

private theorem block_approx {a b : Series} {N : Nat}
    (h : ∀ n, n ≤ N → a n = b n) (d t : Nat) :
    ∀ n, n ≤ N → block d a t n = block d b t n := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro n hn
    simp only [block, step, ih n hn, ih (n-d) (by omega)]

private theorem block_comm (d e t : Nat) (a : Series) :
    block d (step e a) t = step e (block d a t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [block, ih, step_comm, block]

private theorem oddStep (D : Nat) (a : Series) (u n : Nat)
    (hu : u % 2 = 1) (hn : n < 2*D) : block D a u n = step D a n := by
  rw [show u = 2*(u/2)+1 by omega, block, block_double, step, step,
    below _ _ _ _ hn, below _ _ _ _ (by omega)]

/-- First perturbation of the cube by the least nonzero binary digit
of t-3.  This statement works for any base exponent s. -/
theorem perturb (s h u : Nat) (hh : 1 ≤ h) (hu : u % 2 = 1)
    (n : Nat) (hn : n ≤ 2^h+1) :
    coeff (s+2^h*u) n = step (2^h) (coeff s) n := by
  have hD : 2 ≤ 2^h := by
    exact Nat.le_of_dvd (Nat.pow_pos (by decide)) (Nat.pow_dvd_pow 2 hh)
  have aux (m : Nat) (hm : 1 ≤ m) :
      ∀ j, j ≤ 2^h+1 → jet (s+2^h*u) m j = step (2^h) (jet s m) j := by
    induction m with
    | zero => omega
    | succ m ih =>
      intro j hj
      rw [jet, block_add, block_pow, jet]
      cases m with
      | zero =>
        rw [Nat.mul_one, oddStep _ _ _ _ hu (by omega)]
        rfl
      | succ m =>
        have hj' : j < 2^h*(m+1+1) := by
          have := Nat.mul_le_mul_left (2^h) (by omega : 2 ≤ m+1+1)
          omega
        rw [below _ _ _ _ hj', block_approx (ih (by omega)) _ _ j hj, block_comm]
  rw [← stable _ (n+1) n (by omega), aux (n+1) (by omega) n hn]
  simp only [step, stable s (n+1) n (by omega), stable s (n+1) (n-2^h) (by omega)]

private theorem decompose (m : Nat) (hm : 0 < m) :
    ∃ h u, m = 2^h*u ∧ u % 2 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · obtain ⟨i, u, he, hu⟩ := ih (m/2) (by omega) (by omega)
      refine ⟨i+1, u, ?_, hu⟩
      rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, Nat.mul_assoc, ← he]
      omega
    · exact ⟨0, m, by simp, h⟩

private theorem pow_mod3 (h : Nat) : 2^h % 3 ≠ 0 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ]; omega

/-- Jacobi's triangular support is an explicit hypothesis. Only its
forward implication is required, not its converse. -/
def JacobiSupport : Prop :=
  ∀ n, coeff 3 n = true → ∃ k : Nat, 2*n = k*(k+1)

theorem modThree (jacobi : JacobiSupport) (t : Nat) (ht : t % 2 = 1)
    (hbig : 3 < t) (r : Nat) :
    ∃ n, n ≤ t-2 ∧ n % 3 = r % 3 ∧ coeff t n = true := by
  by_cases hr0 : r % 3 = 0
  · exact ⟨0, by omega, by omega, constant t⟩
  by_cases hr1 : r % 3 = 1
  · exact ⟨1, by omega, by omega, by rw [linear, ht]; rfl⟩
  obtain ⟨h, u, he, hu⟩ := decompose (t-3) (by omega)
  have hh : 1 ≤ h := by
    apply Classical.byContradiction
    intro heq
    rw [show h = 0 by omega, Nat.pow_zero, Nat.one_mul] at he
    omega
  have hl : 2^h ≤ t-3 := Nat.le_of_dvd (by omega) ⟨u, he⟩
  have hp := pow_mod3 h
  have hD : 2 ≤ 2^h :=
    Nat.le_of_dvd (Nat.pow_pos (by decide)) (Nat.pow_dvd_pow 2 hh)
  have hn : ∃ n : Nat, 2^h ≤ n ∧ n ≤ 2^h+1 ∧ n%3 = 2 := by
    by_cases w : 2^h % 3 = 2
    · exact ⟨2^h, by omega, by omega, w⟩
    · exact ⟨2^h+1, by omega, by omega, by omega⟩
  obtain ⟨n, hn, hn', hn3⟩ := hn
  have hzero : coeff 3 n = false := by
    apply Bool.not_eq_true _ |>.mp
    intro c
    obtain ⟨k, hk⟩ := jacobi n c
    have hmod : 2*n%3 = k%3*((k+1)%3)%3 := by rw [hk, Nat.mul_mod]
    have tab : ∀ x : Fin 3, x.val*((x.val+1)%3)%3 ≠ 1 := by decide +kernel
    have hx := tab ⟨k%3, by omega⟩
    change k%3*((k%3+1)%3)%3 ≠ 1 at hx
    rw [show (k%3+1)%3 = (k+1)%3 by omega] at hx
    omega
  refine ⟨n, by omega, by omega, ?_⟩
  rw [show t = 3+2^h*u by omega, perturb _ _ _ hh hu _ hn', step, if_pos hn, hzero]
  rcases (show n-2^h = 0 ∨ n-2^h = 1 by omega) with e | e
  · rw [e, constant]; rfl
  · rw [e, linear]; rfl


/-- An exact packed implementation; no truncation in the packed words. -/
private def packedBlock (d v : Nat) : Nat → Nat
  | 0 => v
  | t+1 =>
    let w := packedBlock d v t
    w ^^^ (w <<< d)

private def packed (t : Nat) : Nat → Nat
  | 0 => 1
  | D+1 => packedBlock (D+1) (packed t D) t

private theorem packedBlock_eq (d v t : Nat) (a : Series)
    (ha : ∀ i, v.testBit i = a i) (n : Nat) :
    (packedBlock d v t).testBit n = block d a t n := by
  induction t generalizing n with
  | zero => exact ha n
  | succ t ih =>
    simp only [packedBlock, Nat.testBit_xor, Nat.testBit_shiftLeft, ih, block, step]
    by_cases h : d ≤ n <;> simp [h]

private theorem packed_eq (t D n : Nat) :
    (packed t D).testBit n = jet t D n := by
  induction D generalizing n with
  | zero =>
    rw [packed, show 1 = 2^0 by rfl, Nat.testBit_two_pow, jet]
    simp [eq_comm]
  | succ D ih => exact packedBlock_eq _ _ _ _ ih n

/-- A genuine Frobenius period, uniformly in t, for any power-of-two cutoff. -/
theorem period (h t n : Nat) (hn : n < 2^h) :
    coeff t n = coeff (t % 2^h) n := by
  have aux (D : Nat) : ∀ j, j < 2^h → jet t D j = jet (t % 2^h) D j := by
    induction D with
    | zero => exact fun _ _ => rfl
    | succ D ih =>
      intro j hj
      have hlt : j < 2^h*(D+1) := by rw [Nat.mul_succ]; omega
      calc
        jet t (D+1) j =
            block (D+1) (jet t D) (t%2^h + 2^h*(t/2^h)) j := by
              rw [Nat.mod_add_div, jet]
        _ = jet (t%2^h) (D+1) j := by
          rw [block_add, block_pow, below _ _ _ _ hlt, jet]
          exact block_approx (N := j) (fun k hk => ih k (by omega)) _ _ j (by omega)
  exact aux n n hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem packed_test :
    (List.range 16).all (fun i =>
      let w := packed (2*i+1) 31
      (List.range 4).all fun r =>
        (List.range 8).any fun n =>
          (4*n+r+2 < 32) && w.testBit (4*n+r+2)) = true := by
  decide +kernel

/-- The literal p=2 obstruction to Keith-Zanello Conjecture B, including
the passage from the finite test to all odd exponents. -/
theorem obstruction (t r : Nat) (ht : t % 2 = 1) (hr : r < 4) :
    ∃ n, 4*n+r+2 < 32 ∧ coeff t (4*n+r+2) = true := by
  let i := (t % 32)/2
  have hi : i < 16 := by unfold i; omega
  have ht' : t % 2^5 = 2*i+1 := by unfold i; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp packed_test i
    (List.mem_range.mpr hi)) r (List.mem_range.mpr hr)
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp h
  have hpair : 4*n+r+2 < 32 ∧ (packed (2*i+1) 31).testBit (4*n+r+2) = true := by
    simpa using hn
  refine ⟨n, hpair.1, ?_⟩
  rw [period 5 _ _ hpair.1, ht', ← stable _ 31 _ (by omega), ← packed_eq]
  exact hpair.2

/-- The arithmetic implication of a good-prime annihilation in Conjecture A.
Neither the existence of the lift nor the density theorem is assumed silently. -/
theorem progression_of_killed {p t r : Nat} (hp : (p+1) % 24 = 0)
    (hr : p^2 ∣ 24*r+t) (a : Series) (liftEq : ∀ m, a (24*m+t) = coeff t m)
    (hk : Killed p a) (n k : Nat) (hk0 : 0 < k) (hkp : k < p) :
    coeff t (p^2*n+k*p+r) = false := by
  obtain ⟨z, hz⟩ := hr
  have hnot : ¬ p ∣ 24*k := by
    intro hd
    obtain ⟨v, hv⟩ := Nat.dvd_iff_mod_eq_zero.mpr hp
    have h : p ∣ (p+1)*k := by
      rw [hv, Nat.mul_comm 24, Nat.mul_assoc]
      exact Nat.dvd_trans hd (Nat.dvd_mul_left _ v)
    rw [Nat.succ_mul, Nat.dvd_add_right (Nat.dvd_mul_right _ _)] at h
    exact (Nat.not_le.mpr hkp) (Nat.le_of_dvd hk0 h)
  let m := p*(24*n+z)+24*k
  have hm : ¬ p ∣ m := by
    unfold m
    rwa [Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
  have hi : 24*(p^2*n+k*p+r)+t = p*m := by
    unfold m
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc, hz,
      Nat.pow_two, Nat.mul_add p (p*(24*n+z)), ← Nat.mul_assoc p p,
      Nat.mul_add (p*p), Nat.mul_left_comm (p*p) 24, Nat.mul_left_comm p 24 k,
      Nat.mul_comm p k]
    omega
  have he := hk m
  rw [hecke, if_neg hm, Bool.xor_false] at he
  rwa [← liftEq, hi]

theorem progression_exists {p t : Nat} (hp : (p+1) % 24 = 0)
    (a : Series) (liftEq : ∀ m, a (24*m+t) = coeff t m) (hk : Killed p a) :
    ∃ r, r < p^2 ∧ ∀ n k, 0 < k → k < p → coeff t (p^2*n+k*p+r) = false := by
  have hp2 : 0 < p^2 := Nat.pow_pos (by omega)
  have hpmod : p^2 % 24 = 1 := by
    rw [Nat.pow_two, Nat.mul_mod, show p % 24 = 23 by omega]
  let w := p^2 / 24 * t
  have he : 24*w + t = p^2*t := by
    unfold w
    rw [← Nat.mul_assoc, ← Nat.succ_mul, show Nat.succ (24*(p^2/24)) = p^2 by omega]
  have hd : p^2 ∣ 24*(w % p^2) + t := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.add_mod, he, Nat.mul_mod_right]
  exact ⟨w % p^2, Nat.mod_lt _ hp2, progression_of_killed hp hd a liftEq hk⟩

end Eta

namespace Support

/-- A family of series W with a replacement operator away from the bad
indices. In applications Good m means gcd(m,M)=1, p is a prime divisor
of gcd(n,M), and q is chosen by matching Frobenius away from M. -/
def Matching (W : Series → Prop) (Good : Nat → Prop) : Prop :=
  ∀ n, 0 < n → ¬Good n → ∃ p q, 1 < p ∧ p ∣ n ∧ 0 < q ∧
    (∀ a, W a → W (hecke p a) ∧ hecke p a = hecke q a) ∧
    (∀ m, Good m → Good (q*m)) ∧
    (∀ m, Good m → q ∣ m → Good (m/q))

/-- Descent without choosing a least nonzero index. If the second term
of the Hecke formula cancels the first, it already supplies the strictly
smaller witness needed for induction. -/
theorem escape {W : Series → Prop} {Good : Nat → Prop}
    (matchOps : Matching W Good) (a : Series) (ha : W a)
    (n : Nat) (hn : 0 < n) (hc : a n = true) :
    ∃ m, 0 < m ∧ Good m ∧ a m = true := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases hgood : Good n
    · exact ⟨n, hn, hgood, hc⟩
    obtain ⟨p, q, hp, hd, hq, hm, hmul, hdiv⟩ := matchOps n hn hgood
    obtain ⟨hw, he⟩ := hm a ha
    have hn' := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega : 0 < p)
    have hlt := Nat.div_lt_self hn hp
    by_cases hback : p ∣ n/p ∧ a (n/p/p) = true
    · have hp' := Nat.div_pos (Nat.le_of_dvd hn' hback.1) (by omega : 0 < p)
      exact ih _ (Nat.lt_trans (Nat.div_lt_self hn' hp) hlt) a ha hp' hback.2
    have hmid : hecke p a (n/p) = true := by
      rw [hecke, Nat.mul_div_cancel' hd, hc]
      split
      · next h =>
          rw [(Bool.not_eq_true _).mp (fun c => hback ⟨h, c⟩)]; rfl
      · rfl
    obtain ⟨m, hm0, hg, hval⟩ := ih _ hlt (hecke p a) hw hn' hmid
    rw [he, hecke] at hval
    by_cases hfront : a (q*m) = true
    · exact ⟨q*m, Nat.mul_pos hq hm0, hmul m hg, hfront⟩
    rw [(Bool.not_eq_true _).mp hfront] at hval
    split at hval
    · next h =>
        exact ⟨m/q, Nat.div_pos (Nat.le_of_dvd hm0 h) hq, hdiv m hg h,
          by simpa using hval⟩
    · contradiction

private theorem repetition {α : Type} (states : List α) (r : Nat → α)
    (mem : ∀ i, r i ∈ states) : ∃ i j, i < j ∧ r i = r j := by
  induction states generalizing r with
  | nil => simpa using mem 0
  | cons x xs ih =>
    by_cases h : ∃ i, r i = x
    · obtain ⟨i, hi⟩ := h
      by_cases h' : ∃ j, i < j ∧ r j = x
      · obtain ⟨j, hj, hj'⟩ := h'
        exact ⟨i, j, hj, hi.trans hj'.symm⟩
      have sub (k : Nat) : r (i+1+k) ∈ xs := by
        rcases List.mem_cons.mp (mem (i+1+k)) with he | hm
        · exact (h' ⟨_, by omega, he⟩).elim
        · exact hm
      obtain ⟨s, t, hs, he⟩ := ih (fun k => r (i+1+k)) sub
      exact ⟨i+1+s, i+1+t, by omega, he⟩
    · exact ih r fun k => (List.mem_cons.mp (mem k)).resolve_left (fun he => h ⟨k, he⟩)

private def words : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | n+1 =>
    [(false, false), (false, true), (true, false), (true, true)].flatMap
      (fun x => (words n).map (x :: ·))

private theorem words_mem (l : List (Bool × Bool)) : l ∈ words l.length := by
  induction l with
  | nil => simp [words]
  | cons x l ih =>
    rw [List.length_cons, words, List.mem_flatMap]
    refine ⟨x, ?_, List.mem_map.mpr ⟨l, ih, rfl⟩⟩
    rcases x with ⟨x, y⟩
    cases x <;> cases y <;> simp

private theorem hecke_step {p : Nat} (hp : 0 < p) (a : Series) (u n : Nat) :
    hecke p a (p^(n+1)*u) = (a (p^(n+2)*u) ^^ a (p^n*u)) := by
  have e (j : Nat) : p^(j+1)*u = p*(p^j*u) := by
    rw [Nat.pow_succ, Nat.mul_comm (p^j), Nat.mul_assoc]
  rw [hecke, e (n+1), e n, if_pos (Nat.dvd_mul_right p _), Nat.mul_div_cancel_left _ hp]

/-- Pure periodicity of the full p-power sequence in a finite Hecke-stable
family, not merely eventual periodicity. No matrix inverse is needed. -/
theorem periodic {p : Nat} (hp : 0 < p) (forms : List Series)
    (closed : ∀ a, a ∈ forms → hecke p a ∈ forms) (u : Nat) :
    ∃ d, 0 < d ∧ ∀ n, ∀ a, a ∈ forms → a (p^(n+d)*u) = a (p^n*u) := by
  let state := fun (i : Nat) (a : Series) => (a (p^i*u), a (p^(i+1)*u))
  obtain ⟨i, j, hij, he⟩ := repetition (words forms.length)
    (fun n => forms.map (state n)) (by
      intro k
      simpa only [List.length_map] using words_mem (forms.map (state k)))
  let d := j-i
  have hd : i+d = j := by unfold d; omega
  let ok := fun (n : Nat) => ∀ a, a ∈ forms → a (p^(n+d)*u) = a (p^n*u)
  have pair : ok i ∧ ok (i+1) := by
    have h : ∀ a, a ∈ forms → state i a = state j a := List.map_inj_left.mp he
    constructor
    · intro a ha
      rw [hd]
      exact (congrArg Prod.fst (h a ha)).symm
    · intro a ha
      rw [show i+1+d = j+1 by omega]
      exact (congrArg Prod.snd (h a ha)).symm
  have eqn (n : Nat) (hm : ok (n+1)) (a : Series) (ha : a ∈ forms) :
      (a (p^(n+2+d)*u) ^^ a (p^(n+d)*u)) = (a (p^(n+2)*u) ^^ a (p^n*u)) := by
    have h := hm (hecke p a) (closed a ha)
    rw [show n+1+d = n+d+1 by omega, hecke_step hp, hecke_step hp,
        show n+d+2 = n+2+d by omega] at h
    exact h
  have rewind (k : Nat) (hk : ok k ∧ ok (k+1)) : ok 0 ∧ ok 1 := by
    induction k with
    | zero => exact hk
    | succ k ih =>
      apply ih
      refine ⟨?_, hk.1⟩
      intro a ha
      have h := eqn k hk.1 a ha
      rw [hk.2 a ha] at h
      exact Bool.xor_right_inj.mp h
  have base := rewind i pair
  refine ⟨d, by unfold d; omega, ?_⟩
  have all (n : Nat) : ok n ∧ ok (n+1) := by
    induction n with
    | zero => exact base
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      intro a ha
      have h := eqn n ih.2 a ha
      rw [ih.1 a ha] at h
      exact Bool.xor_left_inj.mp h
  exact fun n => (all n).1


/-- Any one good q suffices for infinitude, assuming closure under that
one operator and a positive exponent e returning 1 modulo 24*M.
For gcd(q,24*M)=1 the latter input follows from Euler's theorem. -/
theorem infinitelyOften {q M e t : Nat} (hq : 1 < q) (hM : 0 < M) (ht : 0 < t)
    (he : 0 < e) (ret : q^e % (24*M) = 1)
    (forms : List Series) (closed : ∀ a, a ∈ forms → hecke q a ∈ forms)
    (a : Series) (ha : a ∈ forms) (jetEq : ∀ n, a (24*n+t) = Eta.coeff t n)
    (r : Nat) (witness : Eta.coeff t r = true) (bound : Nat) :
    ∃ n, bound ≤ n ∧ n % M = r % M ∧ Eta.coeff t n = true := by
  induction bound with
  | zero => exact ⟨r, Nat.zero_le _, rfl, witness⟩
  | succ bound ih =>
    obtain ⟨n, hn, hm, hc⟩ := ih
    let u := 24*n+t
    obtain ⟨d, hd, hperiod⟩ := periodic (by omega : 0 < q) forms closed u
    have hreturn (i : Nat) : a (q^(i*d)*u) = a u := by
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.succ_mul, hperiod _ a ha, ih]
    have hmod : q^(e*d) % (24*M) = 1 := by
      rw [Nat.pow_mul, Nat.pow_mod, ret, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
    let w := q^(e*d) / (24*M)
    have eq : q^(e*d) = 1 + 24*M*w := by
      have h := Nat.mod_add_div (q^(e*d)) (24*M)
      rw [hmod] at h
      exact h.symm
    have hw : 0 < w := by
      have h := Nat.one_lt_pow (Nat.ne_of_gt (Nat.mul_pos he hd)) hq
      by_cases hz : w = 0
      · rw [hz, Nat.mul_zero] at eq; omega
      · exact Nat.pos_of_ne_zero hz
    have hu : 0 < u := by unfold u; omega
    have hidx : 24*(n+M*(w*u))+t = q^(e*d)*u := by
      rw [eq, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc (24*M), Nat.mul_assoc 24]
      unfold u
      omega
    have hlt := Nat.lt_add_of_pos_right (n := n) (Nat.mul_pos hM (Nat.mul_pos hw hu))
    refine ⟨n+M*(w*u), by omega, (Nat.add_mul_mod_self_left _ _ _).trans hm, ?_⟩
    rw [← jetEq, hidx, hreturn]
    exact (jetEq n).trans hc

end Support

#print axioms B19.selfSimilar_iff
#print axioms B19.p31
#print axioms Eta.stable
#print axioms Eta.modTwo
#print axioms Eta.evenExponent
#print axioms Eta.perturb
#print axioms Eta.modThree
#print axioms Eta.period
#print axioms Eta.obstruction
#print axioms Eta.progression_exists
#print axioms Support.escape
#print axioms Support.periodic
#print axioms Support.infinitelyOften

end Parity
