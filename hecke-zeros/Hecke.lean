import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Zeros of Hecke Eisenstein series

A formalization for the full residue-class series of §9(vi) in
Carrillo Santana, Cornelissen and Ringeling, arXiv:2509.16108v3.

The main results in namespace Hecke are:
* levelSeven, oddArc, small, counterexample_iff — the circular counterexample and the two smaller odd levels.
* four, zeroLabelTie — minimizing denominator candidates.
* classCriterion — local dichotomy in the upper half-plane.
* limit_iff, finiteLimit — pointwise and local Hausdorff limits in the closed domain.
* levelOneLimit — ordinary Hausdorff convergence for level one.
* escapeAll, boundedHeight, noEuclideanLimit, sphericalLimit — higher levels.

The series definition G and its convergent zero predicate IsZero occur near the start.
The full closed domain is closedF. Infinity is treated by the chordal distance chordInf.
The final commands list the axioms used by the main theorems.
-/

/-! ## Major -/

section
namespace Hecke
open Filter Topology EisensteinSeries UpperHalfPlane

/-- No nontrivial integral linear denominator vanishes in the upper half-plane. -/
theorem lin_ne (v : Fin 2 → ℤ) (hv : v ≠ 0) (z : ℂ) (hz : 0 < z.im) :
    (v 0 : ℂ) * z + (v 1 : ℂ) ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (mul_pos (r_pos ⟨z, hz⟩) (norm_pos_iff.mpr hv))
    (r_mul_max_le ⟨z, hz⟩ hv)

/-- A single summable majorant on a neighborhood of the arc point. -/
theorem major {ι : Type} (v : ι → Fin 2 → ℤ) (hv : Function.Injective v) (hn : ∀ i, v i ≠ 0)
    (A : ℂ → ℂ) (p : ℂ) (hp : 0 < p.im) (hc : ContinuousAt A p) :
    ∃ b : ι → ℝ, Summable b ∧
      ∀ᶠ z in 𝓝 p, ∀ i, ‖A z / ((v i 0 : ℂ) * z + (v i 1 : ℂ))‖ ^ 4 ≤ b i := by
  let B := p.im / 2
  have hB : 0 < B := half_pos hp
  let R := |p.re| + 1
  let C := ‖A p‖ + 1
  let w : ℍ := ⟨⟨R, B⟩, hB⟩
  refine ⟨fun i => C ^ 4 * (r w ^ (-(4 : ℝ)) * ‖v i‖ ^ (-(4 : ℝ))), ?_, ?_⟩
  · exact (((summable_one_div_norm_rpow (show (2 : ℝ) < 4 by norm_num)).comp_injective
      hv).mul_left (r w ^ (-(4 : ℝ)))).mul_left (C ^ 4)
  have hRe : ∀ᶠ z in 𝓝 p, |z.re| < R :=
    (Complex.continuous_re.abs.tendsto p).eventually_lt_const (lt_add_one _)
  have hIm : ∀ᶠ z in 𝓝 p, B < z.im :=
    (Complex.continuous_im.tendsto p).eventually_const_lt (half_lt_self hp)
  have hA : ∀ᶠ z in 𝓝 p, ‖A z‖ < C :=
    hc.norm.tendsto.eventually_lt_const (lt_add_one _)
  filter_upwards [hRe, hIm, hA] with z hzR hzB hzA i
  have hstrip : (⟨z, hB.trans hzB⟩ : ℍ) ∈ verticalStrip R B := ⟨hzR.le, hzB.le⟩
  have h := summand_bound_of_mem_verticalStrip (show (0 : ℝ) ≤ 4 by norm_num) (v i) hB hstrip
  rw [norm_div, div_pow, div_eq_mul_inv]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzA.le 4) ?_
    (inv_nonneg.mpr (pow_nonneg (norm_pos_iff.mpr (lin_ne _ (hn i) z (hB.trans hzB))).le 4))
    (by positivity)
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (r_pos _).le,
    Real.rpow_ofNat] using h

end Hecke
end

/-! ## Lattice -/

section
/-! The series here is the full residue-class sum, with no primitivity
condition on lattice points. HasSum records convergence as well as the value. -/
namespace Hecke
open Filter Topology
noncomputable section

abbrev Vec := Fin 2 → ℤ

def lin (x : Vec) (z : ℂ) := (x 0 : ℂ) * z + (x 1 : ℂ)

def residue (N A B : ℤ) : Set Vec :=
  {v | v ≠ 0 ∧ v 0 ≡ A [ZMOD N] ∧ v 1 ≡ B [ZMOD N]}

def IsZero (P : Set Vec) (k : ℕ) (z : ℂ) :=
  HasSum (fun v : P => (1 / lin v.val z)^k) 0

def G (N A B : ℤ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' v : residue N A B, 1 / (lin v.val z)^k

theorem IsZero.G_eq_zero {N A B : ℤ} {k : ℕ} {z : ℂ}
    (h : IsZero (residue N A B) k z) : G N A B k z = 0 := by
  simpa only [G, div_pow, one_pow] using (show HasSum _ _ from h).tsum_eq

/-- Interior of the usual modular fundamental domain. -/
def interiorF : Set ℂ := {z | 0 < z.im ∧ |z.re| < 1/2 ∧ 1 < ‖z‖}

/-- For every sufficiently large natural weight (in particular every
sufficiently large even weight), a convergent zero at distance O(1/k). -/
def Acc (P : Set Vec) (p : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∃ z ∈ interiorF, ‖z-p‖ ≤ C / (k:ℝ) ∧ IsZero P k z

theorem interiorF_mem {p : ℂ} (hp : p ∈ interiorF) : interiorF ∈ 𝓝 p := by
  exact inter_mem ((Complex.continuous_im.tendsto p).eventually_const_lt hp.1)
    (inter_mem ((Complex.continuous_re.abs.tendsto p).eventually_lt_const hp.2.1)
      (continuous_norm.continuousAt.eventually_const_lt hp.2.2))

end
end Hecke
end

/-! ## Locus -/

section
namespace Hecke
open Filter Topology

/-- Ties are counted up to sign. The two vectors must minimize in the
same residue class. -/
def Tie (P : Set Vec) (p : ℂ) : Prop :=
  ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ u ≠ -v ∧ ‖lin u p‖ = ‖lin v p‖ ∧
    ∀ i ∈ P, ‖lin u p‖ ≤ ‖lin i p‖

def Limiting (P : Set Vec) (p : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, Even k →
    ∃ z : ℂ, 0 < z.im ∧ dist z p < ε ∧ IsZero P k z

def Excluded (P : Set Vec) (p : ℂ) : Prop :=
  ∃ U ∈ 𝓝 p, ∀ᶠ k : ℕ in atTop, Even k → ∀ z ∈ U, ¬ IsZero P k z

def anyTie (N : ℤ) (p : ℂ) : Prop := ∃ A B : ℤ, Tie (residue N A B) p

end Hecke
end

/-! ## Four -/

section
namespace Hecke

private theorem smallRep (N A i : ℤ) (hA : 0 ≤ A) (hAN : A < N)
    (hi : i ≡ A [ZMOD N]) (hi' : |(i : ℝ)| < N) :
    i = A ∨ i = A - N := by
  have ht : -N < i ∧ i < N := by exact_mod_cast abs_lt.mp hi'
  by_cases h : i = A
  · exact Or.inl h
  right
  rcases lt_or_gt_of_ne h with hl|hl
  · have hN := Int.le_of_dvd (sub_pos.mpr hl) hi.dvd
    by_contra hne
    have hp : 0 < A-i-N := by omega
    have := Int.le_of_dvd hp (dvd_sub hi.dvd (dvd_refl N))
    omega
  · have := Int.le_of_dvd (sub_pos.mpr hl) hi.symm.dvd
    omega

private theorem centered (N B : ℤ) (hB : 0 ≤ B) (hBN : B < N)
    (s : ℝ) (hs : |s| ≤ (N:ℝ)/2) :
    ∃ j : ℤ, j ≡ B [ZMOD N] ∧ |s+j| ≤ (N:ℝ)/2 := by
  have hb : (0:ℝ) ≤ B := by exact_mod_cast hB
  have hb' : (B:ℝ) < N := by exact_mod_cast hBN
  rcases abs_le.mp hs with ⟨hl,hr⟩
  by_cases h : s + B ≤ (N:ℝ)/2
  · exact ⟨B, Int.ModEq.refl _, abs_le.mpr ⟨by linarith, h⟩⟩
  · refine ⟨B-N, Int.modEq_iff_dvd.mpr ?_, ?_⟩
    · rw [sub_sub_cancel]
    · rw [Int.cast_sub]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For a nonzero residue class, all minimizers in the closed fundamental
region belong to a list of at most four lattice points. -/
theorem four (N A B : ℤ) (hA : 0 ≤ A) (hAN : A < N) (hB : 0 ≤ B) (hBN : B < N)
    (hab : A ≠ 0 ∨ B ≠ 0) (z : ℂ) (hx : |z.re| ≤ 1/2) (hu : 1 ≤ Complex.normSq z)
    (m n : ℤ) (hm : m ≡ A [ZMOD N]) (hn : n ≡ B [ZMOD N])
    (hmin : ∀ i j : ℤ, i ≡ A [ZMOD N] → j ≡ B [ZMOD N] →
      (i,j) ≠ (0,0) → ‖(m:ℂ)*z+n‖ ≤ ‖(i:ℂ)*z+j‖) :
    (m = A ∨ m = A-N) ∧ (n = B ∨ n = B-N) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (lt_of_le_of_lt hA hAN)
  have hbound (i j : ℤ) (hi : i ≡ A [ZMOD N]) (hj : j ≡ B [ZMOD N]) :
      ((m:ℝ)*z.re+n)^2 + ((m:ℝ)*z.im)^2 ≤
        ((i:ℝ)*z.re+j)^2 + ((i:ℝ)*z.im)^2 := by
    have hij : (i,j) ≠ (0,0) := by
      rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [Int.modEq_iff_dvd, sub_zero] at hi hj
      rcases hab with ha|hb
      · exact (not_le.mpr hAN) (Int.le_of_dvd (lt_of_le_of_ne hA (.symm ha)) hi)
      · exact (not_le.mpr hBN) (Int.le_of_dvd (lt_of_le_of_ne hB (.symm hb)) hj)
    have he := pow_le_pow_left₀ (norm_nonneg _) (hmin i j hi hj hij) 2
    rw [Complex.sq_norm, Complex.sq_norm] at he
    simpa [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] using he
  have hy : 3/4 ≤ z.im^2 := by
    rw [Complex.normSq_apply] at hu
    rcases abs_le.mp hx with ⟨hl,hr⟩
    nlinarith
  obtain ⟨i,hi,his⟩ := centered N A hA hAN 0 (by rw [abs_zero]; linarith)
  rw [zero_add] at his
  have hix : |(i:ℝ)*z.re| ≤ (N:ℝ)/2 := by
    rw [abs_mul]
    have := mul_le_mul his hx (abs_nonneg _) (by linarith)
    linarith
  obtain ⟨j,hj,hjs⟩ := centered N B hB hBN _ hix
  have hms : |(m:ℝ)| < N := by
    by_contra! hc
    have hm2 : (N:ℝ)^2 ≤ (m:ℝ)^2 := by
      rw [← sq_abs (m:ℝ)]
      exact pow_le_pow_left₀ hN.le hc _
    have hj2 := pow_le_pow_left₀ (abs_nonneg _) hjs 2
    have hi2 := pow_le_pow_left₀ (abs_nonneg _) his 2
    rw [sq_abs] at hj2 hi2
    have hbig := mul_le_mul_of_nonneg_right hm2 (sq_nonneg z.im)
    have hsmall := mul_le_mul_of_nonneg_right hi2 (sq_nonneg z.im)
    have hg := mul_le_mul_of_nonneg_left hy (sq_nonneg (N:ℝ))
    linarith only [hbig, hsmall, hg, hj2, sq_pos_of_pos hN,
      hbound i j hi hj, sq_nonneg ((m:ℝ)*z.re+n)]
  have hmx : |(m:ℝ)*z.re| < (N:ℝ)/2 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hx (abs_nonneg (m:ℝ))
    linarith
  obtain ⟨j',hj',hjs'⟩ := centered N B hB hBN _ hmx.le
  have hlim : |(m:ℝ)*z.re+n| ≤ (N:ℝ)/2 := by
    have hl := hbound m j' hm hj'
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hjs' 2
    rw [sq_abs] at h2
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_abs]
    linarith only [hl, h2]
  have hns : |(n:ℝ)| < N := by
    rcases abs_le.mp hlim with ⟨hl,hr⟩
    rcases abs_lt.mp hmx with ⟨hl',hr'⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨smallRep N A m hA hAN hm hms, smallRep N B n hB hBN hn hns⟩

end Hecke
end

/-! ## Chart -/

section
namespace Hecke
open Filter Topology

/-- A nonconstant linear fractional transformation has a holomorphic local
inverse at every finite image point. -/
theorem chartGen (a b c d p : ℂ) (hdet : a*d - b*c ≠ 0) (hb : c*p+d ≠ 0) :
    let W := fun z : ℂ => (a*z+b)/(c*z+d)
    ∃ g : ℂ → ℂ, g (W p) = p ∧ ∀ᶠ w in 𝓝 (W p), DifferentiableAt ℂ g w ∧ W (g w) = w := by
  intro W
  let D := fun w : ℂ => a - c*w
  let g := fun w : ℂ => (d*w-b) / D w
  have hp : W p * (c*p+d) = a*p+b := div_mul_cancel₀ _ hb
  have hd : D (W p) ≠ 0 := by
    have h : D (W p) * (c*p+d) = a*d - b*c := by
      unfold D
      linear_combination -c * hp
    exact left_ne_zero_of_mul (h ▸ hdet)
  refine ⟨g, ?_, ?_⟩
  · apply (div_eq_iff hd).mpr
    unfold D
    linear_combination hp
  have hc : ContinuousAt D (W p) := by unfold D; fun_prop
  filter_upwards [hc.eventually_ne hd] with w hw
  refine ⟨DifferentiableAt.div (by fun_prop) (by unfold D; fun_prop) hw, ?_⟩
  have hg : g w * D w = d*w-b := div_mul_cancel₀ _ hw
  unfold D at hg
  have hb' : c * g w + d ≠ 0 := by
    have h : (c * g w + d) * D w = a*d - b*c := by
      unfold D
      linear_combination c * hg
    exact left_ne_zero_of_mul (h ▸ hdet)
  apply (div_eq_iff hb').mpr
  linear_combination hg

/-- Local inversion for the ratio of the two leading denominators. -/
theorem chart (a : ℕ) (p : ℂ) (hb : (-(a:ℂ)-1)*p + 2 ≠ 0) :
    let W := fun z : ℂ => ((a:ℂ)*z + 2) / ((-(a:ℂ)-1)*z + 2)
    ∃ g : ℂ → ℂ, g (W p) = p ∧ ∀ᶠ w in 𝓝 (W p), DifferentiableAt ℂ g w ∧ W (g w) = w := by
  apply chartGen a 2 (-(a:ℂ)-1) 2 p _ hb
  rw [show (a:ℂ)*2 - 2*(-(a:ℂ)-1) = 4*a + 2 by ring]
  exact_mod_cast (by omega : 4*a + 2 ≠ 0)

end Hecke
end

/-! ## Tail -/

section
open Filter Topology
namespace Hecke

/-- A summable fourth-power majorant and strict inequalities at one point
give a neighborhood on which all the moduli have a common bound below one. -/
private theorem ratioBound {ι : Type} (f : ι → ℂ → ℂ) (p : ℂ)
    (hf : ∀ i, ContinuousAt (f i) p) (hlt : ∀ i, ‖f i p‖ < 1)
    (b : ι → ℝ) (hb : Summable b)
    (hbound : ∀ᶠ z in 𝓝 p, ∀ i, ‖f i z‖ ^ 4 ≤ b i) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ z in 𝓝 p, ∀ i, ‖f i z‖ ≤ q := by
  let E := {i | ¬ b i < (1/2 : ℝ)^4}
  have hE : E.Finite :=
    eventually_cofinite.mp (hb.tendsto_cofinite_zero.eventually_lt_const (by norm_num))
  have hEv : ∀ᶠ q in 𝓝[<] (1 : ℝ), ∀ i ∈ E, ‖f i p‖ < q :=
    (eventually_all_finite hE).mpr fun i _ => nhdsWithin_le_nhds (Ioi_mem_nhds (hlt i))
  have ha : ∀ᶠ q in 𝓝[<] (1 : ℝ), 1/2 < q :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  have hu : ∀ᶠ q in 𝓝[<] (1 : ℝ), q < 1 := self_mem_nhdsWithin
  obtain ⟨q, hq, hq', hqE⟩ := (ha.and (hu.and hEv)).exists
  refine ⟨q, (show (0 : ℝ) < 1/2 by norm_num).le.trans hq.le, hq', ?_⟩
  have hsmall : ∀ᶠ z in 𝓝 p, ∀ i ∈ E, ‖f i z‖ < q :=
    (eventually_all_finite hE).mpr fun i hi =>
      (hf i).norm.eventually (Iio_mem_nhds (hqE i hi))
  filter_upwards [hsmall, hbound] with z hz hz' i
  by_cases hi : i ∈ E
  · exact (hz i hi).le
  · have hi' : b i < (1/2 : ℝ)^4 := not_not.mp hi
    exact (le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (by norm_num : (0 : ℝ) ≤ 1/2) ((hz' i).trans hi'.le)).trans hq.le

/-- Uniform smallness and holomorphy of the normalized tail for every
sufficiently large exponent. -/
theorem tailLocal {ι : Type} (f : ι → ℂ → ℂ) (p : ℂ)
    (hf : ∀ᶠ z in 𝓝 p, ∀ i, DifferentiableAt ℂ (f i) z)
    (hlt : ∀ i, ‖f i p‖ < 1) (b : ι → ℝ) (hb : Summable b)
    (hbound : ∀ᶠ z in 𝓝 p, ∀ i, ‖f i z‖ ^ 4 ≤ b i) :
    ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ᶠ k : ℕ in atTop,
      (DifferentiableOn ℂ (fun z => ∑' i, (f i z)^k) U ∧
      ∀ z ∈ U, ‖∑' i, (f i z)^k‖ < 1/10 ∧ Summable (fun i => (f i z)^k)) := by
  obtain ⟨q, hq, hq', hqf⟩ :=
    ratioBound f p (fun i => (hf.self_of_nhds i).continuousAt) hlt b hb hbound
  obtain ⟨U, hsub, hU, hp⟩ := mem_nhds_iff.mp (hf.and (hbound.and hqf))
  refine ⟨U, hU.mem_nhds hp, hU, ?_⟩
  have hlim : Tendsto (fun k : ℕ => q^(k-4) * ∑' i, b i) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').comp
        (tendsto_sub_atTop_nat 4)).mul_const (∑' i, b i))
  filter_upwards [eventually_ge_atTop 4, hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/10)]
    with k hk hk'
  have hmaj (i : ι) (z : ℂ) (hz : z ∈ U) :
      ‖(f i z)^k‖ ≤ q^(k-4) * b i := by
    rw [norm_pow]
    calc
      _ = ‖f i z‖^(k-4) * ‖f i z‖^4 := by rw [← pow_add, Nat.sub_add_cancel hk]
      _ ≤ _ := by
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hsub hz).2.2 i) _)
          ((hsub hz).2.1 i) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hq _)
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i z => (f i z)^k) (hb.mul_left (q^(k-4))) ?_ hU hmaj, ?_⟩
  · exact fun i z hz => (((hsub hz).1 i).pow k).differentiableWithinAt
  · intro z hz
    exact ⟨lt_of_le_of_lt (tsum_of_norm_bounded (hb.hasSum.mul_left (q^(k-4)))
      (fun i => hmaj i z hz)) hk',
      (hb.mul_left (q^(k-4))).of_norm_bounded (fun i => hmaj i z hz)⟩

end Hecke
end

/-! ## Disk -/

section
namespace Hecke

/-- The elementary exponential chart stays in an explicit neighbourhood of the target. -/
theorem diskEst (w ξ s : ℂ) (k : ℕ) (hk : 0 < k) (hξ : ‖ξ‖ = 1)
    (hw : ‖ξ - w‖ ≤ 7 / (k : ℝ)) (hs : ‖s‖ ≤ 1) :
    ‖ξ * Complex.exp (s / (k:ℂ)) - w‖ ≤ 10 / (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : ‖s / (k : ℂ)‖ ≤ 1 / (k : ℝ) := by
    rw [Complex.norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hs hk0.le
  have hsk' := hsk.trans (div_le_self (by norm_num) hk1)
  calc
    _ ≤ ‖ξ * Complex.exp (s / (k : ℂ)) - ξ‖ + ‖ξ - w‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle _ _ _
    _ = ‖Complex.exp (s / (k : ℂ)) - 1‖ + ‖ξ - w‖ := by
      rw [← mul_sub_one, Complex.norm_mul, hξ, one_mul]
    _ ≤ 2 * (1 / (k : ℝ)) + 7 / (k : ℝ) :=
      add_le_add ((Complex.norm_exp_sub_one_le hsk').trans
        (mul_le_mul_of_nonneg_left hsk (by norm_num))) hw
    _ ≤ _ := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hk0.le

end Hecke
end

/-! ## Roots -/

section
namespace Hecke

/-- Rotate a unit complex number by one kth of the shortest angle that takes
its kth power to -1. This gives a nearby root of the two-term model. -/
theorem nearRoot (w : ℂ) (hw : ‖w‖ = 1) (k : ℕ) (hk : 0 < k) :
    ∃ ξ : ℂ, ξ ^ k = -1 ∧ ‖ξ‖ = 1 ∧ ‖ξ - w‖ ≤ 7 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  let z := -(w ^ k)⁻¹
  have hz : ‖z‖ = 1 := by simp [z, hw]
  have he : Complex.exp (z.arg * Complex.I) = z := by
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
  let t : ℝ := z.arg / k
  let u := Complex.exp (t * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hp : u ^ k = z := by
    unfold u
    rw [← Complex.exp_nat_mul, ← mul_assoc]
    have hkt : (k : ℂ) * (t : ℂ) = z.arg := by
      unfold t
      exact_mod_cast mul_div_cancel₀ z.arg hk'.ne'
    rw [hkt, he]
  refine ⟨w * u, ?_, by rw [norm_mul, hw, hu, one_mul], ?_⟩
  · rw [mul_pow, hp]
    simp [z, hw']
  rw [← mul_sub_one, norm_mul, hw, one_mul]
  have ht : ‖(t : ℂ) * Complex.I‖ ≤ (7 / 2 : ℝ) / k := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    unfold t
    rw [abs_div, abs_of_pos hk']
    exact div_le_div_of_nonneg_right ((Complex.abs_arg_le_pi z).trans
      (by linarith [Real.pi_lt_d2])) hk'.le
  by_cases h : (k : ℝ) ≤ 7 / 2
  · refine (norm_sub_le u 1).trans ?_
    rw [hu, norm_one, le_div_iff₀ hk']
    linarith
  · have hs := ht.trans ((div_le_one hk').mpr (not_le.mp h).le)
    exact (Complex.norm_exp_sub_one_le hs).trans
      ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans (by apply le_of_eq; ring))

/-- The kth power at a point in the rescaled disk. -/
theorem scaledPow (ξ s : ℂ) (k : ℕ) (hk : 0 < k) (hr : ξ ^ k = -1) :
    (ξ * Complex.exp (s / (k : ℂ))) ^ k = -Complex.exp s := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_pow, hr, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hk0, neg_one_mul]

end Hecke
end

/-! ## ExpBound -/

section
namespace Hecke

/-- A uniform separation from zero on the boundary of the rescaled disk. -/
theorem expBound (s : ℂ) (hs : ‖s‖ = 1) : (1/5 : ℝ) ≤ ‖1 - Complex.exp s‖ := by
  have htail : ‖Complex.exp s - 1 - s‖ ≤ (3/4 : ℝ) := by
    calc
      _ = ‖Complex.exp s - ∑ m ∈ Finset.range 2, s ^ m / m.factorial‖ := by
        simp [sub_eq_add_neg, Finset.sum_range_succ_comm, add_assoc, Nat.factorial]
      _ ≤ ‖s‖ ^ 2 * ((Nat.succ 2 : ℝ) * (Nat.factorial 2 * (2 : ℕ) : ℝ)⁻¹) :=
        Complex.exp_bound hs.le (by decide)
      _ = _ := by norm_num [hs, Nat.factorial]
  have h := norm_sub_norm_le s (Complex.exp s - 1)
  rw [norm_sub_rev s] at h
  rw [norm_sub_rev]
  linarith only [h, hs, htail]

end Hecke
end

/-! ## MinMod -/

section
namespace Hecke

open Metric

/-- The maximum principle applied to the reciprocal forces a zero in the disk
if every boundary value has larger modulus than the value at its center. -/
theorem zeroOnDisk (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (Metric.closedBall c r))
    (hb : ∀ z ∈ Metric.sphere c r, ‖f c‖ < ‖f z‖) :
    ∃ z ∈ Metric.closedBall c r, f z = 0 := by
  by_contra h
  have hn : ∀ z ∈ closedBall c r, f z ≠ 0 := fun z hz hf => h ⟨z, hz, hf⟩
  have hc : c ∈ ball c r := mem_ball_self hr
  have hi : DiffContOnCl ℂ f⁻¹ (ball c r) :=
    (hd.inv hn).diffContOnCl_ball (Set.Subset.refl _)
  obtain ⟨z, hz, hmax⟩ :=
    Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball ⟨c, hc⟩ hi
  rw [frontier_ball c hr.ne'] at hz
  have hle : ‖(f c)⁻¹‖ ≤ ‖(f z)⁻¹‖ := hmax (subset_closure hc)
  rw [norm_inv, norm_inv] at hle
  have hp : 0 < ‖f c‖ := norm_pos_iff.mpr (hn c (mem_closedBall_self hr.le))
  exact (not_lt.mpr hle) ((inv_lt_inv₀ (hp.trans (hb z hz)) hp).mpr (hb z hz))

/-- The zero of the two-term model survives a uniformly small perturbation. -/
theorem perturbZero (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 1))
    (hb : ∀ s ∈ Metric.closedBall (0 : ℂ) 1, ‖f s - (1 - Complex.exp s)‖ < 1/10) :
    ∃ s ∈ Metric.closedBall (0 : ℂ) 1, f s = 0 := by
  apply zeroOnDisk f 0 1 zero_lt_one hd
  intro z hz
  have h0 : ‖f 0‖ < 1/10 := by
    simpa using hb 0 (mem_closedBall_self zero_le_one)
  have h1 := hb z (sphere_subset_closedBall hz)
  have h2 := expBound z (by simpa [mem_sphere] using hz)
  have h3 := norm_sub_norm_le (1 - Complex.exp z) (f z)
  rw [norm_sub_rev (1 - Complex.exp z) (f z)] at h3
  linarith only [h0, h1, h2, h3]

end Hecke
end

/-! ## Perturb -/

section
open Filter Topology Metric
namespace Hecke

/-- Transfer the perturbed root in a fixed disk back through a local inverse.
The rate is uniform in the weight, not in the chosen point. -/
theorem twoTerm (p : ℂ) (W : ℂ → ℂ) (hw : ‖W p‖ = 1)
    (chart : ∃ g : ℂ → ℂ, g (W p) = p ∧
      ∀ᶠ w in 𝓝 (W p), DifferentiableAt ℂ g w ∧ W (g w) = w)
    (T : ℕ → ℂ → ℂ) (U : Set ℂ) (hU : U ∈ 𝓝 p)
    (ht : ∀ᶠ k : ℕ in atTop, DifferentiableOn ℂ (T k) U ∧ ∀ z ∈ U, ‖T k z‖ < 1/10) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ∃ z ∈ U, ‖z-p‖ ≤ C / (k:ℝ) ∧ 1 + W z ^ k + T k z = 0 := by
  obtain ⟨g, hg, hgi⟩ := chart
  have hd : DifferentiableAt ℂ g (W p) := hgi.self_of_nhds.1
  obtain ⟨C,hC,hCw⟩ := hd.isBigO_sub.exists_pos
  have hm : ∀ᶠ w in 𝓝 (W p), g w ∈ U := hd.continuousAt.preimage_mem_nhds (hg.symm ▸ hU)
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.mp (hgi.and (hm.and hCw.bound))
  have hlim : Tendsto (fun k : ℕ => 10 / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨C*10, by positivity, ?_⟩
  filter_upwards [ht, eventually_gt_atTop 0, hlim.eventually_lt_const hε] with k hT hk hkε
  obtain ⟨ξ, hr, hξ, hnear⟩ := nearRoot (W p) hw k hk
  let w := fun s : ℂ => ξ * Complex.exp (s / (k:ℂ))
  let D := closedBall (0:ℂ) 1
  have hwd (s : ℂ) (hs : s ∈ D) : ‖w s - W p‖ ≤ 10 / (k:ℝ) :=
    diskEst (W p) ξ s k hk hξ hnear (by simpa [D, mem_closedBall] using hs)
  have hinfo (s : ℂ) (hs : s ∈ D) := ball (y := w s)
    (by rw [dist_eq_norm]; exact lt_of_le_of_lt (hwd s hs) hkε)
  have hmap : Set.MapsTo (g ∘ w) D U := fun s hs => (hinfo s hs).2.1
  have hdw : Differentiable ℂ w := by unfold w; fun_prop
  have hdg : DifferentiableOn ℂ (g ∘ w) D := fun s hs =>
    ((hinfo s hs).1.1.comp s (hdw s)).differentiableWithinAt
  let F := fun s => (1 - Complex.exp s) + T k (g (w s))
  have hdF : DifferentiableOn ℂ F D :=
    ((differentiable_const (𝕜 := ℂ) (1:ℂ)).sub Complex.differentiable_exp).differentiableOn.add
      (hT.1.comp hdg hmap)
  obtain ⟨s,hs,hzero⟩ := perturbZero F hdF (by
    intro s hs
    dsimp [F]
    rw [add_sub_cancel_left]
    exact hT.2 _ (hmap hs))
  refine ⟨g (w s), hmap hs, ?_, ?_⟩
  · calc
      _ = ‖g (w s) - g (W p)‖ := by rw [hg]
      _ ≤ C * ‖w s - W p‖ := (hinfo s hs).2.2
      _ ≤ C * (10 / (k:ℝ)) := mul_le_mul_of_nonneg_left (hwd s hs) hC.le
      _ = _ := (mul_div_assoc _ _ _).symm
  · rw [(hinfo s hs).1.2, show w s ^ k = -Complex.exp s from scaledPow ξ s k hk hr,
        ← sub_eq_add_neg]
    exact hzero

end Hecke
end

/-! ## Two -/

section
namespace Hecke
open Filter Topology

/-- Exactly two shortest nonproportional denominators suffice for accumulation. -/
theorem twoShortestNear (P : Set Vec) (hn : ∀ x ∈ P, x ≠ 0) (u v : P) (huv : u ≠ v)
    (p : ℂ) (hp : 0 < p.im) (V : Set ℂ) (hV : V ∈ 𝓝 p)
    (hdet : u.val 0 * v.val 1 - u.val 1 * v.val 0 ≠ 0)
    (he : ‖lin u.val p‖ = ‖lin v.val p‖)
    (hgap : ∀ i : P, i ≠ u → i ≠ v → ‖lin u.val p‖ < ‖lin i.val p‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ z ∈ V, ‖z-p‖ ≤ C / (k:ℝ) ∧ IsZero P k z := by
  classical
  let s : Finset P := {u, v}
  let T := (↑s : Set P)ᶜ
  let b : T → Vec := fun i => i.val.val
  have hb : Function.Injective b := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hb0 (i : T) : b i ≠ 0 := hn _ i.val.property
  let A := lin u.val
  let W := fun z : ℂ => A z / lin v.val z
  let f := fun (i : T) (z : ℂ) => A z / lin (b i) z
  have hA (z : ℂ) : DifferentiableAt ℂ A z := by unfold A lin; fun_prop
  have him : ∀ᶠ z in 𝓝 p, 0 < z.im :=
    (Complex.continuous_im.tendsto p).eventually_const_lt hp
  obtain ⟨M, hM, hbound⟩ := major b hb hb0 A p hp (hA p).continuousAt
  have hf : ∀ᶠ z in 𝓝 p, ∀ i, DifferentiableAt ℂ (f i) z := by
    filter_upwards [him] with z hz i
    exact (hA z).div (by unfold lin; fun_prop) (lin_ne _ (hb0 i) z hz)
  have hlt (i : T) : ‖f i p‖ < 1 := by
    have hi : i.val ≠ u ∧ i.val ≠ v := by simpa [T, s] using i.property
    unfold f
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (lin_ne _ (hb0 i) p hp))).mpr
      (hgap i.val hi.1 hi.2)
  obtain ⟨U, hU, _, hk⟩ := tailLocal f p hf hlt M hM hbound
  have hvp : lin v.val p ≠ 0 := lin_ne _ (hn _ v.property) p hp
  have hw : ‖W p‖ = 1 := by
    unfold W A
    rw [norm_div, he, div_self (norm_ne_zero_iff.mpr hvp)]
  have chartW := chartGen (u.val 0) (u.val 1) (v.val 0) (v.val 1) p
    (by exact_mod_cast hdet) hvp
  let R := fun (k : ℕ) (z : ℂ) => ∑' i, (f i z)^k
  obtain ⟨C,hC,hk'⟩ := twoTerm p W hw chartW R (U ∩ (V ∩ {z : ℂ | 0 < z.im}))
    (inter_mem hU (inter_mem hV him)) (by
      filter_upwards [hk] with k h
      exact ⟨h.1.mono Set.inter_subset_left, fun z hz => (h.2 z hz.1).1⟩)
  refine ⟨C,hC,?_⟩
  filter_upwards [hk, hk'] with k h h'
  obtain ⟨z, hz, hc, heq⟩ := h'
  refine ⟨z,hz.2.1,hc,?_⟩
  have hAz : A z ≠ 0 := lin_ne _ (hn _ u.property) z hz.2.2
  let g := fun i : P => (A z / lin i.val z)^k
  have hsum := (h.2 z hz.1).2
  have hfull : HasSum g ((∑ i ∈ s, g i) + R k z) := (s.hasSum g).add_compl hsum.hasSum
  have hpair : (∑ i ∈ s, g i) = 1 + W z ^ k := by
    unfold s
    rw [Finset.sum_pair huv]
    change (A z / A z)^k + W z ^ k = _
    rw [div_self hAz, one_pow]
  rw [hpair, heq] at hfull
  unfold IsZero
  apply (hasSum_mul_left_iff (pow_ne_zero k hAz)).mp
  simpa only [g, div_eq_mul_inv, one_mul, mul_pow, mul_zero] using hfull

/-- Exactly two shortest nonproportional denominators suffice for accumulation. -/
theorem twoShortest (P : Set Vec) (hn : ∀ x ∈ P, x ≠ 0) (u v : P) (huv : u ≠ v)
    (p : ℂ) (hp : p ∈ interiorF)
    (hdet : u.val 0 * v.val 1 - u.val 1 * v.val 0 ≠ 0)
    (he : ‖lin u.val p‖ = ‖lin v.val p‖)
    (hgap : ∀ i : P, i ≠ u → i ≠ v → ‖lin u.val p‖ < ‖lin i.val p‖) :
    Acc P p := by
  exact twoShortestNear P hn u v huv p hp.1 interiorF (interiorF_mem hp) hdet he hgap

/-- A convenient form of the two-term criterion for the actual Hecke sum. -/
theorem twoResidue (N A B c d : ℤ) (p : ℂ) (hp : p ∈ interiorF)
    (hab : (A,B) ≠ (0,0)) (hcd : (c,d) ≠ (0,0))
    (hm : c ≡ A [ZMOD N]) (hn : d ≡ B [ZMOD N]) (hdet : A*d-B*c ≠ 0)
    (he : ‖(A:ℂ)*p + (B:ℂ)‖ = ‖(c:ℂ)*p + (d:ℂ)‖)
    (hgap : ∀ m n : ℤ, m ≡ A [ZMOD N] → n ≡ B [ZMOD N] →
      (m,n) ≠ (A,B) → (m,n) ≠ (c,d) → ‖(A:ℂ)*p + (B:ℂ)‖ < ‖(m:ℂ)*p + (n:ℂ)‖) :
    Acc (residue N A B) p := by
  have nz (a b : ℤ) (h : (a,b) ≠ (0,0)) : ![a,b] ≠ (0 : Vec) :=
    fun e => h (Prod.ext (congrFun e 0) (congrFun e 1))
  let u : residue N A B := ⟨![A,B], nz _ _ hab, Int.ModEq.refl _, Int.ModEq.refl _⟩
  let v : residue N A B := ⟨![c,d], nz _ _ hcd, hm, hn⟩
  have hne : u ≠ v := by
    intro h
    have ac : A = c := congrFun (congrArg Subtype.val h) 0
    have bd : B = d := congrFun (congrArg Subtype.val h) 1
    exact hdet (by rw [ac,bd,mul_comm, sub_self])
  apply twoShortest _ (fun _ hx => hx.1) u v hne p hp hdet he
  intro i hi hj
  apply hgap _ _ i.property.2.1 i.property.2.2
  · intro h
    apply hi
    exact Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))
  · intro h
    apply hj
    exact Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))

end Hecke
end

/-! ## Geometry -/

section
namespace Hecke

/-- Either a row is one of the two central rows, or its height is at
least three times that of the first. In central rows the excluded pair
condition pushes the horizontal translate at least one period away. -/
private theorem rowCases (a m n : ℤ) (ha : 3 ≤ a)
    (hm : m ≡ a [ZMOD (2*a+1)]) (hn : n ≡ 2 [ZMOD (2*a+1)])
    (h0 : (m,n) ≠ (a,2)) (h1 : (m,n) ≠ (-a-1,2)) :
    ((m = a ∨ m = -a-1) ∧ (2*a+3 ≤ n ∨ n ≤ 1-2*a)) ∨
    (3*a ≤ m ∨ m ≤ -(3*a)) := by
  by_cases h : m = a ∨ m = -a-1
  · refine Or.inl ⟨h, ?_⟩
    have hn2 : n ≠ 2 := by
      intro e
      rcases h with h|h
      · exact h0 (Prod.ext h e)
      · exact h1 (Prod.ext h e)
    rcases lt_or_gt_of_ne hn2 with hlt|hgt
    · right
      have := Int.le_of_dvd (sub_pos.mpr hlt) hn.dvd
      omega
    · left
      have := Int.le_of_dvd (sub_pos.mpr hgt) hn.symm.dvd
      omega
  · right
    rcases lt_or_gt_of_ne (show m ≠ a by omega) with hlt|hgt
    · right
      have hd : (2*a+1) ∣ (a-m) - (2*a+1) := dvd_sub hm.dvd (dvd_refl _)
      have := Int.le_of_dvd (sub_pos.mpr hlt) hm.dvd
      have hpos : 0 < (a-m) - (2*a+1) := by omega
      have := Int.le_of_dvd hpos hd
      omega
    · left
      have := Int.le_of_dvd (sub_pos.mpr hgt) hm.symm.dvd
      omega

private theorem rowComparison (a x y m n : ℝ)
    (ha : 3 ≤ a) (hx : 1/4 < x) (hx' : x < 1/2)
    (hc : x*x + y*y = 4*x)
    (hcases : ((m = a ∨ m = -a-1) ∧ (2*a+3 ≤ n ∨ n ≤ 1-2*a)) ∨
      (3*a ≤ m ∨ m ≤ -(3*a))) :
    (a*x+2)^2 + (a*y)^2 < (m*x+n)^2 + (m*y)^2 := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  rcases hcases with ⟨hm, hn⟩ | hm
  · have heq : (a*x+2)^2 + (a*y)^2 = (m*x+2)^2 + (m*y)^2 := by
      rcases hm with h|h
      · rw [h]
      · rw [h]
        linarith only [congrArg (fun r => (2*a+1)*r) hc]
    rw [heq]
    have hu : 2*m*x < a := by
      rcases hm with h|h <;> rw [h] <;> nlinarith
    have hl : -(a+1) < 2*m*x := by
      rcases hm with h|h <;> rw [h] <;> nlinarith
    rcases hn with h|h
    · linarith only [mul_pos (show 0 < n-2 by linarith)
                        (show 0 < 2*m*x+n+2 by linarith)]
    · linarith only [mul_pos (show 0 < 2-n by linarith)
                        (show 0 < -(2*m*x+n+2) by linarith)]
  · have hsmall : (a*x+2)^2 + (a*y)^2 < 4*a^2 := by
      have hp : 0 < a^2+a := by nlinarith
      have hx1 := mul_pos hp (show 0 < 1/2-x by linarith)
      have ha1 : 0 ≤ (a-2)*(a+1) := by nlinarith
      linarith only [congrArg (fun r => a^2*r) hc, hx1, ha1]
    have hy : 3/4 < y^2 := by nlinarith
    have hm2 : 9*a^2 ≤ m^2 := by rcases hm with h|h <;> nlinarith
    have hb := mul_le_mul_of_nonneg_right hm2 (sq_nonneg y)
    have hb' := mul_lt_mul_of_pos_left hy (show 0 < a^2 by nlinarith)
    linarith only [hsmall, hb, hb', sq_nonneg a, sq_nonneg (m*x+n)]

/-- The two leading denominators on the open arc are strictly shorter
than every other denominator in the congruence class. -/
theorem arcGap (a : ℕ) (ha : 3 ≤ a) (z : ℂ) (hx : 1/4 < z.re) (hx' : z.re < 1/2)
    (hc : Complex.normSq z = 4*z.re) (m n : ℤ)
    (hm : m ≡ (a:ℤ) [ZMOD (2*(a:ℤ)+1)]) (hn : n ≡ 2 [ZMOD (2*(a:ℤ)+1)])
    (h0 : (m,n) ≠ ((a:ℤ),2)) (h1 : (m,n) ≠ (-(a:ℤ)-1,2)) :
    ‖(a:ℂ)*z + 2‖ < ‖(m:ℂ)*z + (n:ℂ)‖ := by
  have hr := rowCases a m n (by exact_mod_cast ha) hm hn h0 h1
  have hs := rowComparison a z.re z.im m n (by exact_mod_cast ha) hx hx'
    (by rwa [Complex.normSq_apply] at hc) (by exact_mod_cast hr)
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm]
  simpa [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] using hs

/-- Equality of the two shortest lengths comes directly from the equation
of the translated circle. -/
theorem arcLeading (a : ℕ) (z : ℂ) (hc : Complex.normSq z = 4*z.re) :
    ‖(a:ℂ)*z + 2‖ = ‖(-(a:ℂ)-1)*z + 2‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at hc ⊢
  linarith only [congrArg (fun r => (2*(a:ℝ)+1)*r) hc]

/-- A concrete point of the exceptional arc. -/
theorem arcPoint :
    let z : ℂ := (2 + 6 * Complex.I)/5
    0 < z.im ∧ 1/4 < z.re ∧ z.re < 1/2 ∧ Complex.normSq z = 4*z.re := by
  norm_num [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.mul_re, Complex.mul_im]

end Hecke
end

/-! ## Outside -/

section
namespace Hecke

/-- The chosen point has norm greater than one, and lies on none
of the proposed vertical lines, even with no upper bound on j. -/
theorem arcOutside :
    let z : ℂ := (2 + 6 * Complex.I)/5
    1 < ‖z‖ ∧ ∀ j : ℕ, 1 ≤ j → z.re ≠ 1/(2*j) ∧ z.re ≠ -(1/(2*j)) := by
  obtain ⟨_, hx, hx', hc⟩ := arcPoint
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [Complex.sq_norm, hc]
    linarith only [hx]
  · intro j hj
    have h : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hp : (0:ℝ) < 2*j := by linarith
    constructor
    · by_cases e : j = 1
      · subst j
        norm_num
      · have hj' : 2 ≤ j := by omega
        have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj'
        have hle : (1:ℝ)/(2*j) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
        exact ne_of_gt (hle.trans_lt hx)
    · have hpos := one_div_pos.mpr hp
      linarith only [hx, hpos]

end Hecke
end

/-! ## Arc -/

section
namespace Hecke
open Filter Topology

/-- The whole open circular arc is in the finite limit, with O(1/k)
approximation for every sufficiently large weight. N = 2a+1 ≥ 7. -/
theorem arcAcc (a : ℕ) (ha : 3 ≤ a) (p : ℂ)
    (hp : 0 < p.im) (hx : 1/4 < p.re) (hx' : p.re < 1/2)
    (hc : Complex.normSq p = 4*p.re) :
    Acc (residue (2*(a:ℤ)+1) a 2) p := by
  have hnorm : 1 < ‖p‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [Complex.sq_norm, hc]
    linarith
  have hi : p ∈ interiorF := ⟨hp,abs_lt.mpr ⟨by linarith,hx'⟩,hnorm⟩
  refine twoResidue _ _ _ (-(a:ℤ)-1) 2 p hi (by simp) (by simp) ?_ (by rfl) ?_ ?_ ?_
  · apply Int.modEq_iff_dvd.mpr
    convert dvd_refl (2*(a:ℤ)+1) using 1
    ring
  · omega
  · simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
      using arcLeading a p hc
  · intro m n hm hn e e'
    simpa only [Int.cast_natCast, Int.cast_ofNat] using arcGap a ha p hx hx' hc m n hm hn e e'

/-- This version spells out the original series and the order of the quantifiers. -/
theorem oddArc (N : ℕ) (ho : Odd N) (hN : 7 ≤ N) (p : ℂ)
    (hp : 0 < p.im) (hx : 1/4 < p.re) (hx' : p.re < 1/2)
    (hc : Complex.normSq p = 4*p.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ z ∈ interiorF,
      ‖z-p‖ ≤ C / (k:ℝ) ∧ IsZero (residue N (↑(N/2 : ℕ)) 2) k z ∧
      G N (↑(N/2 : ℕ)) 2 k z = 0 := by
  obtain ⟨a, rfl⟩ := ho
  rw [show (2*a+1)/2 = a by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  obtain ⟨C,hC,he⟩ := arcAcc a (by omega) p hp hx hx' hc
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with k hk
  obtain ⟨z,hz,hc',hz'⟩ := hk
  exact ⟨z,hz,hc',hz',hz'.G_eq_zero⟩

/-- A concrete counterexample to the proposed list in §9(vi) of arXiv:2509.16108v3.
The limiting point misses the unit circle and every listed vertical line.
Even weights are selected explicitly. -/
theorem levelSeven :
    let p : ℂ := (2 + 6 * Complex.I)/5
    1 < ‖p‖ ∧ (∀ j : ℕ, 1 ≤ j → p.re ≠ 1/(2*j) ∧ p.re ≠ -(1/(2*j))) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 4 ≤ K ∧ ∀ k : ℕ, K ≤ k → Even k →
      ∃ z ∈ interiorF, ‖z-p‖ ≤ C / (k:ℝ) ∧
        HasSum (fun v : residue 7 3 2 => 1 / ((v.val 0:ℂ)*z + (v.val 1:ℂ))^k) 0 ∧
        G 7 3 2 k z = 0 := by
  obtain ⟨hp,hx,hx',hc⟩ := arcPoint
  obtain ⟨C,hC,he⟩ := oddArc 7 (by decide) (by decide) _ hp hx hx' hc
  obtain ⟨K,hK⟩ := eventually_atTop.1 he
  refine ⟨arcOutside.1, arcOutside.2,C,hC,max 4 K,le_max_left _ _,?_⟩
  intro k hk _
  obtain ⟨z,hz,hd,hs,hzero⟩ := hK k ((le_max_right 4 K).trans hk)
  refine ⟨z,hz,hd,?_,hzero⟩
  change IsZero (residue 7 3 2) k z at hs
  simpa only [IsZero, lin, div_pow, one_pow] using hs

end Hecke
end

/-! ## LocalFinite -/

section
namespace Hecke
open Filter Topology

/-- Near any point in the upper half-plane only finitely many denominators
can be as short as a given denominator. -/
theorem localFinite (P : Set Vec) (hn : ∀ x ∈ P, x ≠ 0) (u : P) (p : ℂ)
    (hp : 0 < p.im) :
    ∃ S : Set P, S.Finite ∧ u ∈ S ∧
      ∀ᶠ z in 𝓝 p, ∀ i : P, i ∉ S → ‖lin u.val z‖ < ‖lin i.val z‖ := by
  have hc : ContinuousAt (lin u.val) p := by unfold lin; fun_prop
  obtain ⟨b, hb, hbound⟩ :=
    major (fun i : P => i.val) Subtype.val_injective
      (fun i => hn _ i.property) (lin u.val) p hp hc
  let E := {i | ¬ b i < 1}
  have hE : E.Finite :=
    eventually_cofinite.mp (hb.tendsto_cofinite_zero.eventually_lt_const zero_lt_one)
  refine ⟨insert u E, hE.insert u, Set.mem_insert _ _, ?_⟩
  filter_upwards [hbound, (Complex.continuous_im.tendsto p).eventually_const_lt hp]
    with z hz him i hi
  have hbi : b i < 1 := not_not.mp fun h => hi (Set.mem_insert_of_mem _ h)
  have hratio : ‖lin u.val z / lin i.val z‖ < 1 := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le_one
    rw [one_pow]
    exact (hz i).trans_lt hbi
  rw [norm_div] at hratio
  exact (div_lt_one (norm_pos_iff.mpr (lin_ne _ (hn _ i.property) z him))).mp hratio

/-- A nonempty collection of nonzero integral denominators has an
actual shortest member at every point in the upper half-plane. -/
theorem minExists (P : Set Vec) (hn : ∀ x ∈ P, x ≠ 0) (u : P) (p : ℂ)
    (hp : 0 < p.im) :
    ∃ v : P, ∀ i : P, ‖lin v.val p‖ ≤ ‖lin i.val p‖ := by
  obtain ⟨S, hS, hu, hnear⟩ := localFinite P hn u p hp
  obtain ⟨v, _, hv⟩ := Set.exists_min_image S (fun i : P => ‖lin i.val p‖) hS ⟨u, hu⟩
  refine ⟨v, fun i => ?_⟩
  by_cases hi : i ∈ S
  · exact hv i hi
  · exact (hv u hu).trans (hnear.self_of_nhds i hi).le

end Hecke
end

/-! ## Sphere -/

section
namespace Hecke
open Metric Set

/-- A connected circle cannot be partitioned into several nonempty open
strict-minimum regions. If no index wins everywhere then a minimum is tied. -/
theorem sphereTie {ι : Type} (S : Set ι) (hf : S.Finite) (f : ι → ℂ → ℝ)
    (hc : ∀ i, Continuous (f i)) (p : ℂ) (r : ℝ) (hr : 0 < r) (hne : S.Nonempty)
    (hn : ∀ u ∈ S, ¬ (∀ z ∈ Metric.sphere p r, ∀ v ∈ S, v ≠ u → f u z < f v z)) :
    ∃ z ∈ Metric.sphere p r, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ f u z = f v z ∧
      ∀ i ∈ S, f u z ≤ f i z := by
  classical
  by_contra h
  let U (u : ι) := {z : ℂ | ∀ v ∈ S, v ≠ u → f u z < f v z}
  have hu (u : ι) : IsOpen (U u) := by
    have eq : U u = ⋂ v ∈ S \ {u}, {z | f u z < f v z} := by
      ext z
      simp [U]
    rw [eq]
    exact (hf.subset (show S \ {u} ⊆ S from fun _ h => h.1)).isOpen_biInter fun v _ => isOpen_lt (hc u) (hc v)
  have win (z : ℂ) (hz : z ∈ sphere p r) : ∃ u ∈ S, z ∈ U u := by
    obtain ⟨u, huS, hmin⟩ := S.exists_min_image (fun i => f i z) hf hne
    refine ⟨u, huS, fun v hv hvu => ?_⟩
    exact (hmin v hv).lt_of_ne (fun e => h ⟨z,hz,u,huS,v,hv,hvu.symm,e,hmin⟩)
  have hs := isConnected_sphere (by simp) p hr.le
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨u,huS,hxu⟩ := win x hx
  let V := ⋃ v ∈ S \ {u}, U v
  have ho : IsOpen V := isOpen_biUnion (fun v _ => hu v)
  have cover : sphere p r ⊆ U u ∪ V := by
    intro z hz
    obtain ⟨v,hvS,hzv⟩ := win z hz
    by_cases e : v = u
    · exact Or.inl (e ▸ hzv)
    · exact Or.inr (mem_biUnion ⟨hvS,e⟩ hzv)
  have hit : (sphere p r ∩ V).Nonempty := by
    by_contra h'
    exact hn u huS (fun z hz => (cover hz).resolve_right (fun hzv => h' ⟨z,hz,hzv⟩))
  obtain ⟨z,_,hzu,hzv⟩ := hs.isPreconnected _ _ (hu u) ho cover ⟨x,hx,hxu⟩ hit
  obtain ⟨v,⟨hvS,hne'⟩,hzv'⟩ := mem_iUnion₂.mp hzv
  have hvu : v ≠ u := hne'
  exact (hzu v hvS hvu).not_ge (hzv' u huS hvu.symm).le

end Hecke
end

/-! ## Triple -/

section
namespace Hecke

/-- A binary quadratic form vanishing on three distinct projective directions
vanishes identically. These are the three cofactor identities for its coefficients. -/
private theorem coeff (A B C a b c d e f : ℝ)
    (h₁ : a*d-b*c ≠ 0) (h₂ : a*f-b*e ≠ 0) (h₃ : c*f-d*e ≠ 0)
    (hu : a^2*A+a*b*B+b^2*C = 0)
    (hv : c^2*A+c*d*B+d^2*C = 0)
    (hw : e^2*A+e*f*B+f^2*C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hdet := mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hdet,
    (mul_eq_zero.mp ?_).resolve_left hdet, (mul_eq_zero.mp ?_).resolve_left hdet⟩
  · linear_combination d*f*(c*f-d*e)*hu - b*f*(a*f-b*e)*hv + b*d*(a*d-b*c)*hw
  · linear_combination -(c*f+d*e)*(c*f-d*e)*hu + (a*f+b*e)*(a*f-b*e)*hv -
        (a*d+b*c)*(a*d-b*c)*hw
  · linear_combination c*e*(c*f-d*e)*hu - a*e*(a*f-b*e)*hv + a*c*(a*d-b*c)*hw

private theorem lin_sq (v : Vec) (z : ℂ) :
    ‖lin v z‖^2 = (v 0:ℝ)^2*Complex.normSq z + (v 0:ℝ)*v 1*(2*z.re) + (v 1:ℝ)^2 := by
  rw [Complex.sq_norm]
  simp [lin, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Three pairwise nonparallel lattice points can have equal lengths at
at most one point in the upper half-plane. -/
theorem tripleUnique (u v w : Vec) (p q : ℂ) (hp : 0 < p.im) (hq : 0 < q.im)
    (hu : u ≠ 0) (huv : u 0*v 1-u 1*v 0 ≠ 0) (huw : u 0*w 1-u 1*w 0 ≠ 0)
    (hvw : v 0*w 1-v 1*w 0 ≠ 0)
    (hpv : ‖lin u p‖ = ‖lin v p‖) (hpw : ‖lin u p‖ = ‖lin w p‖)
    (hqv : ‖lin u q‖ = ‖lin v q‖) (hqw : ‖lin u q‖ = ‖lin w q‖) : p = q := by
  let P := ‖lin u p‖^2
  let Q := ‖lin u q‖^2
  let A := P*Complex.normSq q-Q*Complex.normSq p
  let B := P*(2*q.re)-Q*(2*p.re)
  let C := P-Q
  have hvanish (x : Vec) (hx : ‖lin u p‖ = ‖lin x p‖) (hy : ‖lin u q‖ = ‖lin x q‖) :
      (x 0:ℝ)^2*A+(x 0:ℝ)*x 1*B+(x 1:ℝ)^2*C = 0 := by
    have h : P*‖lin x q‖^2-Q*‖lin x p‖^2 = 0 := by
      rw [← hx, ← hy]
      change P*Q-Q*P = 0
      ring
    rw [lin_sq x q, lin_sq x p] at h
    unfold A B C
    linear_combination h
  obtain ⟨ha,hb,hc⟩ := coeff A B C (u 0) (u 1) (v 0) (v 1) (w 0) (w 1)
    (by exact_mod_cast huv) (by exact_mod_cast huw) (by exact_mod_cast hvw)
    (hvanish u rfl rfl) (hvanish v hpv hqv) (hvanish w hpw hqw)
  have hP : P ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (lin_ne u hu p hp))
  have hPQ : P = Q := sub_eq_zero.mp hc
  unfold A at ha
  unfold B at hb
  rw [← hPQ] at ha hb
  have he := mul_left_cancel₀ hP (sub_eq_zero.mp ha)
  have hr := mul_left_cancel₀ hP (sub_eq_zero.mp hb)
  have hr' : q.re = p.re := by linarith only [hr]
  apply Complex.ext hr'.symm
  rw [Complex.normSq_apply, Complex.normSq_apply, hr'] at he
  nlinarith

/-- Proportional lattice points of the same nonzero length differ at most
by sign. -/
theorem det_ne (u v : Vec) (p : ℂ) (hp : 0 < p.im) (hu : u ≠ 0)
    (h : ‖lin u p‖ = ‖lin v p‖) (hne : u ≠ v) (hneg : u ≠ -v) :
    u 0*v 1-u 1*v 0 ≠ 0 := by
  intro hdet
  have eq := sub_eq_zero.mp hdet
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h'
    exact hu (funext h')
  have hmul (j : Fin 2) : u i * v j = u j * v i := by
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue] <;> first | rfl | exact eq | exact eq.symm
  have hlin : (u i:ℂ) * lin v p = (v i:ℂ) * lin u p := by
    have h0 : (u i:ℂ) * v 0 = u 0 * (v i:ℂ) := by exact_mod_cast hmul 0
    have h1 : (u i:ℂ) * v 1 = u 1 * (v i:ℂ) := by exact_mod_cast hmul 1
    unfold lin
    linear_combination p*h0 + h1
  have hnorm := congrArg norm hlin
  rw [norm_mul, norm_mul, ← h] at hnorm
  have habs := mul_right_cancel₀ (norm_ne_zero_iff.mpr (show lin u p ≠ 0 from lin_ne u hu p hp)) hnorm
  have h' : |u i| = |v i| := by
    simp [Complex.norm_intCast] at habs
    exact_mod_cast habs
  rcases abs_eq_abs.mp h' with hs|hs
  · apply hne
    funext j
    exact mul_left_cancel₀ hi (by rw [hmul j, ← hs, mul_comm])
  · apply hneg
    funext j
    change u j = -(v j)
    apply mul_left_cancel₀ hi
    rw [mul_neg, hmul j, hs, neg_mul, mul_comm]

end Hecke
end

/-! ## Density -/

section
/-! Around a multiple tie, every small circle contains a point with
exactly two shortest directions. This avoids a factorization theorem
for exponential sums. -/

namespace Hecke
open Filter Topology Metric

private theorem noWinner {P : Set Vec} (hn : ∀ x ∈ P, x ≠ 0)
    (u v : P) (p : ℂ) (he : ‖lin u.val p‖ = ‖lin v.val p‖)
    (r : ℝ) (hr : 0 < r) (him : ∀ z ∈ closedBall p r, 0 < z.im) :
    ¬ (∀ z ∈ sphere p r, ‖lin u.val z‖ < ‖lin v.val z‖) := by
  intro h
  let f := fun z : ℂ => lin u.val z / lin v.val z
  have hd : DifferentiableOn ℂ f (closedBall p r) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.div (by unfold lin; fun_prop) (by unfold lin; fun_prop)
      (lin_ne _ (hn _ v.property) z (him z hz))
  have hin : p ∈ ball p r := mem_ball_self hr
  obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨p,hin⟩ (hd.diffContOnCl_ball (Set.Subset.refl _))
  rw [frontier_ball p hr.ne'] at hz
  have hle : ‖f p‖ ≤ ‖f z‖ := hmax (subset_closure hin)
  have hpos (w : ℂ) (hw : w ∈ closedBall p r) : 0 < ‖lin v.val w‖ :=
    norm_pos_iff.mpr (lin_ne _ (hn _ v.property) w (him w hw))
  unfold f at hle
  rw [norm_div, norm_div, he, div_self (hpos p (mem_closedBall_self hr.le)).ne'] at hle
  exact (not_lt.mpr hle) ((div_lt_one (hpos z (sphere_subset_closedBall hz))).mpr (h z hz))

/-- Remove all the candidates that are strictly too long at the center.
The remaining finite set is constant as a list of candidates on a neighborhood. -/
private theorem localTies (P : Set Vec) (hn : ∀ x ∈ P, x ≠ 0) (u : P)
    (p : ℂ) (hp : 0 < p.im) (hu : ∀ i : P, ‖lin u.val p‖ ≤ ‖lin i.val p‖) :
    ∃ S : Set P, S.Finite ∧ (∀ i : P, i ∈ S ↔ ‖lin u.val p‖ = ‖lin i.val p‖) ∧
      ∀ᶠ z in 𝓝 p, ∀ i : P, i ∉ S → ‖lin u.val z‖ < ‖lin i.val z‖ := by
  classical
  obtain ⟨F,hF,_,hnear⟩ := localFinite P hn u p hp
  let S := {i : P | ‖lin u.val p‖ = ‖lin i.val p‖}
  have hs : S ⊆ F := fun i hi => by
    by_contra hc
    exact (hnear.self_of_nhds i hc).ne hi
  have hsmall : ∀ᶠ z in 𝓝 p, ∀ i ∈ F, i ∉ S → ‖lin u.val z‖ < ‖lin i.val z‖ := by
    apply (eventually_all_finite hF).mpr
    intro i _
    by_cases h : i ∈ S
    · exact Eventually.of_forall (fun _ hc => (hc h).elim)
    · have ho : IsOpen {z | ‖lin u.val z‖ < ‖lin i.val z‖} :=
        isOpen_lt (by unfold lin; fun_prop) (by unfold lin; fun_prop)
      filter_upwards [ho.mem_nhds (show ‖lin u.val p‖ < ‖lin i.val p‖ from (hu i).lt_of_ne h)] with z hz _
      exact hz
  refine ⟨S,hF.subset hs,fun _ => Iff.rfl,?_⟩
  filter_upwards [hsmall,hnear] with z hz hnear' i hi
  by_cases h : i ∈ F
  · exact hz i h hi
  · exact hnear' i h

/-- An arbitrary tie can be approximated by regular two-way ties. -/
theorem nearbyPair (P : Set Vec) (hn : ∀ x ∈ P, x ≠ 0)
    (hs : ∀ u ∈ P, ∀ v ∈ P, u ≠ -v) (p : ℂ) (hp : 0 < p.im)
    (ht : Tie P p) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℂ, 0 < q.im ∧ dist q p < ε ∧ ∃ a b : P, a ≠ b ∧
      ‖lin a.val q‖ = ‖lin b.val q‖ ∧
      ∀ i : P, i ≠ a → i ≠ b → ‖lin a.val q‖ < ‖lin i.val q‖ := by
  classical
  obtain ⟨x,hx,y,hy,hxy,_,he,hmin⟩ := ht
  let u : P := ⟨x,hx⟩
  let v : P := ⟨y,hy⟩
  have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨S,hS,hm,htoo⟩ := localTies P hn u p hp (fun i => hmin _ i.property)
  have hu : u ∈ S := (hm u).mpr rfl
  have hv : v ∈ S := (hm v).mpr he
  have heq {a b : P} (ha : a ∈ S) (hb : b ∈ S) : ‖lin a.val p‖ = ‖lin b.val p‖ :=
    ((hm a).mp ha).symm.trans ((hm b).mp hb)
  have hd {a b : P} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
      a.val 0*b.val 1-a.val 1*b.val 0 ≠ 0 :=
    det_ne _ _ p hp (hn _ a.property) (heq ha hb) (fun h => hab (Subtype.ext h))
      (hs _ a.property _ b.property)
  have hi := (Complex.continuous_im.tendsto p).eventually_const_lt hp
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp (hi.and htoo)
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hsmall : r < min ε δ := half_lt_self (lt_min hε hδ)
  have hball' (z : ℂ) (hz : z ∈ closedBall p r) :=
    hball ((mem_closedBall.mp hz).trans_lt (hsmall.trans_le (min_le_right _ _)))
  have him (z : ℂ) (hz : z ∈ closedBall p r) : 0 < z.im := (hball' z hz).1
  obtain ⟨q,hq,a,ha,b,hb,hab,heab,hle⟩ :=
    sphereTie S hS (fun i z => ‖lin i.val z‖) (by intro i; unfold lin; fun_prop)
      p r hr ⟨u,hu⟩ (by
        intro i hi' hw
        by_cases e : i = u
        · subst i
          exact noWinner hn u v p he r hr him (fun z hz => hw z hz v hv huv.symm)
        · exact noWinner hn i u p (heq hi' hu) r hr him (fun z hz => hw z hz u hu (Ne.symm e)))
  have hqi := him q (sphere_subset_closedBall hq)
  have hdist := mem_sphere.mp hq
  refine ⟨q,hqi,hdist.trans_lt (hsmall.trans_le (min_le_left _ _)),a,b,hab,heab,?_⟩
  intro i hia hib
  by_cases hi' : i ∈ S
  · apply (hle i hi').lt_of_ne
    intro heai
    have h := tripleUnique a.val b.val i.val p q hp hqi (hn _ a.property)
      (hd ha hb hab) (hd ha hi' hia.symm) (hd hb hi' hib.symm)
      (heq ha hb) (heq ha hi') heab heai
    exact hr.ne (by simpa [h] using hdist)
  · exact (hle u hu).trans_lt ((hball' q (sphere_subset_closedBall hq)).2 i hi')

end Hecke
end

/-! ## Exclusion -/

section
namespace Hecke
open Filter Topology

/-- At a point with a unique shortest denominator, a whole neighborhood is
zero-free for all sufficiently large exponents. The zero is stated in terms of
convergence of the lattice sum, avoiding any convention for divergent sums. -/
theorem exclusion (P : Set (Fin 2 → ℤ)) (hn : ∀ x ∈ P, x ≠ 0) (u : P)
    (p : ℂ) (hp : 0 < p.im)
    (hgap : ∀ v : P, v ≠ u →
      ‖((u.val 0:ℂ)*p + (u.val 1:ℂ))‖ < ‖((v.val 0:ℂ)*p + (v.val 1:ℂ))‖) :
    ∃ U ∈ 𝓝 p, ∀ᶠ k : ℕ in atTop, ∀ z ∈ U,
      ¬ HasSum (fun v : P => (1 / ((v.val 0:ℂ)*z + (v.val 1:ℂ)))^k) 0 := by
  classical
  let s : Finset P := {u}
  let T := (↑s : Set P)ᶜ
  let v : T → Fin 2 → ℤ := fun i => i.val.val
  have hv : Function.Injective v := fun i j h => Subtype.ext (Subtype.ext h)
  have hv0 (i : T) : v i ≠ 0 := hn _ i.val.property
  let A := fun z : ℂ => (u.val 0 : ℂ)*z + (u.val 1:ℂ)
  let f := fun (i : T) (z : ℂ) => A z / ((v i 0:ℂ)*z + (v i 1:ℂ))
  have hA (z : ℂ) : DifferentiableAt ℂ A z := by unfold A; fun_prop
  have him : ∀ᶠ z in 𝓝 p, 0 < z.im := (Complex.continuous_im.tendsto p).eventually_const_lt hp
  obtain ⟨b, hb, hbound⟩ := major v hv hv0 A p hp (hA p).continuousAt
  have hf : ∀ᶠ z in 𝓝 p, ∀ i, DifferentiableAt ℂ (f i) z := by
    filter_upwards [him] with z hz i
    exact (hA z).div (by fun_prop) (lin_ne _ (hv0 i) z hz)
  have hlt (i : T) : ‖f i p‖ < 1 := by
    have hi : i.val ≠ u := by simpa [T, s] using i.property
    rw [show f i p = _ from rfl, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (lin_ne _ (hv0 i) p hp))).mpr (hgap i.val hi)
  obtain ⟨U, hU, _, hk⟩ := tailLocal f p hf hlt b hb hbound
  refine ⟨U ∩ {z : ℂ | 0 < z.im}, inter_mem hU him, ?_⟩
  filter_upwards [hk] with k hk' z hz hzero
  obtain ⟨hsmall, hsum⟩ := hk'.2 z hz.1
  let g := fun i : P => (A z / ((i.val 0:ℂ)*z + (i.val 1:ℂ)))^k
  have hg : HasSum g 0 := by
    simpa only [g, div_eq_mul_inv, one_mul, mul_pow, mul_zero] using
      hzero.mul_left ((A z)^k)
  have hau : (∑ i ∈ s, g i) = 1 := by
    rw [show s = {u} from rfl, Finset.sum_singleton]
    exact (congrArg (fun x : ℂ => x^k) (div_self (lin_ne _ (hn _ u.property) z hz.2))).trans
      (one_pow k)
  have he := ((s.hasSum g).add_compl hsum.hasSum).unique hg
  rw [hau] at he
  have htail := eq_neg_of_add_eq_zero_right he
  rw [htail, norm_neg, norm_one] at hsmall
  norm_num at hsmall

end Hecke
end

/-! ## Sign -/

section
namespace Hecke

/-- One orientation of each nonzero lattice vector. -/
def rep (P : Set Vec) : Set Vec :=
  {v | v ∈ P ∧ (v 0 > 0 ∨ (v 0 = 0 ∧ v 1 > 0))}

theorem rep_ne_neg (P : Set Vec) (u : Vec) (hu : u ∈ rep P)
    (v : Vec) (hv : v ∈ rep P) : u ≠ -v := by
  intro e
  have h := hu.2
  have h' := hv.2
  simp only [e, Pi.neg_apply] at h
  omega

theorem rep_or_neg (P : Set Vec) (hn : ∀ v ∈ P, v ≠ 0) (hs : ∀ v ∈ P, -v ∈ P)
    (v : Vec) (hv : v ∈ P) : v ∈ rep P ∨ -v ∈ rep P := by
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! he
    exact hn v hv (funext (Fin.forall_fin_two.mpr he))
  by_cases e : v 0 > 0 ∨ (v 0 = 0 ∧ v 1 > 0)
  · exact Or.inl ⟨hv,e⟩
  · refine Or.inr ⟨hs _ hv, ?_⟩
    simp only [Pi.neg_apply]
    omega

/-- Even powers allow sign pairs to be combined, in both directions.
Both sides require convergence of the series. -/
theorem sign_zero_iff (P : Set Vec) (hn : ∀ v ∈ P, v ≠ 0) (hs : ∀ v ∈ P, -v ∈ P)
    (k : ℕ) (hk : Even k) (z : ℂ) : IsZero P k z ↔ IsZero (rep P) k z := by
  let s : Set P := {i | i.val ∈ rep P}
  let f := fun i : P => (1 / lin i.val z)^k
  let g := fun i : rep P => (1 / lin i.val z)^k
  let e : s ≃ rep P :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨⟨i.val, i.property.1⟩, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let d : (sᶜ : Set P) ≃ rep P :=
    { toFun := fun i => ⟨-i.val.val, (rep_or_neg P hn hs _ i.val.property).resolve_left i.property⟩
      invFun := fun i => ⟨⟨-i.val, hs _ i.property.1⟩,
        fun h => rep_ne_neg P _ h _ i.property rfl⟩
      left_inv := fun i => Subtype.ext (Subtype.ext (neg_neg _))
      right_inv := fun i => Subtype.ext (neg_neg _) }
  have pair (a : ℂ) (ha : HasSum g a) : HasSum f (a+a) := by
    refine HasSum.add_compl (s := s) (f := f) (a := a) (b := a) ?_ ?_
    · exact (e.hasSum_iff (f := g)).mpr ha
    apply ((d.hasSum_iff (f := g)).mpr ha).congr_fun
    intro i
    change (1 / lin i.val.val z)^k = (1 / lin (-i.val.val) z)^k
    have neg_lin : lin (-i.val.val) z = -lin i.val.val z := by
      simp only [lin, Pi.neg_apply, Int.cast_neg, neg_mul, neg_add]
    rw [neg_lin, div_neg, hk.neg_pow]
  change HasSum f 0 ↔ HasSum g 0
  constructor
  · intro h
    let j : rep P → P := fun i => ⟨i.val, i.property.1⟩
    have hj : Function.Injective j := fun i l he => Subtype.ext (congrArg (fun x : P => x.val) he)
    have hgj : f ∘ j = g := rfl
    have ht := h.summable.comp_injective (i := j) hj
    rw [hgj] at ht
    obtain ⟨a,ha⟩ := ht
    have h0 := add_self_eq_zero.mp ((pair a ha).unique h)
    exact h0 ▸ ha
  · intro h
    simpa using pair 0 h

end Hecke
end

/-! ## Sym -/

section
namespace Hecke

/-- In one residue class, negation either preserves the entire class or
sends it to a disjoint one. -/
theorem signCases (N A B : ℤ) :
    (∀ v ∈ residue N A B, -v ∈ residue N A B) ∨
    (∀ u ∈ residue N A B, ∀ v ∈ residue N A B, u ≠ -v) := by
  by_cases h : ∀ u ∈ residue N A B, ∀ v ∈ residue N A B, u ≠ -v
  · exact Or.inr h
  push_neg at h
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  have hA : -A ≡ A [ZMOD N] := hv.2.1.neg.symm.trans hu.2.1
  have hB : -B ≡ B [ZMOD N] := hv.2.2.neg.symm.trans hu.2.2
  exact Or.inl fun w hw => ⟨neg_ne_zero.mpr hw.1, hw.2.1.neg.trans hA, hw.2.2.neg.trans hB⟩

theorem reduceSigns (P : Set Vec) (hn : ∀ v ∈ P, v ≠ 0) (hs : ∀ v ∈ P, -v ∈ P) (p : ℂ) :
    (Tie P p ↔ Tie (rep P) p) ∧ (Limiting P p ↔ Limiting (rep P) p) ∧
    (Excluded P p ↔ Excluded (rep P) p) := by
  have pick (u : Vec) (hu : u ∈ P) : ∃ v ∈ rep P, (v = u ∨ v = -u) ∧
      ‖lin v p‖ = ‖lin u p‖ := by
    rcases rep_or_neg P hn hs u hu with h|h
    · exact ⟨u,h,Or.inl rfl,rfl⟩
    · refine ⟨-u,h,Or.inr rfl,?_⟩
      have e : lin (-u) p = -lin u p := by simp only [lin, Pi.neg_apply, Int.cast_neg, neg_mul, neg_add]
      rw [e,norm_neg]
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,v,hv,hneq,hneg,he,hm⟩
    obtain ⟨x,hx,hxu,ex⟩ := pick u hu
    obtain ⟨y,hy,hyv,ey⟩ := pick v hv
    refine ⟨x,hx,y,hy,?_,rep_ne_neg P _ hx _ hy,ex.trans (he.trans ey.symm),
      fun i hi => ex.le.trans (hm i hi.1)⟩
    rcases hxu with rfl|rfl <;> rcases hyv with rfl|rfl
    · exact hneq
    · exact hneg
    · exact fun e => hneg (neg_eq_iff_eq_neg.mp e)
    · exact fun e => hneq (neg_injective e)
  · rintro ⟨u,hu,v,hv,hneq,hneg,he,hm⟩
    refine ⟨u,hu.1,v,hv.1,hneq,hneg,he,?_⟩
    intro i hi
    obtain ⟨j,hj,_,ej⟩ := pick i hi
    exact (hm j hj).trans ej.le
  · intro h ε hε
    filter_upwards [h ε hε] with k hk hke
    obtain ⟨z,hz,hd,hzero⟩ := hk hke
    exact ⟨z,hz,hd,(sign_zero_iff P hn hs k hke z).mp hzero⟩
  · intro h ε hε
    filter_upwards [h ε hε] with k hk hke
    obtain ⟨z,hz,hd,hzero⟩ := hk hke
    exact ⟨z,hz,hd,(sign_zero_iff P hn hs k hke z).mpr hzero⟩
  · rintro ⟨U,hU,h⟩
    refine ⟨U,hU,?_⟩
    filter_upwards [h] with k hk hke z hz hzero
    exact hk hke z hz ((sign_zero_iff P hn hs k hke z).mpr hzero)
  · rintro ⟨U,hU,h⟩
    refine ⟨U,hU,?_⟩
    filter_upwards [h] with k hk hke z hz hzero
    exact hk hke z hz ((sign_zero_iff P hn hs k hke z).mp hzero)

end Hecke
end

/-! ## Reflect -/

section
namespace Hecke
open scoped ComplexConjugate

/-- A zero of at least one of the full residue-class series at level N. -/
def anyZero (N : ℤ) (k : ℕ) (z : ℂ) : Prop :=
  ∃ A B : ℤ, IsZero (residue N A B) k z

private theorem vec_ext {v w : Vec} (h₀ : v 0 = w 0) (h₁ : v 1 = w 1) : v = w :=
  funext (Fin.forall_fin_two.mpr ⟨h₀,h₁⟩)

private def swapVec : Vec ≃ Vec where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv _ := vec_ext rfl rfl
  right_inv _ := vec_ext rfl rfl

private def shiftVec (a : ℤ) : Vec ≃ Vec where
  toFun v := ![-v 0, v 1 + a * v 0]
  invFun v := ![-v 0, v 1 + a * v 0]
  left_inv v := vec_ext (neg_neg _) (show v 1 + a * v 0 + a * -v 0 = v 1 by ring)
  right_inv v := vec_ext (neg_neg _) (show v 1 + a * v 0 + a * -v 0 = v 1 by ring)

private def swapResidue (N A B : ℤ) : residue N A B ≃ residue N B A :=
  swapVec.subtypeEquiv (by
    intro v
    have h : swapVec v ≠ 0 ↔ v ≠ 0 := by
      have h0 : swapVec 0 = 0 := vec_ext rfl rfl
      rw [← h0, Ne, swapVec.injective.eq_iff, h0]
    change (v ≠ 0 ∧ v 0 ≡ A [ZMOD N] ∧ v 1 ≡ B [ZMOD N]) ↔
      (swapVec v ≠ 0 ∧ v 1 ≡ B [ZMOD N] ∧ v 0 ≡ A [ZMOD N])
    rw [h]
    exact and_congr_right fun _ => and_comm)

private def shiftResidue (a N A B : ℤ) : residue N A B ≃ residue N (-A) (B+a*A) :=
  (shiftVec a).subtypeEquiv (by
    intro v
    have h : shiftVec a v ≠ 0 ↔ v ≠ 0 := by
      have h0 : shiftVec a 0 = 0 := vec_ext (neg_zero) (show (0:ℤ) + a * 0 = 0 by ring)
      rw [← h0, Ne, (shiftVec a).injective.eq_iff, h0]
    change (v ≠ 0 ∧ v 0 ≡ A [ZMOD N] ∧ v 1 ≡ B [ZMOD N]) ↔
      (shiftVec a v ≠ 0 ∧ -v 0 ≡ -A [ZMOD N] ∧ v 1 + a * v 0 ≡ B + a * A [ZMOD N])
    rw [h]
    refine and_congr_right fun _ => ⟨fun ⟨hm,hn⟩ =>
      ⟨hm.neg, hn.add (hm.mul_left a)⟩, fun ⟨hm,hn⟩ => ?_⟩
    have hm' : v 0 ≡ A [ZMOD N] := by simpa only [neg_neg] using hm.neg
    exact ⟨hm', by simpa only [add_sub_cancel_right] using hn.sub (hm'.mul_left a)⟩)

/-- Reflection in the unit semicircle swaps the two residue labels. -/
theorem reflectS (N : ℤ) (k : ℕ) (z : ℂ) (hz : 0 < z.im) (h : anyZero N k z) :
    anyZero N k (1 / conj z) := by
  obtain ⟨A,B,h⟩ := h
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have hc : conj z ≠ 0 := (map_ne_zero _).mpr hz0
  refine ⟨B,A,?_⟩
  unfold IsZero at h ⊢
  apply (swapResidue N A B).hasSum_iff.mp
  have hh := (Complex.hasSum_conj'.mpr h).mul_left ((conj z)^k)
  rw [map_zero, mul_zero] at hh
  apply hh.congr_fun
  intro v
  change (1 / ((v.val 1 : ℂ) * (1 / conj z) + (v.val 0 : ℂ)))^k = _
  have he : (v.val 1 : ℂ) * (1 / conj z) + (v.val 0 : ℂ) =
      conj (lin v.val z) / conj z := by
    simp only [lin, map_add, map_mul, map_intCast]
    field_simp
    ring
  rw [he, div_div_eq_mul_div, one_mul, map_pow, map_div₀, map_one,
    ← mul_pow, ← mul_div_assoc, mul_one]

/-- Reflection in the vertical line with real part a/2 permutes the labels. -/
theorem reflectT (N : ℤ) (k : ℕ) (a : ℤ) (z : ℂ) (_hz : 0 < z.im) (h : anyZero N k z) :
    anyZero N k ((a:ℂ) - conj z) := by
  obtain ⟨A,B,h⟩ := h
  refine ⟨-A,B+a*A,?_⟩
  unfold IsZero at h ⊢
  apply (shiftResidue a N A B).hasSum_iff.mp
  have hh := Complex.hasSum_conj'.mpr h
  rw [map_zero] at hh
  apply hh.congr_fun
  intro v
  change (1 / (((-v.val 0 : ℤ) : ℂ) * ((a:ℂ)-conj z) +
    ((v.val 1 + a * v.val 0 : ℤ) : ℂ)))^k = _
  simp only [lin, map_pow, map_div₀, map_one, map_add, map_mul, map_intCast,
    Int.cast_neg, Int.cast_add, Int.cast_mul]
  ring_nf

end Hecke
end

/-! ## Global -/

section
namespace Hecke
open Filter Topology

/-- Every residue class has a representative other than the origin. -/
theorem residue_nonempty (N A B : ℤ) (hn : 0 < N) : (residue N A B).Nonempty := by
  by_cases h : A = 0
  · subst A
    refine ⟨![N,B], ?_, ?_, Int.ModEq.refl B⟩
    · intro heq
      exact hn.ne' (congrFun heq 0)
    · change N ≡ 0 [ZMOD N]
      rw [Int.modEq_iff_dvd, zero_sub]
      exact dvd_neg.mpr (dvd_refl N)
  · refine ⟨![A,B], ?_, Int.ModEq.refl A, Int.ModEq.refl B⟩
    intro heq
    exact h (congrFun heq 0)

theorem residue_reduce (N A B : ℤ) : residue N A B = residue N (A%N) (B%N) := by
  ext v
  simp only [residue, Set.mem_setOf_eq, Int.ModEq, Int.emod_emod]

/-- Local exclusion for each fixed label implies exclusion on a common
neighborhood, by the finiteness of the set of labels at a fixed level. -/
theorem globalExclusion (N : ℤ) (hn : 0 < N) (p : ℂ)
    (he : ∀ A B : ℤ, Excluded (residue N A B) p) :
    ∃ U ∈ 𝓝 p, ∀ᶠ k : ℕ in atTop, Even k → ∀ z ∈ U, ¬ anyZero N k z := by
  unfold Excluded at he
  choose U hU hE using he
  let S := Set.Ico (0 : ℤ) N
  have hS : S.Finite := Set.finite_Ico _ _
  have hmod (a : ℤ) : a%N ∈ S := ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  refine ⟨{z | ∀ A ∈ S, ∀ B ∈ S, z ∈ U A B}, ?_, ?_⟩
  · exact (eventually_all_finite hS).mpr fun A _ =>
      (eventually_all_finite hS).mpr fun B _ => hU A B
  · have h : ∀ᶠ k : ℕ in atTop, ∀ A ∈ S, ∀ B ∈ S,
        Even k → ∀ z ∈ U A B, ¬ IsZero (residue N A B) k z :=
      (eventually_all_finite hS).mpr fun A _ =>
        (eventually_all_finite hS).mpr fun B _ => hE A B
    filter_upwards [h] with k hk hk' z hz hzero
    obtain ⟨A,B,hAB⟩ := hzero
    rw [residue_reduce] at hAB
    exact hk _ (hmod A) _ (hmod B) hk' z (hz _ (hmod A) _ (hmod B)) hAB

end Hecke
end

/-! ## Fold -/

section
namespace Hecke
open Filter Topology ComplexConjugate
noncomputable section

def closedF : Set ℂ := {z | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}

private def stripFold (z : ℂ) : ℂ :=
  if 1/2 < z.re then 1 - conj z else if z.re < -(1/2) then -1 - conj z else z

private def arcFold (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then 1 / conj z else z

private lemma tendstoStrip (p : ℂ) (hp : p ∈ closedF) :
    Tendsto stripFold (𝓝 p) (𝓝 p) := by
  have ⟨hl, hr⟩ := abs_le.mp hp.2.1
  intro U hU
  change ∀ᶠ z in 𝓝 p, stripFold z ∈ U
  have rt : ∀ᶠ z in 𝓝 p, 1/2 < z.re → 1 - conj z ∈ U := by
    rcases hr.eq_or_lt with e|h
    · have hh : ContinuousAt (fun z : ℂ => 1 - conj z) p := by fun_prop
      have he : 1 - conj p = p := by apply Complex.ext <;> simp; linarith
      filter_upwards [hh.tendsto.eventually (show ∀ᶠ z in 𝓝 (1 - conj p), z ∈ U by
        rw [he]; exact hU)] with z hz _
      exact hz
    · filter_upwards [(Complex.continuous_re.tendsto p).eventually_lt_const h] with z hz hh
      exact (hz.not_gt hh).elim
  have lt : ∀ᶠ z in 𝓝 p, z.re < -(1/2) → -1 - conj z ∈ U := by
    rcases hl.eq_or_lt with e|h
    · have hh : ContinuousAt (fun z : ℂ => -1 - conj z) p := by fun_prop
      have he : -1 - conj p = p := by apply Complex.ext <;> simp; linarith
      filter_upwards [hh.tendsto.eventually (show ∀ᶠ z in 𝓝 (-1 - conj p), z ∈ U by
        rw [he]; exact hU)] with z hz _
      exact hz
    · filter_upwards [(Complex.continuous_re.tendsto p).eventually_const_lt h] with z hz hh
      exact (hz.not_gt hh).elim
  filter_upwards [rt, lt, hU] with z hz hz' hz''
  unfold stripFold
  split_ifs with ha hb
  · exact hz ha
  · exact hz' hb
  · exact hz''

private lemma tendstoArc (p : ℂ) (hp : p ∈ closedF) :
    Tendsto arcFold (𝓝 p) (𝓝 p) := by
  intro U hU
  change ∀ᶠ z in 𝓝 p, arcFold z ∈ U
  rcases hp.2.2.eq_or_lt with e|h
  · have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
    have hh : ContinuousAt (fun z : ℂ => 1 / conj z) p :=
      continuousAt_const.div (by fun_prop) (by simpa using hp0)
    have he : 1 / conj p = p := by
      rw [one_div, Complex.inv_def, Complex.normSq_conj, ← Complex.sq_norm, ← e]
      simp
    filter_upwards [hh.tendsto.eventually (show ∀ᶠ z in 𝓝 (1 / conj p), z ∈ U by
      rw [he]; exact hU), hU] with z hz hz'
    unfold arcFold
    split <;> assumption
  · filter_upwards [(continuous_norm.tendsto p).eventually_const_lt h, hU] with z hz hz'
    rwa [arcFold, if_neg hz.not_gt]

private lemma stripRe (z : ℂ) (h : |z.re| < 1) : |(stripFold z).re| ≤ 1/2 := by
  have ⟨hl,hr⟩ := abs_lt.mp h
  unfold stripFold
  split_ifs <;> rw [abs_le] <;> simp <;> constructor <;> linarith

private lemma stripIm (z : ℂ) : (stripFold z).im = z.im := by
  unfold stripFold
  split_ifs <;> simp

private lemma arcIm (z : ℂ) (hz : 0 < z.im) : 0 < (arcFold z).im := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  unfold arcFold
  split
  · rw [one_div, Complex.inv_im, Complex.normSq_conj, Complex.conj_im, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr h0)
  · exact hz

private lemma afterArcNorm (z : ℂ) (hz : 0 < z.im) (hx : |z.re| ≤ 1/2) :
    1 ≤ ‖stripFold (arcFold z)‖ := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  by_cases h : ‖z‖ < 1
  · rw [arcFold, if_pos h, one_div]
    have h0 : z ≠ 0 := by rintro rfl; simp at hz
    have hp := Complex.normSq_pos.mpr h0
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [one_pow, Complex.sq_norm]
    unfold stripFold
    split_ifs
    · simp [Complex.normSq_sub, Complex.inv_re]
      rw [div_eq_mul_inv]
      linarith only [mul_le_mul_of_nonneg_right hr (inv_pos.mpr hp).le]
    · simp [Complex.normSq_sub, Complex.inv_re]
      rw [div_eq_mul_inv]
      linarith only [mul_le_mul_of_nonneg_right hl (inv_pos.mpr hp).le]
    · rw [Complex.normSq_inv, Complex.normSq_conj]
      exact (one_le_inv₀ hp).mpr (by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z])
  · rw [arcFold, if_neg h, stripFold, if_neg hr.not_gt, if_neg hl.not_gt]
    exact le_of_not_gt h

/-- Fold back across the sides of the modular region, using at most
three reflections. The radius does not depend on the invariant set. -/
theorem fold (p : ℂ) (hp : p ∈ closedF) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℂ → Prop),
      (∀ z : ℂ, 0 < z.im → P z → P (1 / conj z)) →
      (∀ z : ℂ, 0 < z.im → P z → P (1 - conj z)) →
      (∀ z : ℂ, 0 < z.im → P z → P (-1 - conj z)) →
      ∀ z : ℂ, dist z p < δ → P z → ∃ w ∈ closedF, dist w p < ε ∧ P w := by
  have ht := tendstoStrip p hp
  have ha := (tendstoArc p hp).comp ht
  have hx := (Complex.continuous_re.abs.tendsto p).eventually_lt_const
    (lt_of_le_of_lt hp.2.1 (by norm_num : (1:ℝ)/2 < 1))
  have hy := (Complex.continuous_im.tendsto p).eventually_const_lt hp.1
  have hf := (ht.comp ha).eventually (Metric.ball_mem_nhds p he)
  obtain ⟨δ, hd, map⟩ := Metric.eventually_nhds_iff.mp (hy.and (hx.and ((ha.eventually hx).and hf)))
  refine ⟨δ, hd, ?_⟩
  intro P hs ht' hl z hz hP
  obtain ⟨h1,h2,h3,h4⟩ := map hz
  have stripP (w : ℂ) (hw : 0 < w.im) (hw' : P w) : P (stripFold w) := by
    unfold stripFold
    split_ifs
    · exact ht' _ hw hw'
    · exact hl _ hw hw'
    · exact hw'
  have hy1 : 0 < (stripFold z).im := by rw [stripIm]; exact h1
  have hy2 := arcIm _ hy1
  refine ⟨stripFold (arcFold (stripFold z)),
    ⟨by rw [stripIm]; exact hy2, stripRe _ h3, afterArcNorm _ hy1 (stripRe _ h2)⟩, h4, ?_⟩
  apply stripP _ hy2
  unfold arcFold
  split
  · exact hs _ hy1 (stripP z h1 hP)
  · exact stripP z h1 hP

end
end Hecke
end

/-! ## Criterion -/

section
namespace Hecke
open Filter Topology Metric

/-- Ambient dichotomy after choosing representatives modulo sign. -/
theorem orientedCriterion (P : Set Vec) (hn : ∀ x ∈ P, x ≠ 0)
    (hs : ∀ u ∈ P, ∀ v ∈ P, u ≠ -v) (hne : P.Nonempty) (p : ℂ) (hp : 0 < p.im) :
    (Tie P p → Limiting P p) ∧ (¬ Tie P p → Excluded P p) := by
  constructor
  · intro ht ε hε
    obtain ⟨q,hq,hd,a,b,hab,he,hg⟩ := nearbyPair P hn hs p hp ht ε hε
    have hdet := det_ne a.val b.val q hq (hn _ a.property) he
      (fun e => hab (Subtype.ext e)) (hs _ a.property _ b.property)
    let V := ball p ε ∩ {z : ℂ | 0 < z.im}
    have hV : V ∈ 𝓝 q := inter_mem (isOpen_ball.mem_nhds hd)
      ((Complex.continuous_im.tendsto q).eventually_const_lt hq)
    obtain ⟨_,_,hnear⟩ := twoShortestNear P hn a b hab q hq V hV hdet he hg
    filter_upwards [hnear] with k hk _
    obtain ⟨z,hz,_,hzero⟩ := hk
    exact ⟨z,hz.2,hz.1,hzero⟩
  · intro ht
    obtain ⟨u,hmin⟩ := minExists P hn ⟨hne.some,hne.some_mem⟩ p hp
    have hg (i : P) (hi : i ≠ u) : ‖lin u.val p‖ < ‖lin i.val p‖ := by
      apply (hmin i).lt_of_ne
      intro he
      exact ht ⟨u.val,u.property,i.val,i.property,(fun h => hi (Subtype.ext h.symm)),
        hs _ u.property _ i.property,he,fun j hj => hmin ⟨j,hj⟩⟩
    obtain ⟨U,hU,hk⟩ := exclusion P hn u p hp hg
    exact ⟨U,hU,hk.mono (fun _ h _ => h)⟩

/-- The exact finite-position criterion, before clipping to a fundamental domain. -/
theorem classCriterion (N A B : ℤ) (hn : 0 < N) (p : ℂ) (hp : 0 < p.im) :
    (Tie (residue N A B) p → Limiting (residue N A B) p) ∧
    (¬ Tie (residue N A B) p → Excluded (residue N A B) p) := by
  let P := residue N A B
  have h0 : ∀ x ∈ P, x ≠ 0 := fun _ h => h.1
  have hne : P.Nonempty := residue_nonempty N A B hn
  rcases signCases N A B with hs|hs
  · have hne' : (rep P).Nonempty := by
      obtain ⟨u,hu⟩ := hne
      exact (rep_or_neg P h0 hs u hu).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    obtain ⟨he,hl,hu⟩ := reduceSigns P h0 hs p
    obtain ⟨hl',hu'⟩ := orientedCriterion (rep P) (fun _ h => h.1.1) (rep_ne_neg P) hne' p hp
    exact ⟨fun ht => hl.mpr (hl' (he.mp ht)), fun ht => hu.mpr (hu' (mt he.mpr ht))⟩
  · exact orientedCriterion P h0 hs hne p hp

/-- All residues together. Limits on the boundary are attained from the
closed fundamental domain, including both of its corners. -/
theorem closedCriterion (N : ℤ) (hn : 0 < N) (p : ℂ) (hp : p ∈ closedF) :
    (anyTie N p → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, Even k →
      ∃ z ∈ closedF, dist z p < ε ∧ anyZero N k z) ∧
    (¬ anyTie N p → ∃ U ∈ 𝓝 p, ∀ᶠ k : ℕ in atTop, Even k → ∀ z ∈ U, ¬ anyZero N k z) := by
  constructor
  · rintro ⟨A,B,ht⟩ ε he
    obtain ⟨δ,hδ,hfold⟩ := fold p hp ε he
    have hnear := (classCriterion N A B hn p hp.1).1 ht δ hδ
    filter_upwards [hnear] with k hk heven
    obtain ⟨z,_,hz,hzero⟩ := hk heven
    exact hfold (anyZero N k) (reflectS N k)
      (by simpa only [Int.cast_one] using reflectT N k 1)
      (by simpa only [Int.cast_neg, Int.cast_one] using reflectT N k (-1))
      z hz ⟨A,B,hzero⟩
  · intro ht
    exact globalExclusion N hn p fun A B =>
      (classCriterion N A B hn p hp.1).2 fun h => ht ⟨A,B,h⟩

end Hecke
end

/-! ## Compact -/

section
namespace Hecke
open Filter Topology Metric

/-- On a compact test set the two local approximation statements have a
common weight threshold. Distances are to the whole opposite set. -/
theorem localHausdorff (N : ℤ)
    (h : ∀ p ∈ closedF,
      (anyTie N p → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, Even k →
        ∃ z ∈ closedF, dist z p < ε ∧ anyZero N k z) ∧
      (¬ anyTie N p → ∃ U ∈ 𝓝 p, ∀ᶠ k : ℕ in atTop, Even k →
        ∀ z ∈ U, ¬ anyZero N k z))
    (K : Set ℂ) (hc : IsCompact K) (hs : K ⊆ closedF) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Even k →
      (∀ p ∈ K, anyTie N p → ∃ z ∈ closedF, dist z p < ε ∧ anyZero N k z) ∧
      (∀ z ∈ K, anyZero N k z → ∃ p ∈ closedF, dist z p < ε ∧ anyTie N p) := by
  classical
  let R := fun (k : ℕ) (x : ℂ) =>
    (anyTie N x → ∃ z ∈ closedF, dist z x < ε ∧ anyZero N k z) ∧
    (anyZero N k x → ∃ p ∈ closedF, dist x p < ε ∧ anyTie N p)
  have localR (p : ℂ) (hp : p ∈ K) :
      ∃ U ∈ 𝓝 p, ∀ᶠ k : ℕ in atTop, Even k → ∀ x ∈ U, x ∈ K → R k x := by
    by_cases ht : anyTie N p
    · refine ⟨ball p (ε/2), ball_mem_nhds p (half_pos he), ?_⟩
      filter_upwards [(h p (hs hp)).1 ht (ε/2) (half_pos he)] with k hk heven x hx _
      obtain ⟨z, hz, hdist, hz0⟩ := hk heven
      have dx := mem_ball.mp hx
      refine ⟨fun _ => ⟨z, hz, ?_, hz0⟩, fun _ => ⟨p, hs hp, dx.trans (half_lt_self he), ht⟩⟩
      have hd := dist_triangle z p x
      rw [dist_comm p x] at hd
      linarith
    · obtain ⟨V, hV, hno⟩ := (h p (hs hp)).2 ht
      obtain ⟨U, hUV, hU, hpU⟩ := _root_.mem_nhds_iff.mp hV
      refine ⟨U, hU.mem_nhds hpU, ?_⟩
      filter_upwards [hno] with k hk heven x hx hxK
      refine ⟨fun ht' => ?_, fun hx0 => (hk heven x (hUV hx) hx0).elim⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
      obtain ⟨m, hm⟩ := eventually_atTop.1 (hno.and ((h x (hs hxK)).1 ht' δ hδ))
      have hev : Even (m+m) := ⟨m,rfl⟩
      obtain ⟨h₁, h₂⟩ := hm (m+m) (Nat.le_add_right _ _)
      obtain ⟨z, _, hz, hz0⟩ := h₂ hev
      exact (h₁ hev z (hUV (hball (mem_ball.mpr hz))) hz0).elim
  choose U hU hRU using localR
  obtain ⟨t, hcover⟩ := hc.elim_nhds_subcover' U hU
  have hfin : ∀ᶠ k : ℕ in atTop, ∀ p ∈ t, Even k →
      ∀ x ∈ U p.val p.property, x ∈ K → R k x :=
    (eventually_all_finset t).2 fun p _ => hRU p.val p.property
  filter_upwards [hfin] with k hk heven
  have hall (x : ℂ) (hx : x ∈ K) : R k x := by
    obtain ⟨p,hpt,hxp⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact hk p hpt heven x hxp hx
  exact ⟨fun p hp => (hall p hp).1, fun z hz => (hall z hz).2⟩

end Hecke
end

/-! ## High -/

section
namespace Hecke

private theorem sqLin (w : Vec) (p : ℂ) :
    ‖lin w p‖^2 = ((w 0 : ℝ)*p.re + w 1)^2 + ((w 0 : ℝ)*p.im)^2 := by
  rw [Complex.sq_norm]
  simp [lin, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

private theorem highCompare (N m n : ℤ) (hn : 2 ≤ N)
    (hm : m ≡ 1 [ZMOD N]) (hb : n ≡ N/2 [ZMOD N])
    (x y : ℝ) (hx : x+(↑(N/2:ℤ):ℝ) = (N:ℝ)/2) (hy : (N:ℝ) < y) :
    ((N:ℝ)/2)^2 + y^2 ≤ ((m:ℝ)*x+n)^2 + ((m:ℝ)*y)^2 := by
  have hN : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have h0 : m ≠ 0 := by
    rintro rfl
    have := Int.le_of_dvd (show 0 < 1-(0:ℤ) by decide) hm.dvd
    omega
  by_cases h : m = 1 ∨ m = -1
  · have hmx : (m:ℝ)*x = x := by
      rcases h with hm'|hm'
      · simp [hm']
      · have := Int.le_of_dvd (show 0 < 1-m by omega) hm.dvd
        have hN2 : N = 2 := by omega
        subst N
        norm_num at hx
        norm_num [hm']
        linarith
    have hmy : ((m:ℝ)*y)^2 = y^2 := by
      rcases h with hm'|hm' <;> simp [hm']
    rw [hmx, hmy, add_le_add_iff_right]
    have hcases : N/2 ≤ n ∨ n ≤ N/2 - N := by
      by_cases hle : N/2 ≤ n
      · exact Or.inl hle
      · have := Int.le_of_dvd (sub_pos.mpr (lt_of_not_ge hle)) hb.dvd
        omega
    rcases hcases with hle|hle
    · have hh : (↑(N/2:ℤ):ℝ) ≤ n := by exact_mod_cast hle
      have hlow : (N:ℝ)/2 ≤ x+n := by linarith
      exact pow_le_pow_left₀ (by linarith) hlow 2
    · have hh : (n:ℝ) ≤ (↑(N/2:ℤ):ℝ) - N := by exact_mod_cast hle
      have hlow : (N:ℝ)/2 ≤ -(x+n) := by linarith
      simpa only [neg_sq] using pow_le_pow_left₀ (by linarith) hlow 2
  · have hcases : (m:ℝ) ≤ -2 ∨ 2 ≤ (m:ℝ) := by
      exact_mod_cast (show m ≤ -2 ∨ 2 ≤ m by omega)
    have hm2 : 4 ≤ (m:ℝ)^2 := by rcases hcases with h'|h' <;> nlinarith
    have hy' : ((N:ℝ)/2)^2 ≤ y^2 := by nlinarith
    linarith only [hy', mul_le_mul_of_nonneg_right hm2 (sq_nonneg y),
      sq_nonneg y, sq_nonneg ((m:ℝ)*x+n)]

/-- The shortest-denominator locus is unbounded at every level above one,
by taking row 1 and adjacent translates in the residue class of floor(N/2). -/
theorem unboundedTie (N : ℤ) (hn : 2 ≤ N) (H : ℝ) :
    ∃ p ∈ closedF, H < p.im ∧ anyTie N p := by
  let B := N / 2
  let p : ℂ := ⟨(N:ℝ)/2 - B, (N:ℝ)+|H|+1⟩
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hx : p.re + B = (N:ℝ)/2 := sub_add_cancel _ _
  have hy : (N:ℝ) < p.im := by
    change (N:ℝ) < N + |H| + 1
    linarith [abs_nonneg H]
  have hx' : |p.re| ≤ 1/2 := by
    have h1 : 2*(B:ℝ) ≤ N := by exact_mod_cast (show 2*B ≤ N by unfold B; omega)
    have h2 : (N:ℝ) ≤ 2*B+1 := by exact_mod_cast (show N ≤ 2*B+1 by unfold B; omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : p ∈ closedF := by
    refine ⟨by linarith,hx',?_⟩
    exact le_trans (by linarith : (1:ℝ) ≤ p.im) (Complex.im_le_norm p)
  have hH : H < p.im := by
    change H < (N:ℝ)+|H|+1
    linarith [le_abs_self H]
  let u : Vec := ![1,B]
  let v : Vec := ![1,B-N]
  refine ⟨p,hp,hH,1,B,u,?_,v,?_,?_,?_,?_,?_⟩
  · refine ⟨?_,Int.ModEq.refl _,Int.ModEq.refl _⟩
    exact fun he => (by decide : (1:ℤ) ≠ 0) (congrFun he 0)
  · refine ⟨?_,Int.ModEq.refl _,?_⟩
    · exact fun he => (by decide : (1:ℤ) ≠ 0) (congrFun he 0)
    · change B-N ≡ B [ZMOD N]
      rw [Int.modEq_iff_dvd, sub_sub_cancel]
  · intro he
    have : B = B-N := congrFun he 1
    omega
  · intro he
    exact (by decide : (1:ℤ) ≠ -1) (congrFun he 0)
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sqLin, sqLin]
    simp [u,v]
    rw [← add_sub_assoc, hx]
    ring
  · intro i hi
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sqLin, sqLin]
    simpa [u,hx] using highCompare N _ _ hn hi.2.1 hi.2.2 p.re p.im hx hy

end Hecke
end

/-! ## Limits -/

section
namespace Hecke
open Filter Topology Metric

/-- Uniform local Hausdorff convergence. The distance is to the full opposite
set, not to its truncation by K. -/
theorem finiteLimit (N : ℤ) (hn : 0 < N)
    (K : Set ℂ) (hc : IsCompact K) (hs : K ⊆ closedF) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Even k →
      (∀ p ∈ K, anyTie N p → ∃ z ∈ closedF, dist z p < ε ∧ anyZero N k z) ∧
      (∀ z ∈ K, anyZero N k z → ∃ p ∈ closedF, dist z p < ε ∧ anyTie N p) :=
  localHausdorff N (closedCriterion N hn) K hc hs ε he

/-- Exact test for a finite limiting position in the closed fundamental region. -/
theorem limit_iff (N : ℤ) (hn : 0 < N) (p : ℂ) (hp : p ∈ closedF) :
    anyTie N p ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, Even k →
        ∃ z ∈ closedF, dist z p < ε ∧ anyZero N k z := by
  refine ⟨(closedCriterion N hn p hp).1, ?_⟩
  intro h
  by_contra hnot
  obtain ⟨U,hU,he⟩ := (closedCriterion N hn p hp).2 hnot
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k,hk⟩ := eventually_atTop.1 (he.and (h ε hε))
  obtain ⟨a,b⟩ := hk (k+k) (by omega)
  obtain ⟨z,_,hd,hz⟩ := b (Even.add_self k)
  exact a (Even.add_self k) z (hs hd) hz

/-- At every level ≥2, zeros escape every fixed height. -/
theorem escapeAll (N : ℤ) (hn : 2 ≤ N) (H : ℝ) :
    ∀ᶠ k : ℕ in atTop, Even k → ∃ z ∈ closedF, H < z.im ∧ anyZero N k z := by
  obtain ⟨p,hp,hH,ht⟩ := unboundedTie N hn H
  have h := (limit_iff N (by omega) p hp).mp ht _ (sub_pos.mpr hH)
  filter_upwards [h] with k hk he
  obtain ⟨z,hz,hd,hzero⟩ := hk he
  refine ⟨z,hz,?_,hzero⟩
  have hle := Complex.im_le_norm (p-z)
  rw [Complex.sub_im,norm_sub_rev,← dist_eq_norm] at hle
  linarith only [hd,hle]

/-- The finite-position limit is always closed inside the closed fundamental region. -/
theorem tieComplement (N : ℤ) (hn : 0 < N) (p : ℂ) (hp : p ∈ closedF) (ht : ¬ anyTie N p) :
    ∃ U ∈ 𝓝 p, ∀ z ∈ U, z ∈ closedF → ¬ anyTie N z := by
  obtain ⟨U,hU,he⟩ := (closedCriterion N hn p hp).2 ht
  obtain ⟨V,hVU,hV,hpV⟩ := _root_.mem_nhds_iff.mp hU
  refine ⟨V,hV.mem_nhds hpV,?_⟩
  intro z hz hzf htz
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hz)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (he.and ((limit_iff N hn z hzf).mp htz ε hε))
  obtain ⟨a,b⟩ := hk (k+k) (by omega)
  obtain ⟨w,_,hd,hw⟩ := b (Even.add_self k)
  exact a (Even.add_self k) w (hVU (hs hd)) hw

end Hecke
end

/-! ## Spherical -/

section
namespace Hecke
open Filter Topology Metric
noncomputable section

/-- Chordal distance between finite points, with sphere diameter one. -/
def chord (z w : ℂ) : ℝ := dist z w /
  (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))

/-- Chordal distance to infinity. -/
def chordInf (z : ℂ) : ℝ := 1 / Real.sqrt (1 + ‖z‖ ^ 2)

private lemma one_le_scale (z : ℂ) : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z‖])

private lemma norm_le_scale (z : ℂ) : ‖z‖ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem chord_le_dist (z w : ℂ) : chord z w ≤ dist z w :=
  div_le_self dist_nonneg (one_le_mul_of_one_le_of_one_le (one_le_scale z) (one_le_scale w))

theorem chord_le_sum (z w : ℂ) : chord z w ≤ chordInf z + chordInf w := by
  have h₁ := zero_lt_one.trans_le (one_le_scale z)
  have h₂ := zero_lt_one.trans_le (one_le_scale w)
  unfold chord chordInf
  rw [div_add_div _ _ h₁.ne' h₂.ne', one_mul, mul_one]
  apply div_le_div_of_nonneg_right _ (mul_pos h₁ h₂).le
  rw [dist_eq_norm, add_comm]
  exact (norm_sub_le z w).trans (add_le_add (norm_le_scale z) (norm_le_scale w))

private lemma nearInfinity (ε : ℝ) (he : 0 < ε) (z : ℂ) (h : 2/ε < ‖z‖) :
    chordInf z < ε/2 := by
  have hs := zero_lt_one.trans_le (one_le_scale z)
  rw [chordInf, div_lt_iff₀ hs]
  have h' := (div_lt_iff₀ he).mp (h.trans_le (norm_le_scale z))
  linarith

theorem closedF_isClosed : IsClosed closedF := by
  have h : closedF = {z : ℂ | 0 ≤ z.im} ∩
      ({z : ℂ | |z.re| ≤ 1/2} ∩ {z : ℂ | 1 ≤ ‖z‖}) := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1.le,hz.2⟩
    · rintro ⟨(hy : 0 ≤ z.im), (hx : |z.re| ≤ 1/2), (hr : 1 ≤ ‖z‖)⟩
      refine ⟨lt_of_le_of_ne hy ?_,hx,hr⟩
      intro he
      obtain ⟨hl,hu⟩ := abs_le.mp hx
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hr 2
      rw [Complex.sq_norm, Complex.normSq_apply, ← he] at hsq
      nlinarith
  rw [h]
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le continuous_const continuous_norm))

/-- Matching in both directions in the chordal metric, including the point
at infinity on the limit side. Only one bounded test region is needed. -/
theorem spherical (N : ℤ) (hn : 2 ≤ N)
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ closedF → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop, Even k →
        (∀ p ∈ K, anyTie N p → ∃ z ∈ closedF, dist z p < ε ∧ anyZero N k z) ∧
        (∀ z ∈ K, anyZero N k z → ∃ p ∈ closedF, dist z p < ε ∧ anyTie N p))
    (hesc : ∀ H : ℝ, ∀ᶠ k : ℕ in atTop, Even k →
      ∃ z ∈ closedF, H < z.im ∧ anyZero N k z) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Even k →
      (∀ p ∈ closedF, anyTie N p → ∃ z ∈ closedF, chord z p < ε ∧ anyZero N k z) ∧
      (∀ z ∈ closedF, anyZero N k z → ∃ p ∈ closedF, chord z p < ε ∧ anyTie N p) ∧
      (∃ z ∈ closedF, chordInf z < ε ∧ anyZero N k z) := by
  let R := 2/ε
  let K := closedBall (0:ℂ) R ∩ closedF
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right closedF_isClosed
  have mem (x : ℂ) (hx : x ∈ closedF) (hy : ‖x‖ ≤ R) : x ∈ K :=
    ⟨mem_closedBall.mpr (by rwa [dist_zero_right]), hx⟩
  obtain ⟨b, hb, hb', hbt⟩ := unboundedTie N hn R
  have hbInf := nearInfinity ε he b (hb'.trans_le (Complex.im_le_norm b))
  filter_upwards [h K hk Set.inter_subset_right ε he, hesc R] with k hlocal high heven
  obtain ⟨a, ha, ha', haz⟩ := high heven
  have haInf := nearInfinity ε he a (ha'.trans_le (Complex.im_le_norm a))
  refine ⟨?_, ?_, ⟨a,ha,haInf.trans (half_lt_self he),haz⟩⟩
  · intro p hp ht
    rcases le_or_gt ‖p‖ R with hsmall|hlarge
    · obtain ⟨z,hz,hd,hz0⟩ := (hlocal heven).1 p (mem p hp hsmall) ht
      exact ⟨z,hz,(chord_le_dist _ _).trans_lt hd,hz0⟩
    · exact ⟨a,ha,(chord_le_sum a p).trans_lt
        (by linarith only [haInf, nearInfinity ε he p hlarge]),haz⟩
  · intro z hz hz0
    rcases le_or_gt ‖z‖ R with hsmall|hlarge
    · obtain ⟨p,hp,hd,ht⟩ := (hlocal heven).2 z (mem z hz hsmall) hz0
      exact ⟨p,hp,(chord_le_dist _ _).trans_lt hd,ht⟩
    · exact ⟨b,hb,(chord_le_sum z b).trans_lt
        (by linarith only [hbInf, nearInfinity ε he z hlarge]),hbt⟩

end
end Hecke
end

/-! ## Analytic -/

section
namespace Hecke
open Filter Metric Topology Function.Periodic

/-- The cusp coordinate identifies the upper half-plane modulo translations
with a punctured disk. Boundedness removes the puncture, and the isolated
zeros theorem then rules out zeros arbitrarily high in the half-plane. -/
theorem cusp_free (f : ℂ → ℂ) (N : ℝ) (hn : 0 < N)
    (hper : Function.Periodic f (N:ℂ))
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hb : ∃ B : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖f z‖ ≤ B)
    (hne : ∃ z : ℂ, 0 < z.im ∧ f z ≠ 0) :
    ∃ H : ℝ, ∀ z : ℂ, H < z.im → f z ≠ 0 := by
  have hhol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ f z := by
    rw [eventually_comap]
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy z hz
    exact hd z (hz.symm ▸ hy)
  have hbd : BoundedAtFilter (comap Complex.im atTop) f := by
    obtain ⟨B,hB⟩ := hb
    refine Asymptotics.isBigO_iff.mpr ⟨B,eventually_comap.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy z hz
    simpa only [Pi.one_apply,norm_one,mul_one] using hB z (hz.symm ▸ hy)
  have hball (z : ℂ) : qParam N z ∈ ball (0:ℂ) 1 ↔ 0 < z.im := by
    simpa only [mem_ball,dist_zero_right,mul_zero,zero_div,Real.exp_zero]
      using norm_qParam_lt_iff hn 0 z
  have hdiff : DifferentiableOn ℂ (cuspFunction N f) (ball 0 1) := by
    intro q hq
    apply DifferentiableAt.differentiableWithinAt
    by_cases h : q = 0
    · subst q
      exact differentiableAt_cuspFunction_zero hn hper hhol hbd
    have heq := qParam_right_inv hn.ne' h
    have hi := (hball (invQParam N q)).mp (heq.symm ▸ hq)
    exact heq ▸ differentiableAt_cuspFunction hn.ne' hper (hd _ hi)
  have ha := hdiff.analyticOnNhd isOpen_ball
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have hfree : ∀ᶠ q in 𝓝[≠] (0:ℂ), cuspFunction N f q ≠ 0 := by
    refine (ha 0 h0).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro hz
    have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0:ℂ) 1).isPreconnected h0 hz
    obtain ⟨z,hz',hne'⟩ := hne
    apply hne'
    rw [← eq_cuspFunction hn.ne' hper z]
    exact hzero ((hball z).mpr hz')
  obtain ⟨H,hH⟩ := eventually_atTop.mp
    (eventually_comap.mp ((qParam_tendsto hn).eventually hfree))
  refine ⟨H,fun z hz => ?_⟩
  simpa only [eq_cuspFunction hn.ne' hper] using hH z.im hz.le z rfl

end Hecke
end

/-! ## Period -/

section
namespace Hecke

private theorem periodic_ext {v w : Vec} (h₀ : v 0 = w 0) (h₁ : v 1 = w 1) : v = w :=
  funext (Fin.forall_fin_two.mpr ⟨h₀,h₁⟩)

private def shearVec (N : ℤ) : Vec ≃ Vec where
  toFun v := ![v 0, v 1 + N * v 0]
  invFun v := ![v 0, v 1 - N * v 0]
  left_inv v := periodic_ext rfl (add_sub_cancel_right (v 1) (N * v 0))
  right_inv v := periodic_ext rfl (sub_add_cancel (v 1) (N * v 0))

private def shearResidue (N A B : ℤ) : residue N A B ≃ residue N A B :=
  (shearVec N).subtypeEquiv (by
    intro v
    have h : shearVec N v ≠ 0 ↔ v ≠ 0 := by
      have h0 : shearVec N 0 = 0 := periodic_ext rfl (show (0:ℤ) + N * 0 = 0 by ring)
      rw [← h0, Ne, (shearVec N).injective.eq_iff, h0]
    change (v ≠ 0 ∧ v 0 ≡ A [ZMOD N] ∧ v 1 ≡ B [ZMOD N]) ↔
      (shearVec N v ≠ 0 ∧ v 0 ≡ A [ZMOD N] ∧ v 1 + N * v 0 ≡ B [ZMOD N])
    rw [h]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      ⟨Int.modEq_add_fac _, fun hv => ?_⟩
    simpa only [mul_neg, add_neg_cancel_right] using Int.modEq_add_fac (-(v 0)) hv)

/-- Translation by the integral level acts by a shear of the lattice.
This argument uses the full residue class and works for all exponents. -/
theorem G_periodic (N A B : ℤ) (k : ℕ) : Function.Periodic (G N A B k) (N:ℂ) := by
  intro z
  unfold G
  refine Eq.trans ?_ ((shearResidue N A B).tsum_eq
    (fun v : residue N A B => 1 / (lin v.val z)^k))
  apply tsum_congr
  intro v
  have hlin : lin v.val (z + N) = lin (shearResidue N A B v).val z := by
    change (v.val 0:ℂ) * (z + N) + (v.val 1:ℂ) =
      (v.val 0:ℂ) * z + ((v.val 1 + N * v.val 0 : ℤ) : ℂ)
    rw [Int.cast_add, Int.cast_mul]
    ring
  rw [hlin]

/-- A bound for one vertical strip extends above the same height by
subtracting an integral multiple of the positive real period. -/
theorem bound_from_strip (f : ℂ → ℂ) (N : ℝ) (hn : 0 < N)
    (hper : Function.Periodic f (N:ℂ))
    (hb : ∃ B : ℝ, ∀ z : ℂ, |z.re| ≤ N → 1 ≤ z.im → ‖f z‖ ≤ B) :
    ∃ B : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖f z‖ ≤ B := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B, fun z hz => ?_⟩
  let n : ℤ := ⌊z.re / N⌋
  have hlo : (n:ℝ) * N ≤ z.re := (le_div_iff₀ hn).mp (Int.floor_le _)
  have hhi : z.re < ((n:ℝ) + 1) * N := (div_lt_iff₀ hn).mp (Int.lt_floor_add_one _)
  rw [← hper.sub_zsmul_eq n]
  apply hB
  · simp only [zsmul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.intCast_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simpa only [zsmul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.intCast_im,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_zero] using hz

end Hecke
end

/-! ## Generic -/

section
namespace Hecke

private theorem avoid {ι : Type} [Countable ι] (f : ι → ℝ) (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, t ∉ Set.range f := by
  by_contra! h
  have hc : (Set.Ioo a b).Countable := (Set.countable_range f).mono (fun _ ht => h _ ht)
  exact hab.not_ge (by simpa using hc)

private theorem separate (x : ℝ)
    (hx : x ∉ Set.range (fun d : ℤ × ℤ => (d.1 : ℝ)/d.2))
    (u v : Vec) (h : (u 0 : ℝ)*x+u 1 = (v 0 : ℝ)*x+v 1) : u = v := by
  have h0 : u 0 = v 0 := by
    by_contra he
    apply hx
    refine ⟨(v 1-u 1,u 0-v 0), ?_⟩
    simp only [Int.cast_sub]
    rw [div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast he : (u 0:ℝ) ≠ v 0))]
    linarith
  rw [h0] at h
  have h1 : u 1 = v 1 := by exact_mod_cast add_left_cancel h
  exact funext (Fin.forall_fin_two.mpr ⟨h0,h1⟩)

/-- Choose a real part avoiding all rational values, then an imaginary part
whose square avoids the countably many possible equalities across rows. -/
theorem generic (N : ℤ) (_hn : 0 < N) : ∃ p ∈ closedF, ¬ anyTie N p := by
  obtain ⟨x, ⟨hx,hx'⟩, hrat⟩ := avoid (fun d : ℤ × ℤ => (d.1 : ℝ)/d.2)
    0 (1/2) (by norm_num)
  let X := fun v : Vec => (v 0:ℝ)*x + v 1
  let Y := fun v : Vec => (v 0:ℝ)^2
  let F := fun d : Vec × Vec => (X d.2 ^ 2 - X d.1 ^ 2) / (Y d.1 - Y d.2)
  obtain ⟨t,⟨ht,_⟩,haway⟩ := avoid F 1 2 (by norm_num)
  let p : ℂ := ⟨x,Real.sqrt t⟩
  have hy : 1 < p.im := by
    change 1 < Real.sqrt t
    exact (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by linarith)
  have hp : p ∈ closedF := by
    refine ⟨by linarith, ?_, hy.le.trans (Complex.im_le_norm p)⟩
    change |x| ≤ 1/2
    rw [abs_of_pos hx]; exact hx'.le
  refine ⟨p,hp,?_⟩
  rintro ⟨A,B,u,_,v,_,hne,hneg,heq,_⟩
  have hs (w : Vec) : ‖lin w p‖^2 = X w ^ 2 + Y w * t := by
    rw [Complex.sq_norm]
    simp [lin, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, p, X,Y, pow_two]
    rw [mul_mul_mul_comm (w 0:ℝ) _ _ _, Real.mul_self_sqrt (by linarith)]
  have h : X u^2 + Y u*t = X v^2 + Y v*t := by rw [← hs, ← hs, heq]
  have hY : Y u = Y v := by
    by_contra hh
    apply haway
    refine ⟨(u,v), ?_⟩
    change (X v ^ 2 - X u ^ 2) / (Y u - Y v) = t
    rw [div_eq_iff (sub_ne_zero.mpr hh)]
    linarith
  rw [hY] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel h) with h'|h'
  · exact hne (separate x hrat u v h')
  · apply hneg
    apply separate x hrat
    simpa [X,neg_add, add_comm] using h'

end Hecke
end

/-! ## Regular -/

section
namespace Hecke
open Filter Topology EisensteinSeries UpperHalfPlane

/-- Uniform domination on a strip that extends up to the cusp. -/
theorem stripMajorant (N A B : ℤ) (k : ℕ) (hk : 4 ≤ k) (R Y : ℝ) (hY : 0 < Y) :
    ∃ b : residue N A B → ℝ, Summable b ∧
      ∀ z : ℂ, |z.re| ≤ R → Y ≤ z.im →
        ∀ v : residue N A B, ‖1 / (lin v.val z)^k‖ ≤ b v := by
  let w : ℍ := ⟨⟨R,Y⟩, hY⟩
  have hkt : (2 : ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  refine ⟨fun v => r w ^ (-(k:ℝ)) * ‖v.val‖ ^ (-(k:ℝ)), ?_, ?_⟩
  · exact ((summable_one_div_norm_rpow hkt).subtype _).mul_left (r w ^ (-(k:ℝ)))
  intro z hz hy v
  have hv : (⟨z,hY.trans_le hy⟩ : ℍ) ∈ verticalStrip R Y := ⟨hz,hy⟩
  have h := summand_bound_of_mem_verticalStrip (le_trans (by norm_num) hkt.le) v.val hY hv
  rw [one_div, norm_inv, norm_pow]
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, lin] using h

/-- On the upper half-plane the residue-class series is holomorphic, and
its zeros agree with zeros defined by convergence. It is bounded on the high strip. -/
theorem G_regular (N A B : ℤ) (k : ℕ) (hk : 4 ≤ k) :
    (∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (G N A B k) z) ∧
    (∀ z : ℂ, 0 < z.im → (G N A B k z = 0 ↔ IsZero (residue N A B) k z)) ∧
    (∃ C : ℝ, ∀ z : ℂ, |z.re| ≤ (N:ℝ) → 1 ≤ z.im → ‖G N A B k z‖ ≤ C) := by
  let F := fun (v : residue N A B) (z : ℂ) => 1 / (lin v.val z)^k
  refine ⟨?_,?_,?_⟩
  · intro p hp
    let R := |p.re| + 1
    let Y := p.im / 2
    have hY : 0 < Y := half_pos hp
    obtain ⟨b, hb, hm⟩ := stripMajorant N A B k hk R Y hY
    let U := {z : ℂ | |z.re| < R ∧ Y < z.im}
    have hU : IsOpen U :=
      (isOpen_lt Complex.continuous_re.abs continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hpU : p ∈ U := ⟨lt_add_one _,half_lt_self hp⟩
    have hd (v : residue N A B) : DifferentiableOn ℂ (F v) U := by
      intro z hz
      have hne : lin v.val z ≠ 0 := lin_ne _ v.property.1 z (hY.trans hz.2)
      have hlin : DifferentiableAt ℂ (lin v.val) z := by unfold lin; fun_prop
      exact ((differentiableAt_const _).div (hlin.pow k) (pow_ne_zero k hne)).differentiableWithinAt
    exact (Complex.differentiableOn_tsum_of_summable_norm (F := F) hb hd hU
      (fun v z hz => hm z hz.1.le hz.2.le v)).differentiableAt (hU.mem_nhds hpU)
  · intro z hz
    refine ⟨?_, fun h => h.G_eq_zero⟩
    intro h
    obtain ⟨b,hb,hm⟩ := stripMajorant N A B k hk |z.re| z.im hz
    have hs : Summable (fun v => F v z) := hb.of_norm_bounded (hm z le_rfl le_rfl)
    have ht : HasSum (fun v => F v z) (G N A B k z) := hs.hasSum
    rw [h] at ht
    simpa only [IsZero, div_pow, one_pow, F] using ht
  · obtain ⟨b,hb,hm⟩ := stripMajorant N A B k hk N 1 zero_lt_one
    exact ⟨∑' v, b v, fun z hz hy => tsum_of_norm_bounded hb.hasSum (hm z hz hy)⟩

end Hecke
end

/-! ## Divergence -/

section
namespace Hecke
open Filter Topology EMetric

def zeros (N : ℤ) (k : ℕ) : Set ℂ := {z | z ∈ closedF ∧ anyZero N k z}
def locus (N : ℤ) : Set ℂ := {p | p ∈ closedF ∧ anyTie N p}

/-- For each sufficiently large even k the whole union of zeros has bounded
height. The bound can depend on k. -/
theorem boundedHeight (N : ℤ) (hn : 0 < N) :
    ∀ᶠ k : ℕ in atTop, Even k → ∃ H : ℝ, ∀ z ∈ zeros N k, z.im ≤ H := by
  obtain ⟨p,hp,ht⟩ := generic N hn
  obtain ⟨U,hU,he⟩ := (closedCriterion N hn p hp).2 ht
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  filter_upwards [he, eventually_ge_atTop 4] with k hk hk' heven
  have hfree (A B : ℤ) : ∃ H : ℝ, ∀ z : ℂ, H < z.im → G N A B k z ≠ 0 := by
    obtain ⟨hd,hiff,hb⟩ := G_regular N A B k hk'
    have hper : Function.Periodic (G N A B k) ((N:ℝ):ℂ) := by
      simpa only [Complex.ofReal_intCast] using G_periodic N A B k
    exact cusp_free _ N hn' hper hd (bound_from_strip _ _ hn' hper hb)
      ⟨p,hp.1,fun h => hk heven p (mem_of_mem_nhds hU) ⟨A,B,(hiff p hp.1).mp h⟩⟩
  choose H hH using hfree
  let s := Set.Ico (0:ℤ) N
  have hs : s.Finite := Set.finite_Ico _ _
  have hs' : s.Nonempty := ⟨0,le_rfl,hn⟩
  obtain ⟨ab,_,hmax⟩ := Set.exists_max_image (s ×ˢ s) (fun t => H t.1 t.2)
    (hs.prod hs) (hs'.prod hs')
  have hm (a : ℤ) : a%N ∈ s := ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  refine ⟨H ab.1 ab.2,?_⟩
  rintro z ⟨_,A,B,hz⟩
  rw [residue_reduce] at hz
  apply le_trans _ (hmax (A%N,B%N) ⟨hm A,hm B⟩)
  exact le_of_not_gt fun h => hH _ _ z h hz.G_eq_zero

/-- No Euclidean Hausdorff limit exists, even allowing arbitrary sets as
candidates. We use the extended distance to retain the value infinity. -/
theorem noEuclideanLimit (N : ℤ) (hn : 2 ≤ N) (S : Set ℂ) :
    ¬ Tendsto (fun k : ℕ => hausdorffEdist (zeros N (2*k)) S) atTop (𝓝 0) := by
  intro h
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (h.eventually_lt_const (ENNReal.ofReal_pos.mpr (show (0:ℝ) < 1 from zero_lt_one)))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (boundedHeight N (by omega))
  let j := a+b
  obtain ⟨H,hH⟩ := hb (2*j) (by unfold j; omega) (even_two_mul j)
  obtain ⟨c,hc⟩ := eventually_atTop.mp (escapeAll N hn (H+2))
  let i := a+c
  obtain ⟨z,hz,hgt,hzero⟩ := hc (2*i) (by unfold i; omega) (even_two_mul i)
  obtain ⟨w,hw,hd⟩ := exists_edist_lt_of_hausdorffEdist_lt
    (show z ∈ zeros N (2*i) from ⟨hz,hzero⟩) (ha i (by unfold i; omega))
  have hrev := ha j (by unfold j; omega)
  rw [hausdorffEdist_comm] at hrev
  obtain ⟨v,hv,hd'⟩ := exists_edist_lt_of_hausdorffEdist_lt hw hrev
  have hsmall := (dist_triangle z w v).trans_lt
    (add_lt_add (edist_lt_ofReal.mp hd) (edist_lt_ofReal.mp hd'))
  have hle := Complex.im_le_norm (z-v)
  rw [Complex.sub_im,← dist_eq_norm] at hle
  linarith only [hle,hgt,hsmall,hH v hv]

/-- Chordal Hausdorff convergence to the finite locus with infinity adjoined.
The last clause matches infinity itself to an actual zero. -/
theorem sphericalLimit (N : ℤ) (hn : 2 ≤ N) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Even k →
      (∀ p ∈ locus N, ∃ z ∈ zeros N k, chord z p < ε) ∧
      (∀ z ∈ zeros N k, ∃ p ∈ locus N, chord z p < ε) ∧
      (∃ z ∈ zeros N k, chordInf z < ε) := by
  filter_upwards [spherical N hn (finiteLimit N (by omega)) (escapeAll N hn) ε he]
    with k hk hev
  obtain ⟨h1,h2,z,hz,hi,hzero⟩ := hk hev
  refine ⟨?_,?_,z,⟨hz,hzero⟩,hi⟩
  · rintro p ⟨hp,ht⟩
    obtain ⟨w,hw,hd,hw'⟩ := h1 p hp ht
    exact ⟨w,⟨hw,hw'⟩,hd⟩
  · rintro w ⟨hw,hw'⟩
    obtain ⟨p,hp,hd,ht⟩ := h2 w hw hw'
    exact ⟨p,⟨hp,ht⟩,hd⟩

end Hecke
end

/-! ## LevelOne -/

section
namespace Hecke
open Filter Topology

private theorem absResidue (N m : ℤ) (hm : m ≡ 0 [ZMOD N]) (h : m ≠ 0) :
    (N:ℝ) ≤ |(m:ℝ)| := by
  have hpos : 0 < |m| := abs_pos.mpr h
  have hdiv : N ∣ |m| := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [abs_of_neg hlt, dvd_neg]
      exact Int.modEq_zero_iff_dvd.mp hm
    · rw [abs_of_pos hgt]
      exact Int.modEq_zero_iff_dvd.mp hm
  exact_mod_cast Int.le_of_dvd hpos hdiv

private theorem zeroLabelLower (N : ℤ) (hn : 0 < N) (p : ℂ) (hp : p ∈ closedF)
    (v : Vec) (hv : v ∈ residue N 0 0) (hm : v 0 ≠ 0) :
    (N:ℝ)^2 + (v 0:ℝ)^2 * (‖p‖^2 - 1) ≤ ‖lin v p‖^2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have h₀ := absResidue N _ hv.2.1 hm
  have hbase : (N:ℝ)^2 ≤ (v 0:ℝ)^2 - |(v 0:ℝ)| * |(v 1:ℝ)| + (v 1:ℝ)^2 := by
    by_cases h : v 1 = 0
    · simpa [h] using pow_le_pow_left₀ hn'.le h₀ 2
    have h₁ := absResidue N _ hv.2.2 h
    have hprod := mul_le_mul h₀ h₁ hn'.le (abs_nonneg _)
    have hs := sq_nonneg (|(v 0:ℝ)| - |(v 1:ℝ)|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith only [hprod,hs]
  have hab := mul_le_mul_of_nonneg_left hp.2.1 (abs_nonneg ((v 0:ℝ)*v 1))
  have hlow := neg_le_abs (((v 0:ℝ)*v 1)*p.re)
  rw [abs_mul, abs_mul] at hlow
  rw [abs_mul] at hab
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply,lin,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,add_zero]
  linarith only [hbase,hab,hlow]

private theorem zeroLabelMin (N : ℤ) (hn : 0 < N) (p : ℂ) (hp : p ∈ closedF)
    (v : Vec) (hv : v ∈ residue N 0 0) :
    (N:ℝ) ≤ ‖lin v p‖ ∧ ((1 < ‖p‖ ∧ ‖lin v p‖ ≤ (N:ℝ)) →
      v = ![0,N] ∨ v = -![0,N]) := by
  by_cases hm : v 0 = 0
  · have h : v 1 ≠ 0 := fun he => hv.1 (funext (Fin.forall_fin_two.mpr ⟨hm,he⟩))
    have h₁ := absResidue N _ hv.2.2 h
    have heq : ‖lin v p‖ = |(v 1:ℝ)| := by simp [lin,hm,Complex.norm_intCast]
    rw [heq]
    refine ⟨h₁, fun hh => ?_⟩
    have hab : |v 1| = N := by exact_mod_cast le_antisymm hh.2 h₁
    rcases (abs_eq hn.le).mp hab with e|e
    · exact Or.inl (funext (Fin.forall_fin_two.mpr ⟨hm,e⟩))
    · exact Or.inr (funext (Fin.forall_fin_two.mpr ⟨by simpa using hm,e⟩))
  have hlow := zeroLabelLower N hn p hp v hv hm
  
  have hsq : (0:ℝ) < (v 0:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hm)
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    have hu : 0 ≤ ‖p‖^2 - 1 := by nlinarith [hp.2.2]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hsq.le hu)) hlow
  · rintro ⟨hu,hv'⟩
    have hu' : 0 < ‖p‖^2 - 1 := by nlinarith
    exfalso
    linarith only [hlow,mul_pos hsq hu',pow_le_pow_left₀ (norm_nonneg _) hv' 2]

/-- The contribution of the zero label to the limiting locus is exactly
the unit-circle boundary of the closed fundamental domain. -/
theorem zeroLabelTie (N : ℤ) (hn : 0 < N) (p : ℂ) (hp : p ∈ closedF) :
    Tie (residue N 0 0) p ↔ ‖p‖ = 1 := by
  have h₀ : ![0,N] ∈ residue N 0 0 := by
    refine ⟨fun he => hn.ne' (congrFun he 1),Int.ModEq.refl _,?_⟩
    exact Int.modEq_zero_iff_dvd.mpr (dvd_refl N)
  have h₁ : ![N,0] ∈ residue N 0 0 := by
    refine ⟨fun he => hn.ne' (congrFun he 0),?_,Int.ModEq.refl _⟩
    exact Int.modEq_zero_iff_dvd.mpr (dvd_refl N)
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hlen : ‖lin ![0,N] p‖ = (N:ℝ) := by
    simp [lin,Complex.norm_intCast,abs_of_pos hn']
  constructor
  · rintro ⟨u, hu, v, hv, hne, hneg, heq, hmin⟩
    by_contra he
    have hgt := lt_of_le_of_ne hp.2.2 (Ne.symm he)
    have hule := (hmin _ h₀).trans_eq hlen
    have hvle := heq.symm.le.trans hule
    rcases (zeroLabelMin N hn p hp u hu).2 ⟨hgt,hule⟩ with rfl | rfl <;>
      rcases (zeroLabelMin N hn p hp v hv).2 ⟨hgt,hvle⟩ with rfl | rfl
    · exact hne rfl
    · exact hneg (neg_neg _).symm
    · exact hneg rfl
    · exact hne rfl
  · intro he
    refine ⟨_,h₀,_,h₁,?_,?_,?_,?_⟩
    · exact fun h => hn.ne' ((show (0:ℤ) = N from congrFun h 0).symm)
    · exact fun h => hn.ne' (show N = 0 by simpa using congrFun h 1)
    · simp [lin,Complex.norm_intCast,abs_of_pos hn',he]
    · intro i hi
      rw [hlen]
      exact (zeroLabelMin N hn p hp _ hi).1

open UpperHalfPlane EisensteinSeries

/-- On the high part of the strip, every representative other than
(0,1) has length at least two. -/
private theorem highDenom (v : Vec) (hv : v ∈ rep (residue 1 0 0))
    (hne : v ≠ ![0,1]) (z : ℂ) (hz : 2 ≤ z.im) : 2 ≤ ‖lin v z‖ := by
  rcases hv.2 with hm | ⟨hm,hn⟩
  · have hm' : (1:ℝ) ≤ v 0 := by exact_mod_cast (show 1 ≤ v 0 by omega)
    refine le_trans ?_ (Complex.im_le_norm (lin v z))
    simp only [lin,Complex.add_im,Complex.mul_im,Complex.intCast_im,
      Complex.intCast_re,zero_mul,add_zero]
    exact hz.trans (le_mul_of_one_le_left (by linarith) hm')
  · have hn' : v 1 ≠ 1 := fun he => hne (funext (Fin.forall_fin_two.mpr ⟨hm,he⟩))
    have hn'' : (2:ℝ) ≤ v 1 := by exact_mod_cast (show 2 ≤ v 1 by omega)
    simpa [lin,hm,Complex.norm_intCast] using hn''.trans (le_abs_self (v 1 : ℝ))

/-- The level-one zeros are eventually confined to a bounded part of
the closed domain, uniformly over residue labels and even weights. -/
theorem levelOneBound : ∃ H : ℝ, ∀ᶠ k : ℕ in atTop,
    Even k → ∀ z ∈ closedF, anyZero 1 k z → z.im ≤ H := by
  classical
  let P := residue 1 0 0
  have hP (v : Vec) : v ∈ P ↔ v ≠ 0 := by
    simp [P,residue,Int.modEq_zero_iff_dvd]
  have hs (v : Vec) (hv : v ∈ P) : -v ∈ P := (hP _).mpr (neg_ne_zero.mpr hv.1)
  let u : rep P := ⟨![0,1], (hP _).mpr (fun he => (by decide : (1:ℤ) ≠ 0) (congrFun he 1)),
    Or.inr ⟨rfl,by decide⟩⟩
  let s : Finset (rep P) := {u}
  let T := (↑s : Set (rep P))ᶜ
  let v : T → Vec := fun i => i.val.val
  have hv : Function.Injective v := fun i j h => Subtype.ext (Subtype.ext h)
  let w : ℍ := ⟨⟨1/2,2⟩,by norm_num⟩
  let b := fun i : T => r w ^ (-(4:ℝ)) * ‖v i‖ ^ (-(4:ℝ))
  have hb : Summable b :=
    ((summable_one_div_norm_rpow (show (2 : ℝ) < 4 by norm_num)).comp_injective hv).mul_left _
  let q : ℝ := 1/2
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have hlim : Tendsto (fun k : ℕ => q^(k-4) * ∑' i, b i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').comp
        (tendsto_sub_atTop_nat 4)).mul_const (∑' i, b i))
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 4,hlim.eventually_lt_const zero_lt_one]
    with k hk hlimk hke z hz hzero
  by_contra! hy
  obtain ⟨A,B,hAB⟩ := hzero
  rw [residue_reduce, Int.emod_one, Int.emod_one] at hAB
  have hrep := (sign_zero_iff P (fun _ h => h.1) hs k hke z).mp hAB
  let f := fun i : rep P => (1 / lin i.val z)^k
  let g := fun i : T => (1 / lin (v i) z)^k
  have hmaj (i : T) : ‖g i‖ ≤ q^(k-4) * b i := by
    have hne : v i ≠ ![0,1] := by
      have h : i.val ≠ u := by simpa [T,s] using i.property
      exact fun e => h (Subtype.ext e)
    have hd := highDenom (v i) i.val.property hne z hy.le
    have hl : ‖1 / lin (v i) z‖ ≤ q := by
      rw [norm_div,norm_one]
      exact one_div_le_one_div_of_le (by norm_num) hd
    have hstrip : (⟨z,hz.1⟩ : ℍ) ∈ verticalStrip (1/2) 2 := ⟨hz.2.1,hy.le⟩
    have h := summand_bound_of_mem_verticalStrip (show (0 : ℝ) ≤ 4 by norm_num)
      (v i) (by norm_num : (0:ℝ) < 2) hstrip
    have h4 : ‖1 / lin (v i) z‖^4 ≤ b i := by
      rw [one_div, norm_inv, inv_pow]
      simpa only [b, lin, Real.rpow_neg (norm_nonneg _), Real.rpow_neg (r_pos _).le,
        Real.rpow_ofNat] using h
    unfold g
    rw [norm_pow, show k = k-4+4 from (Nat.sub_add_cancel hk).symm, pow_add,
      Nat.add_sub_cancel]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hl _) h4
      (pow_nonneg (norm_nonneg _) _) (pow_nonneg hq _)
  have hsum : Summable g := (hb.mul_left (q^(k-4))).of_norm_bounded hmaj
  have hsmall : ‖∑' i, g i‖ < 1 :=
    lt_of_le_of_lt (tsum_of_norm_bounded (hb.hasSum.mul_left (q^(k-4))) hmaj) hlimk
  have hu : ∑ i ∈ s, f i = 1 := by simp [s,f,u,lin]
  have he := ((s.hasSum f).add_compl hsum.hasSum).unique hrep
  rw [hu] at he
  rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at hsmall
  exact lt_irrefl _ hsmall

end Hecke
end

/-! ## OneLimit -/

section
namespace Hecke
open Filter Topology EMetric Metric

theorem oneLocus (p : ℂ) (hp : p ∈ closedF) : anyTie 1 p ↔ ‖p‖ = 1 := by
  constructor
  · rintro ⟨A,B,h⟩
    rw [residue_reduce, Int.emod_one, Int.emod_one] at h
    exact (zeroLabelTie 1 zero_lt_one p hp).mp h
  · exact fun h => ⟨0,0,(zeroLabelTie 1 zero_lt_one p hp).mpr h⟩

/-- At level one usual Euclidean Hausdorff convergence holds. -/
theorem levelOneLimit :
    Tendsto (fun n : ℕ => hausdorffEdist (zeros 1 (2*n)) {p ∈ closedF | ‖p‖ = 1})
      atTop (𝓝 0) := by
  obtain ⟨H,hH⟩ := levelOneBound
  let K := Metric.closedBall (0:ℂ) (|H|+2) ∩ closedF
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right closedF_isClosed
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  obtain ⟨r,_,hr,hre⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have h := finiteLimit 1 zero_lt_one K hc Set.inter_subset_right r (ENNReal.ofReal_pos.mp hr)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hH.and h)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨hbd,hclose⟩ := hk (2*n) (by omega)
  obtain ⟨ht,hz⟩ := hclose (even_two_mul n)
  apply le_trans _ hre.le
  apply hausdorffEdist_le_of_mem_edist
  · rintro z ⟨hF,hZ⟩
    have hbound : z.im ≤ H := hbd (even_two_mul n) z hF hZ
    have hm : z ∈ K := by
      refine ⟨?_,hF⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hb := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hF.1] at hb
      linarith only [hb,hF.2.1,hbound,le_abs_self H]
    obtain ⟨p,hp,hd,htie⟩ := hz z hm hZ
    exact ⟨p,⟨hp,(oneLocus p hp).mp htie⟩,(edist_lt_ofReal.mpr hd).le⟩
  · rintro p ⟨hF,hp⟩
    have hm : p ∈ K := by
      refine ⟨?_,hF⟩
      rw [Metric.mem_closedBall, dist_zero_right,hp]
      linarith [abs_nonneg H]
    obtain ⟨z,hz',hd,heq⟩ := ht p hm ((oneLocus p hF).mpr hp)
    exact ⟨z,⟨hz',heq⟩,(edist_lt_ofReal.mpr (by rw [dist_comm];exact hd)).le⟩

end Hecke
end

/-! ## Small -/

section
namespace Hecke

private def qsmall (x u m n : ℝ) := m^2*u + 2*m*n*x + n^2

/-- Moving to the adjacent row, with an optional horizontal correction,
strictly shortens any row outside the centered range at levels 3 and 5. -/
private theorem rowCut (N m n : ℤ) (hN : N = 3 ∨ N = 5) (x u : ℝ) (hx : |x| < 1/2)
    (hu : 1 < u)
    (h : ∀ j : ℤ, qsmall x u m n ≤ qsmall x u (m-N:ℤ) (n+N*j:ℤ)) :
    2*m < N := by
  by_contra! hm
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hrow : 1 ≤ 2*(m:ℝ) - N := by exact_mod_cast (show 1 ≤ 2*m-N by omega)
  have hlarge : 1 < (2*(m:ℝ)-N)*u := hu.trans_le (le_mul_of_one_le_left (by linarith) hrow)
  have ⟨hl,hr⟩ := abs_lt.mp hx
  have h' := h 0
  simp only [mul_zero, add_zero, Int.cast_sub, qsmall] at h'
  have hcontr : (2*(m:ℝ)-N)*u + 2*n*x ≤ 0 := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [h']
  have hn : 2 ≤ n ∨ n ≤ -2 := by
    by_contra! hn
    have hh : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases hh with rfl|rfl|rfl <;> norm_num at hcontr <;> linarith
  have h1 : 0 < (2*(m:ℝ)-N)*(u-1) := mul_pos (by linarith) (sub_pos.mpr hu)
  rcases hn with hn|hn
  · have hmn : 0 ≤ (m:ℝ)+n-N := by exact_mod_cast (show 0 ≤ m+n-N by omega)
    have h2 := mul_nonneg hmn (show 0 ≤ 1+x by linarith)
    have h3 := h (-1)
    simp only [mul_neg_one, Int.cast_sub, Int.cast_add, Int.cast_neg, qsmall] at h3
    have h4 := mul_pos hpos (add_pos_of_pos_of_nonneg h1 (mul_nonneg zero_le_two h2))
    linarith only [h3,h4]
  · have hmn : 0 ≤ (m:ℝ)-n-N := by exact_mod_cast (show 0 ≤ m-n-N by omega)
    have h2 := mul_nonneg hmn (show 0 ≤ 1-x by linarith)
    have h3 := h 1
    simp only [mul_one, Int.cast_sub, Int.cast_add, qsmall] at h3
    have h4 := mul_pos hpos (add_pos_of_pos_of_nonneg h1 (mul_nonneg zero_le_two h2))
    linarith only [h3,h4]

private lemma qsmall_eq (p : ℂ) (m n : ℤ) :
    ‖(m:ℂ)*p+n‖^2 = qsmall p.re (Complex.normSq p) m n := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,qsmall]
  ring

private theorem centeredRow (N m n : ℤ) (hN : N = 3 ∨ N = 5) (p : ℂ)
    (hx : |p.re| < 1/2) (hu : 1 < Complex.normSq p)
    (h : ∀ i j : ℤ,
      ‖(m:ℂ)*p+n‖ ≤ ‖((m+N*i:ℤ):ℂ)*p+((n+N*j:ℤ):ℂ)‖) :
    -N < 2*m ∧ 2*m < N := by
  have hq (i j : ℤ) := pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  simp only [qsmall_eq] at hq
  have hrow : 2*m < N := by
    apply rowCut N m n hN p.re (Complex.normSq p) hx hu
    intro j
    simpa only [mul_neg_one, sub_eq_add_neg] using hq (-1) j
  have hrow' : 2*(-m) < N := by
    apply rowCut N (-m) (-n) hN p.re (Complex.normSq p) hx hu
    intro j
    have hq' := hq 1 (-j)
    simp only [mul_one, qsmall, Int.cast_sub, Int.cast_neg, Int.cast_add, Int.cast_mul] at hq' ⊢
    linarith only [hq']
  omega

private theorem rowTie (N B m n j : ℤ) (hN : N = 3 ∨ N = 5)
    (hm : -N < 2*m ∧ 2*m < N) (hn : n = B ∨ n = B-N) (hj : j = B ∨ j = B-N)
    (hne : n ≠ j) (p : ℂ) (hx : |p.re| < 1/2)
    (he : ‖(m:ℂ)*p+n‖ = ‖(m:ℂ)*p+j‖) :
    N = 5 ∧ |p.re| = 1/4 := by
  have h := congrArg (fun r : ℝ => r^2) he
  simp only [qsmall_eq, qsmall] at h
  have hd : (n:ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hprod : ((n:ℝ)-j)*(2*m*p.re + ((n+j:ℤ):ℝ)) = 0 := by
    rw [Int.cast_add]
    linarith only [h]
  have hab : |((n+j:ℤ):ℝ)| = 2 * |(m:ℝ)| * |p.re| := by
    have hz := (mul_eq_zero.mp hprod).resolve_left hd
    rw [eq_neg_of_add_eq_zero_right hz, abs_neg, abs_mul, abs_mul, abs_of_pos zero_lt_two]
  have am : |m| = m ∨ |m| = -m := abs_choice _
  have anj : |n+j| = n+j ∨ |n+j| = -(n+j) := abs_choice _
  have hmb : |(m:ℝ)| ≤ 2 := by
    exact_mod_cast (show |m| ≤ 2 by omega)
  have hnj : |n+j| < 2 := by
    have hnj' : |((n+j:ℤ):ℝ)| < 2 := by
      rw [hab]
      have hp := mul_le_mul_of_nonneg_right hmb (abs_nonneg p.re)
      linarith only [hp,hx]
    exact_mod_cast hnj'
  have anj0 := abs_nonneg (n+j)
  have hnj' : |((n+j:ℤ):ℝ)| = 1 := by exact_mod_cast (show |n+j| = 1 by omega)
  have hm' : 1 < |m| := by
    by_contra! hm1
    have hm1' : |(m:ℝ)| ≤ 1 := by exact_mod_cast hm1
    linarith only [hab,hnj',hx,mul_le_mul_of_nonneg_right hm1' (abs_nonneg p.re)]
  have hm2 : |(m:ℝ)| = 2 := by exact_mod_cast (show |m| = 2 by omega)
  rw [hm2] at hab
  exact ⟨by omega, by linarith only [hab,hnj']⟩

theorem smallNonzero (N A B : ℤ) (hn : N = 3 ∨ N = 5)
    (ha : 0 ≤ A) (ha' : A < N) (hb : 0 ≤ B) (hb' : B < N) (hne : A ≠ 0 ∨ B ≠ 0)
    (p : ℂ) (hp : p ∈ closedF) (ht : Tie (residue N A B) p) :
    ‖p‖ = 1 ∨ |p.re| = 1/2 ∨ (N = 5 ∧ |p.re| = 1/4) := by
  rcases hp.2.2.eq_or_lt with he|hu
  · exact Or.inl he.symm
  rcases hp.2.1.eq_or_lt with he|hx
  · exact Or.inr (Or.inl he)
  right; right
  have hu' : 1 < Complex.normSq p := by
    rw [← Complex.sq_norm]
    nlinarith only [hu]
  have nz (i j : ℤ) (hi : i ≡ A [ZMOD N]) (hj : j ≡ B [ZMOD N]) :
      ![i,j] ≠ (0 : Vec) := by
    intro h
    have e : i = 0 := congrFun h 0
    have e' : j = 0 := congrFun h 1
    rw [Int.modEq_iff_dvd,e,sub_zero] at hi
    rw [Int.modEq_iff_dvd,e',sub_zero] at hj
    rcases hne with hA|hB
    · exact ha'.not_ge (Int.le_of_dvd (by omega) hi)
    · exact hb'.not_ge (Int.le_of_dvd (by omega) hj)
  have cand (u : Vec) (huv : u ∈ residue N A B)
      (hm : ∀ i ∈ residue N A B, ‖lin u p‖ ≤ ‖lin i p‖) :
      (-N < 2*u 0 ∧ 2*u 0 < N) ∧ (u 0 = A ∨ u 0 = A-N) ∧ (u 1 = B ∨ u 1 = B-N) := by
    have hm' (i j : ℤ) (hi : i ≡ A [ZMOD N]) (hj : j ≡ B [ZMOD N]) :
        ‖(u 0:ℂ)*p+(u 1:ℂ)‖ ≤ ‖(i:ℂ)*p+j‖ :=
      hm ![i,j] ⟨nz i j hi hj, hi, hj⟩
    refine ⟨centeredRow N (u 0) (u 1) hn p hx hu' ?_,
      four N A B ha ha' hb hb' hne p hx.le hu'.le _ _ huv.2.1 huv.2.2
        (fun i j hi hj _ => hm' i j hi hj)⟩
    have shift (i a t : ℤ) (h : i ≡ a [ZMOD N]) : i+N*t ≡ a [ZMOD N] := by
      apply Int.ModEq.trans _ h
      rw [Int.modEq_iff_dvd,show i-(i+N*t) = -(N*t) by ring]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    exact fun i j => hm' _ _ (shift _ _ i huv.2.1) (shift _ _ j huv.2.2)
  obtain ⟨u,huv,v,hvu,hne',_,he,hm⟩ := ht
  obtain ⟨hrow,hum,hun⟩ := cand u huv hm
  obtain ⟨hrow',hvm,hvn⟩ := cand v hvu (by rw [← he]; exact hm)
  have hm0 : u 0 = v 0 := by omega
  have hn0 : u 1 ≠ v 1 := fun e => hne' (funext (Fin.forall_fin_two.mpr ⟨hm0,e⟩))
  apply rowTie N B (u 0) (u 1) (v 1) hn hrow hun hvn hn0 p hx
  unfold lin at he
  rw [← hm0] at he
  exact he

/-- Neither odd level below seven contributes a new arc or vertical line
outside the proposed list of limiting positions. -/
theorem small (N : ℤ) (hn : N = 3 ∨ N = 5) (p : ℂ) (hp : p ∈ closedF) (ht : anyTie N p) :
    ‖p‖ = 1 ∨ |p.re| = 1/2 ∨ (N = 5 ∧ |p.re| = 1/4) := by
  obtain ⟨A,B,ht⟩ := ht
  rw [residue_reduce] at ht
  have hN : 0 < N := by omega
  by_cases h : A%N ≠ 0 ∨ B%N ≠ 0
  · exact smallNonzero N _ _ hn (Int.emod_nonneg _ hN.ne') (Int.emod_lt_of_pos _ hN)
      (Int.emod_nonneg _ hN.ne') (Int.emod_lt_of_pos _ hN) h p hp ht
  push_neg at h
  rw [h.1,h.2] at ht
  exact Or.inl ((zeroLabelTie N hN p hp).mp ht)

end Hecke
end

/-! ## Vertical -/

section
namespace Hecke

private theorem verticalCases (N b m n : ℤ) (hN : 5 ≤ N)
    (hm : m ≡ 2 [ZMOD N]) (hn : n ≡ b [ZMOD N])
    (h0 : (m,n) ≠ (2,b)) (h1 : (m,n) ≠ (2,b-N)) :
    (m = 2 ∧ (b < n ∨ n < b-N)) ∨ (3 ≤ m ∨ m ≤ -3) := by
  by_cases h : m = 2
  · left
    refine ⟨h, ?_⟩
    have hne : n ≠ b := fun e => h0 (Prod.ext h e)
    have hne' : n ≠ b-N := fun e => h1 (Prod.ext h e)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Int.le_of_dvd (sub_pos.mpr hlt) hn.dvd
      omega
    · exact Or.inl hgt
  · right
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have := Int.le_of_dvd (sub_pos.mpr hlt) hm.dvd
      omega
    · omega

private theorem verticalComparison (N b x y m n : ℝ) (hN : 5 ≤ N)
    (hy : N < y) (hx : 2*x+b = N/2)
    (hcases : (m = 2 ∧ (b < n ∨ n < b-N)) ∨ (3 ≤ m ∨ m ≤ -3)) :
    (2*x+b)^2 + (2*y)^2 < (m*x+n)^2 + (m*y)^2 := by
  rcases hcases with ⟨rfl, hn⟩ | hm
  · rcases hn with h | h
    · linarith only [mul_pos (show 0 < n-b by linarith) (show 0 < 4*x+n+b by linarith)]
    · linarith only [mul_pos (show 0 < b-n by linarith) (show 0 < -(4*x+n+b) by linarith)]
  · have hm2 : 9 ≤ m^2 := by rcases hm with h | h <;> nlinarith
    have hy2 : (N/2)^2 < y^2 := by nlinarith
    rw [hx]
    linarith only [hy2, sq_nonneg y, sq_nonneg (m*x+n),
      mul_le_mul_of_nonneg_right hm2 (sq_nonneg y)]

/-- High on a vertical ray, the two adjacent translates in row 2
strictly dominate every other term of the congruence class. -/
theorem verticalGap (N : ℕ) (hN : 5 ≤ N) (p : ℂ) (hy : (N:ℝ) < p.im)
    (hx : 2 * p.re + (N / 2 : ℕ) = (N:ℝ) / 2) (m n : ℤ)
    (hm : m ≡ 2 [ZMOD (N:ℤ)]) (hn : n ≡ ((N / 2 : ℕ):ℤ) [ZMOD (N:ℤ)])
    (h0 : (m,n) ≠ (2, ((N / 2 : ℕ):ℤ)))
    (h1 : (m,n) ≠ (2, ((N / 2 : ℕ):ℤ)-(N:ℤ))) :
    ‖2*p + ((N / 2 : ℕ):ℂ)‖ < ‖(m:ℂ)*p + (n:ℂ)‖ := by
  have hc := verticalCases N (N/2 : ℕ) m n (by exact_mod_cast hN) hm hn h0 h1
  have hs := verticalComparison N (N/2 : ℕ) p.re p.im m n (by exact_mod_cast hN)
    hy hx (by
      have aux (b : ℤ) (hc : (m = 2 ∧ (b < n ∨ n < b-(N:ℤ))) ∨ (3 ≤ m ∨ m ≤ -3)) :
          ((m:ℝ) = 2 ∧ ((b:ℝ) < n ∨ (n:ℝ) < (b:ℝ)-N)) ∨ (3 ≤ (m:ℝ) ∨ (m:ℝ) ≤ -3) := by
        exact_mod_cast hc
      simpa only [Int.cast_natCast] using aux _ hc)
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm]
  simpa [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] using hs

/-- The two adjacent translates have equal length along the vertical ray. -/
theorem verticalEq (N : ℕ) (p : ℂ) (hx : 2 * p.re + (N / 2 : ℕ) = (N:ℝ) / 2) :
    ‖2*p + ((N/2:ℕ) : ℂ)‖ = ‖2*p + (((N/2:ℕ) : ℂ) - (N:ℂ))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  linarith only [congrArg (fun r => (N:ℝ)*r) hx]

end Hecke
end

/-! ## Cusp -/

section
namespace Hecke
open Filter Topology

/-- For N ≥ 5 the entire ray with real part 0 (even N) or 1/4 (odd N),
above height N, consists of accumulation points. -/
theorem verticalAcc (N : ℕ) (hN : 5 ≤ N) (p : ℂ) (hy : (N:ℝ) < p.im)
    (hx : 2 * p.re + (N / 2 : ℕ) = (N:ℝ) / 2) :
    p ∈ interiorF ∧ Acc (residue N 2 (↑(N/2 : ℕ))) p := by
  have hn : (5:ℝ) ≤ N := by exact_mod_cast hN
  have hlo : (2:ℝ) * (N/2 : ℕ) ≤ N := by exact_mod_cast (by omega : 2 * (N/2) ≤ N)
  have hhi : (N:ℝ) < 2 * (N/2 : ℕ) + 2 := by exact_mod_cast (by omega : N < 2 * (N/2) + 2)
  have hp : p ∈ interiorF :=
    ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩,
     lt_of_lt_of_le (by linarith) (Complex.im_le_norm p)⟩
  refine ⟨hp, twoResidue N 2 (↑(N/2 : ℕ)) 2 (↑(N/2 : ℕ) - (N:ℤ)) p hp
    (by simp) (by simp) (by rfl) ?_ ?_ ?_ ?_⟩
  · rw [Int.modEq_iff_dvd]
    ring_nf
    exact dvd_refl _
  · omega
  · simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_ofNat] using verticalEq N p hx
  · intro m n hm hn' h0 h1
    simpa only [Int.cast_natCast, Int.cast_ofNat] using verticalGap N hN p hy hx m n hm hn' h0 h1

/-- In particular, the set of finite limiting positions is unbounded. -/
theorem unboundedAcc (N : ℕ) (hN : 5 ≤ N) (H : ℝ) :
    ∃ p ∈ interiorF, H < p.im ∧ Acc (residue N 2 (↑(N/2 : ℕ))) p := by
  let p : ℂ := ⟨((N:ℝ) / 2 - (N/2 : ℕ)) / 2, max H (N:ℝ) + 1⟩
  have hy : (N:ℝ) < p.im := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hx : 2 * p.re + (N / 2 : ℕ) = (N:ℝ) / 2 := by dsimp [p]; ring
  obtain ⟨hp, hacc⟩ := verticalAcc N hN p hy hx
  exact ⟨p, hp, lt_of_le_of_lt (le_max_left _ _) (lt_add_one _), hacc⟩

/-- At every sufficiently large weight there is a genuine zero above any
prescribed height, for the same fixed residue class. -/
theorem escape (N : ℕ) (hN : 5 ≤ N) (H : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ z ∈ interiorF, H < z.im ∧
      IsZero (residue N 2 (↑(N/2 : ℕ))) k z ∧ G N 2 (↑(N/2 : ℕ)) k z = 0 := by
  obtain ⟨p, _, hH, C, _, hacc⟩ := unboundedAcc N hN H
  have hlim : Tendsto (fun k : ℕ => C / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hacc, hlim.eventually_lt_const (sub_pos.mpr hH)] with k hk hsmall
  obtain ⟨z, hz, hdist, hzero⟩ := hk
  refine ⟨z, hz, ?_, hzero, hzero.G_eq_zero⟩
  have h := Complex.im_le_norm (p-z)
  rw [Complex.sub_im, norm_sub_rev] at h
  linarith only [h, hdist, hsmall]

end Hecke
end

/-! ## First -/

section
namespace Hecke
open Filter Topology

/-- The proposed support for odd N in §9(vi), with both signs included. -/
def proposed (N : ℕ) (p : ℂ) : Prop :=
  ‖p‖ = 1 ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ (N-1)/2 ∧ |p.re| = 1 / (2 * (j:ℝ))

/-- In the closed fundamental region, the proposed finite support fails
precisely for odd levels at least seven. The predicate here speaks directly
about actual zeros for all sufficiently large even weights. -/
theorem counterexample_iff (N : ℕ) (ho : Odd N) :
    (∃ p ∈ closedF, ¬ proposed N p ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, Even k →
        ∃ z ∈ closedF, dist z p < ε ∧ anyZero N k z) ↔ 7 ≤ N := by
  constructor
  · rintro ⟨p,hp,hout,hlim⟩
    by_contra hN
    obtain ⟨n,hn⟩ := ho
    have hpos : 0 < (N:ℤ) := by omega
    have ht := (limit_iff N hpos p hp).mpr hlim
    apply hout
    by_cases he : N = 1
    · rw [he, Nat.cast_one] at ht
      exact Or.inl ((oneLocus p hp).mp ht)
    rcases small N (by omega) p hp ht with h|h|⟨h5,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨1,le_rfl,by omega,by norm_num [h]⟩
    · exact Or.inr ⟨2,by decide,by omega,by norm_num [h]⟩
  · intro hN
    let p : ℂ := (2 + 6 * Complex.I)/5
    obtain ⟨hp,hx,hx',hc⟩ := arcPoint
    obtain ⟨hr,hout⟩ := arcOutside
    have hf : p ∈ closedF := ⟨hp,abs_le.mpr ⟨by linarith only [hx], hx'.le⟩,hr.le⟩
    refine ⟨p,hf,?_,?_⟩
    · rintro (h|⟨j,hj,_,h⟩)
      · exact hr.ne' h
      · rw [abs_of_pos (show 0 < p.re by linarith only [hx])] at h
        exact (hout j hj).1 h
    · intro ε he
      obtain ⟨C,_,ha⟩ := oddArc N ho hN p hp hx hx' hc
      have hd : Tendsto (fun k : ℕ => C / (k:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      filter_upwards [ha,hd.eventually_lt_const he] with k hk hd' _
      obtain ⟨z,hz,hclose,hzero,_⟩ := hk
      exact ⟨z,⟨hz.1,hz.2.1.le,hz.2.2.le⟩,by rw [dist_eq_norm]; exact hclose.trans_lt hd',
        _,_,hzero⟩

end Hecke
end

#print axioms Hecke.counterexample_iff
#print axioms Hecke.levelSeven
#print axioms Hecke.oddArc
#print axioms Hecke.small
#print axioms Hecke.four
#print axioms Hecke.zeroLabelTie
#print axioms Hecke.twoShortest
#print axioms Hecke.G_regular
#print axioms Hecke.classCriterion
#print axioms Hecke.closedCriterion
#print axioms Hecke.limit_iff
#print axioms Hecke.finiteLimit
#print axioms Hecke.levelOneLimit
#print axioms Hecke.boundedHeight
#print axioms Hecke.escapeAll
#print axioms Hecke.noEuclideanLimit
#print axioms Hecke.sphericalLimit
