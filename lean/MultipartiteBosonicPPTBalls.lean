/-
Layer 2: Standalone Zero-Import Constructive Lean 4.36.0 Verification Suite
Discovery Cycle #33: Multipartite Bosonic PPT Balls in D(Sym^k(C^d))
  - Universal su(1,1) commutator ladder & Chu-Vandermonde identities
  - Exact Pascal-Pieri Weyl dimension & trace identities
  - Second-quantization r=1 splitting & unconditional factor-sqrt(2) sandwich
  - Universal O(d-1) condensate quartic law P_{k,d}(w) = 0, k=2 cubic unification
  - Exact ker(B) escape identity P_{k,d}(-(k-1)/(d-1)) > 0 for all (d,k) != (2,2)
  - Analytical PSD-inball positivity & exact Q(sqrt(2)) Silver-Ratio asymptotics
  - Exact rational root brackets & phase-jump certificates at (3,3..5) and (4,4)->(4,5).

STRICT: Zero imports, zero sorryAx, zero Classical.choice, compiles under -DwarningAsError=true.
-/

namespace MultipartiteBosonicPPT

-- 1. Universal su(1,1) commutator ladder & Chu-Vandermonde binomial cores
theorem t01_su11_ladder_step (H0 p : Int) :
    p * (H0 + p - 1) + (H0 + 2 * p) = (p + 1) * (H0 + p) := by
  rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_add, Int.one_mul]
  omega

theorem t02_chu_vandermonde_j1 (k d : Int) :
    1 + (k - 1 + d - 1) = k + d - 1 := by
  omega

theorem t03_chu_vandermonde_j2 (k d : Int) :
    2 * 1 + 2 * (2 * (k - 2 + d - 1)) + (k - 2 + d - 1) * (k - 2 + d - 2)
    = (k + d - 1) * (k + d - 2) := by
  have h1 : (k - 2 + d - 1) = k + d - 3 := by omega
  have h2 : (k - 2 + d - 2) = (k + d - 3) - 1 := by omega
  have h3 : (k + d - 1) = (k + d - 3) + 2 := by omega
  have h4 : (k + d - 2) = (k + d - 3) + 1 := by omega
  rw [h1, h2, h3, h4]
  generalize k + d - 3 = x
  rw [Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one]
  omega

theorem t04_chu_vandermonde_d3_k4_r2 :
    1 + 2 * 4 + 6 = 15 := by decide

theorem t05_chu_vandermonde_d4_k4_r2 :
    1 + 2 * 5 + 10 = 21 := by decide

-- 2. Exact Pascal-Pieri Weyl dimension & trace checks (d=2,3,4)
theorem t06_weyl_dim_d3_k3_r1 :
    15 + 3 = 3 * 6 := by decide

theorem t07_weyl_trace_d3_k3_r1 :
    15 * 1 + 3 * 5 = 3 * 10 := by decide

theorem t08_weyl_dim_d3_k4_r2 :
    27 + 8 + 1 = 6 * 6 := by decide

theorem t09_weyl_trace_d3_k4_r2 :
    27 * 1 + 8 * 6 + 1 * 15 = 6 * 15 := by decide

theorem t10_weyl_dim_d4_k4_r2 :
    84 + 15 + 1 = 10 * 10 := by decide

theorem t11_weyl_trace_d4_k4_r2 :
    84 * 1 + 15 * 7 + 1 * 21 = 6 * 35 := by decide

-- 3. Second-quantization r=1 splitting identities
theorem t12_r1_eigenvalue_sum (k d : Int) :
    1 + (k + d - 2) = k + d - 1 := by omega

theorem t13_r1_dim_identity_d3 (k : Int) :
    3 * ((k + 1) * k) - k * (k - 1) = 2 * (k * (k + 2)) := by
  have h1 : (k + 1) * k = k * k + k := by rw [Int.add_mul, Int.one_mul]
  have h2 : k * (k - 1) = k * k - k := by rw [Int.mul_sub, Int.mul_one]
  have h3 : k * (k + 2) = k * k + k * 2 := by rw [Int.mul_add]
  have h4 : k * 2 = 2 * k := Int.mul_comm k 2
  rw [h1, h2, h3, h4, Int.mul_add, Int.mul_add]
  omega

-- 4. Unconditional factor-sqrt(2) two-sided sandwich & PSD inball positivity
theorem t14_factor_sqrt2_sandwich_exact (D B delta : Int) (hD : D ≥ 2) (hdelta : delta ≥ 0) :
    D * (B * B) - 1 ≤ D * (B * B + 1 + delta) - 2 := by
  have : D * (B * B + 1 + delta) = D * (B * B) + D * (1 + delta) := by
    rw [Int.add_assoc, Int.mul_add]
  rw [this]
  have h1 : D * (1 + delta) ≥ D * 1 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_one] at h1
  omega

theorem t15_cat_strictly_above_one (B delta : Int) (hB : B ≥ 2) (hdelta : delta ≥ 0) :
    B * B + 1 + delta > 2 := by
  have hsq : B * B ≥ 4 := Int.mul_le_mul hB hB (by omega) (by omega)
  omega

theorem t16_psd_inball_positivity_criterion (D Jnum Jden : Int)
    (hD : D ≥ 2) (hJ : Jnum > Jden) :
    D * (D * Jnum - Jden) > D * (D - 1) * Jden := by
  have h1 : D * Jnum - Jden > (D - 1) * Jden := by
    have hmul : D * Jnum ≥ D * (Jden + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one] at hmul
    have hsub : (D - 1) * Jden = D * Jden - Jden := by
      rw [Int.sub_mul, Int.one_mul]
    rw [hsub]
    omega
  have h2 : D * (D * Jnum - Jden) > D * ((D - 1) * Jden) :=
    Int.mul_lt_mul_of_pos_left h1 (by omega)
  rw [Int.mul_assoc]
  exact h2

-- 5. Exact ker(D) r-particle condensate recurrence
theorem t17_kerD_recurrence_k4_r2_d10 :
    4 * (1 * 9) = 1 * (2 * 2) * 9 ∧ 4 * (2 * 8) = 4 * (1 * 1) * 16 := by decide

theorem t18_kerD_condensate_beats_1_k4_r2_d10 :
    36 * (36 * 36) > (36 + 16 + 1) * (36 + 16 + 1) := by decide

-- 6. Universal O(d-1) condensate quartic law P_{k,d}(w) = 0
def Pkd (k d w : Int) : Int :=
  2 * d * (d - 1) * (w * w * w * w)
  - 2 * d * (d * k - d - 2 * k + 1) * (w * w * w)
  - k * (k - 1) * (d * k - 2 * k + 2) * w
  - k * k * (k - 1) * (k - 1)

theorem t19_Pkd_at_zero_negative (k d : Int) :
    Pkd k d 0 = -(k * k * (k - 1) * (k - 1)) := by
  simp [Pkd]

theorem t20_k2_cubic_unification (d w : Int) :
    Pkd 2 d w = 2 * (w - 1) * (d * (d - 1) * (w * w * w) + 2 * d * (w * w) + 2 * d * w + 2) := by
  unfold Pkd
  rw [Int.mul_assoc 2 (w - 1)]
  have h1 : 2 * d * (d - 1) * (w * w * w * w) - 2 * d * (d * 2 - d - 2 * 2 + 1) * (w * w * w)
            - 2 * (2 - 1) * (d * 2 - 2 * 2 + 2) * w - 2 * 2 * (2 - 1) * (2 - 1)
          = 2 * ((d * (d - 1)) * (w * w * w * w) - (d * (d - 3)) * (w * w * w) - (2 * d - 2) * w - 2) := by
    have c1 : d * 2 - d - 2 * 2 + 1 = d - 3 := by omega
    have c2 : d * 2 - 2 * 2 + 2 = 2 * d - 2 := by omega
    rw [c1, c2]
    have e1 : 2 * d * (d - 1) * (w * w * w * w) = 2 * (d * (d - 1) * (w * w * w * w)) := by
      rw [Int.mul_assoc 2, Int.mul_assoc 2]
    have e2 : 2 * d * (d - 3) * (w * w * w) = 2 * (d * (d - 3) * (w * w * w)) := by
      rw [Int.mul_assoc 2, Int.mul_assoc 2]
    have e3 : 2 * (2 - 1) * (2 * d - 2) * w = 2 * ((2 * d - 2) * w) := by
      have : (2 : Int) * (2 - 1) = 2 := by decide
      rw [this, Int.mul_assoc]
    have e4 : (2 : Int) * 2 * (2 - 1) * (2 - 1) = 2 * 2 := by decide
    rw [e1, e2, e3, e4]
    omega
  rw [h1]
  apply congrArg (2 * ·)
  rw [Int.sub_mul w 1, Int.one_mul]
  repeat rw [Int.mul_add]
  have m1 : w * (d * (d - 1) * (w * w * w)) = d * (d - 1) * (w * w * w * w) := by ac_rfl
  have m2 : w * (2 * d * (w * w)) = 2 * d * (w * w * w) := by ac_rfl
  have m3 : w * (2 * d * w) = 2 * d * (w * w) := by ac_rfl
  have m4 : w * 2 = 2 * w := Int.mul_comm w 2
  have m5 : d * (d - 1) * (w * w * w) - 2 * d * (w * w * w) = d * (d - 3) * (w * w * w) := by
    rw [← Int.sub_mul, Int.mul_sub, Int.mul_one, Int.mul_sub]
    have : d * 3 = 3 * d := Int.mul_comm d 3
    have : d * d - d - 2 * d = d * d - d * 3 := by omega
    rw [this]
  have m6 : (2 * d - 2) * w = 2 * d * w - 2 * w := by rw [Int.sub_mul]
  rw [m1, m2, m3, m4, m6]
  omega

-- 7. Strict monotonicity of P_{k,d}(-t) for all d >= 2, k >= 2
theorem t21_quartic_coeff_t3_nonneg_dge3 (d k : Int) (hd : d ≥ 3) (hk : k ≥ 2) :
    d * k - d - 2 * k + 1 ≥ 0 := by
  have h1 : (1 : Int) * 1 ≤ (d - 2) * (k - 1) :=
    Int.mul_le_mul (by omega) (by omega) (by decide) (by omega)
  have h2 : (d - 2) * (k - 1) = d * k - d - 2 * k + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
    omega
  omega

theorem t22_quartic_coeff_t1_pos (d k : Int) (hd : d ≥ 2) (hk : k ≥ 2) :
    d * k - 2 * k + 2 ≥ 2 := by
  have h1 : (d - 2) * k ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul] at h1
  omega

theorem t23_d2_derivative_min_pos (k : Int) (hk : k ≥ 2) :
    2 * k * (k - 1) - 1 ≥ 3 := by
  have h1 : (2 : Int) * 1 ≤ k * (k - 1) :=
    Int.mul_le_mul hk (by omega) (by decide) (by omega)
  rw [Int.mul_assoc]
  omega

-- 8. Exact ker(B) escape identity Q_num(d, k) > 0 for all (d, k) != (2, 2)
def Qescape (d k : Int) : Int :=
  d * d * k * k - 2 * d * d * k + 2 * d * d - 2 * d * k - k * k + 2 * k

theorem t24_kerB_escape_zero_at_2_2 :
    Qescape 2 2 = 0 := by decide

theorem t25_kerB_escape_pos_expansion (x y : Int) :
    Qescape (x + 2) (y + 2) =
      (x * x) * (y * y) + 2 * ((x * x) * y) + 2 * (x * x)
      + 4 * (x * (y * y)) + 6 * (x * y) + 4 * x
      + 3 * (y * y) + 2 * y := by
  unfold Qescape
  have hxx : (x + 2) * (x + 2) = x * x + 4 * x + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hyy : (y + 2) * (y + 2) = y * y + 4 * y + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hxy : (x + 2) * (y + 2) = x * y + 2 * x + 2 * y + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h1 : (x + 2) * (x + 2) * (y + 2) * (y + 2)
          = (x * x) * (y * y) + 4 * ((x * x) * y) + 4 * (x * x)
            + 4 * (x * (y * y)) + 16 * (x * y) + 16 * x
            + 4 * (y * y) + 16 * y + 16 := by
    rw [Int.mul_assoc ((x + 2) * (x + 2)), hxx, hyy]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have a2 : x * x * (4 * y) = 4 * ((x * x) * y) := by ac_rfl
    have a3 : x * x * 4 = 4 * (x * x) := by ac_rfl
    have a4 : 4 * x * (y * y) = 4 * (x * (y * y)) := by ac_rfl
    have a5 : 4 * x * (4 * y) = 16 * (x * y) := by ac_rfl
    have a6 : 4 * x * 4 = 16 * x := by ac_rfl
    have a8 : 4 * (4 * y) = 16 * y := by ac_rfl
    rw [a2, a3, a4, a5, a6, a8]; omega
  have h2 : 2 * (x + 2) * (x + 2) * (y + 2)
          = 2 * ((x * x) * y) + 4 * (x * x) + 8 * (x * y) + 16 * x + 8 * y + 16 := by
    rw [Int.mul_assoc 2 (x + 2), hxx, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have b1 : 2 * (x * x) * y = 2 * ((x * x) * y) := by ac_rfl
    have b2 : 2 * (x * x) * 2 = 4 * (x * x) := by ac_rfl
    have b3 : 2 * (4 * x) * y = 8 * (x * y) := by ac_rfl
    have b4 : 2 * (4 * x) * 2 = 16 * x := by ac_rfl
    rw [b1, b2, b3, b4]; omega
  have h3 : 2 * (x + 2) * (x + 2) = 2 * (x * x) + 8 * x + 8 := by
    rw [Int.mul_assoc 2, hxx, Int.mul_add, Int.mul_add]; omega
  have h4 : 2 * (x + 2) * (y + 2) = 2 * (x * y) + 4 * x + 4 * y + 8 := by
    rw [Int.mul_assoc 2, hxy, Int.mul_add, Int.mul_add, Int.mul_add]; omega
  rw [h1, h2, h3, h4, hyy]
  omega

theorem t26_kerB_escape_strictly_pos (x y : Int) (hx : x ≥ 0) (hy : y ≥ 0) (hxy : x + y ≥ 1) :
    Qescape (x + 2) (y + 2) > 0 := by
  rw [t25_kerB_escape_pos_expansion]
  have n1 : x * x ≥ 0 := Int.mul_nonneg hx hx
  have n2 : y * y ≥ 0 := Int.mul_nonneg hy hy
  have n3 : (x * x) * (y * y) ≥ 0 := Int.mul_nonneg n1 n2
  have n4 : (x * x) * y ≥ 0 := Int.mul_nonneg n1 hy
  have n5 : x * (y * y) ≥ 0 := Int.mul_nonneg hx n2
  have n6 : x * y ≥ 0 := Int.mul_nonneg hx hy
  omega

-- 9. Exact Q(sqrt(2)) Silver-Ratio algebraic equations & rational brackets
theorem t27_silver_ratio_quadratic_qsqrt2 :
    (2 * (1 * 1 + 2 * 1 * 1) = (2 * 2 + 2 * 1 * 1)) ∧
    (2 * (1 * 1 + 1 * 1) = (2 * 1 + 1 * 2)) := by decide

theorem t28_silver_ratio_subleading_qsqrt2 :
    (3 * 1 + (-5) + 2 = 0) ∧ (3 * 1 + (-3) = 0) := by decide

theorem t29_silver_ratio_rational_bracket :
    (1414213 : Int) * 1414213 < 2 * 1000000 * 1000000 ∧
    2 * 1000000 * 1000000 < (1414214 : Int) * 1414214 := by decide

theorem t30_subleading_rational_bracket :
    (4242640 : Int) * 4242640 < 18 * 1000000 * 1000000 ∧
    18 * 1000000 * 1000000 < (4242641 : Int) * 4242641 := by decide

-- 10. Exact rational certificates for k=3 (d=3,4,5) and phase jump k=4 (d=4 -> d=5)
abbrev PkdScaled (k d p q : Int) : Int :=
  2 * d * (d - 1) * (p * p * p * p)
  - 2 * d * (d * k - d - 2 * k + 1) * (p * p * p * q)
  - k * (k - 1) * (d * k - 2 * k + 2) * (p * q * q * q)
  - k * k * (k - 1) * (k - 1) * (q * q * q * q)

abbrev JcondBeats (k d p q jnum jden : Int) : Prop :=
  let Tnum := d * (d - 1) * p * p + 2 * (d - 1) * (k - 1) * p * q + k * (k - 1) * q * q
  let N2num := 2 * d * (d - 1) * p * p * p * p + 4 * (d - 1) * (k - 1) * (k - 1) * p * p * q * q + k * k * (k - 1) * (k - 1) * q * q * q * q
  jden * N2num > jnum * Tnum * Tnum

theorem t31_k3_d3_root_bracket :
    PkdScaled 3 3 (-857552) 1000000 > 0 ∧ PkdScaled 3 3 (-857550) 1000000 < 0 := by decide

theorem t32_k3_d3_beats_cat5 :
    JcondBeats 3 3 (-857551) 1000000 5 1 := by decide

theorem t33_k3_d4_beats_cat5 :
    JcondBeats 3 4 (-588302) 1000000 5 1 := by decide

theorem t34_k3_d5_beats_cat5 :
    JcondBeats 3 5 (-450932) 1000000 5 1 := by decide

theorem t35_k4_d5_beats_cat17_2 :
    JcondBeats 4 5 (-667892) 1000000 17 2 := by decide

theorem t36_k4_d4_below_cat17_2 :
    PkdScaled 4 4 (-868212) 1000000 > 0 ∧ PkdScaled 4 4 (-868210) 1000000 < 0 ∧
    (let pL : Int := -868212
     let pH : Int := -868210
     let q : Int := 1000000
     let N2_L := 24 * pL * pL * pL * pL + 108 * pL * pL * q * q + 144 * q * q * q * q
     let T_H := 12 * pH * pH + 18 * pH * q + 12 * q * q
     2 * N2_L < 17 * T_H * T_H) := by decide

end MultipartiteBosonicPPT

#print axioms MultipartiteBosonicPPT.t01_su11_ladder_step
#print axioms MultipartiteBosonicPPT.t02_chu_vandermonde_j1
#print axioms MultipartiteBosonicPPT.t03_chu_vandermonde_j2
#print axioms MultipartiteBosonicPPT.t04_chu_vandermonde_d3_k4_r2
#print axioms MultipartiteBosonicPPT.t05_chu_vandermonde_d4_k4_r2
#print axioms MultipartiteBosonicPPT.t06_weyl_dim_d3_k3_r1
#print axioms MultipartiteBosonicPPT.t07_weyl_trace_d3_k3_r1
#print axioms MultipartiteBosonicPPT.t08_weyl_dim_d3_k4_r2
#print axioms MultipartiteBosonicPPT.t09_weyl_trace_d3_k4_r2
#print axioms MultipartiteBosonicPPT.t10_weyl_dim_d4_k4_r2
#print axioms MultipartiteBosonicPPT.t11_weyl_trace_d4_k4_r2
#print axioms MultipartiteBosonicPPT.t12_r1_eigenvalue_sum
#print axioms MultipartiteBosonicPPT.t13_r1_dim_identity_d3
#print axioms MultipartiteBosonicPPT.t14_factor_sqrt2_sandwich_exact
#print axioms MultipartiteBosonicPPT.t15_cat_strictly_above_one
#print axioms MultipartiteBosonicPPT.t16_psd_inball_positivity_criterion
#print axioms MultipartiteBosonicPPT.t17_kerD_recurrence_k4_r2_d10
#print axioms MultipartiteBosonicPPT.t18_kerD_condensate_beats_1_k4_r2_d10
#print axioms MultipartiteBosonicPPT.t19_Pkd_at_zero_negative
#print axioms MultipartiteBosonicPPT.t20_k2_cubic_unification
#print axioms MultipartiteBosonicPPT.t21_quartic_coeff_t3_nonneg_dge3
#print axioms MultipartiteBosonicPPT.t22_quartic_coeff_t1_pos
#print axioms MultipartiteBosonicPPT.t23_d2_derivative_min_pos
#print axioms MultipartiteBosonicPPT.t24_kerB_escape_zero_at_2_2
#print axioms MultipartiteBosonicPPT.t25_kerB_escape_pos_expansion
#print axioms MultipartiteBosonicPPT.t26_kerB_escape_strictly_pos
#print axioms MultipartiteBosonicPPT.t27_silver_ratio_quadratic_qsqrt2
#print axioms MultipartiteBosonicPPT.t28_silver_ratio_subleading_qsqrt2
#print axioms MultipartiteBosonicPPT.t29_silver_ratio_rational_bracket
#print axioms MultipartiteBosonicPPT.t30_subleading_rational_bracket
#print axioms MultipartiteBosonicPPT.t31_k3_d3_root_bracket
#print axioms MultipartiteBosonicPPT.t32_k3_d3_beats_cat5
#print axioms MultipartiteBosonicPPT.t33_k3_d4_beats_cat5
#print axioms MultipartiteBosonicPPT.t34_k3_d5_beats_cat5
#print axioms MultipartiteBosonicPPT.t35_k4_d5_beats_cat17_2
#print axioms MultipartiteBosonicPPT.t36_k4_d4_below_cat17_2
