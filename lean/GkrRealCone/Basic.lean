/-!
# Algebraic Core Theorems for Real-Cone Entrywise Power Critical Exponents

Pure-`Init` Lean 4.36.0 formalization of all-dimension algebraic identities and
inequalities supporting:
1. Odd-cycle alternating signature conjugation (Theorem 1, odd case).
2. General finite Chebyshev sum inequality over `Int` (algebraic core of Theorem 1, even case).
3. All-order nonnegativity and positivity of the tangent-derivative polynomial recurrence
   `P_0(y) = y`, `P_{r+1}(y) = (1 + y^2) P_r'(y)` (Theorem 1, even case).
4. Irrationality of `alpha_*(6) = 2 log 2 / log 3` via `3^p ≠ 4^q` (Corollary 1.1).
5. Parametric orthogonality and row-sum identities for `Q_{PG(2, m^2)}` for all integers `m` (Theorem 3).
-/

namespace GkrRealCone

/-! ## 1. Odd-cycle alternating signature identities (Theorem 1, odd case) -/

def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

theorem odd_cycle_alt_sign_edge (k : Nat) : altSign k * altSign (k + 1) = -1 := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem odd_cycle_alt_sign_wrap (m : Nat) : altSign (2 * m) * altSign 0 = 1 := by
  unfold altSign
  have h : (2 * m) % 2 = 0 := by omega
  simp [h]

/-! ## 2. General finite Chebyshev sum inequality over `Int` (Theorem 1, even case) -/

def finSum : (n : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [finSum, ih]
    omega

theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [finSum, ih]
    omega

theorem finSum_mul_const_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih, Int.mul_add]

theorem finSum_mul_const_right (n : Nat) (f : Nat → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih, Int.add_mul]

theorem finSum_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 : 0 ≤ finSum k f := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    exact Int.add_nonneg h1 h2

theorem chebyshev_double_sum_identity (n : Nat) (w a b : Nat → Int) :
    finSum n (fun i => finSum n (fun j => w i * w j * (a i - a j) * (b j - b i))) =
    2 * (finSum n (fun i => w i * a i) * finSum n (fun j => w j * b j) -
         finSum n w * finSum n (fun i => w i * a i * b i)) := by
  have expand_ij : ∀ i j,
      w i * w j * (a i - a j) * (b j - b i) =
      ((w i * a i) * (w j * b j) + (w i * b i) * (w j * a j)) -
      (w i * (w j * a j * b j) + (w i * a i * b i) * w j) := by
    intro i j
    have h1 : (a i - a j) * (b j - b i) = a i * b j + a j * b i - (a j * b j + a i * b i) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    calc
      w i * w j * (a i - a j) * (b j - b i)
          = (w i * w j) * ((a i - a j) * (b j - b i)) := by rw [Int.mul_assoc]
      _ = (w i * w j) * (a i * b j + a j * b i - (a j * b j + a i * b i)) := by rw [h1]
      _ = (w i * w j) * (a i * b j) + (w i * w j) * (a j * b i) -
          ((w i * w j) * (a j * b j) + (w i * w j) * (a i * b i)) := by
            rw [Int.mul_sub, Int.mul_add, Int.mul_add]
      _ = ((w i * a i) * (w j * b j) + (w i * b i) * (w j * a j)) -
          (w i * (w j * a j * b j) + (w i * a i * b i) * w j) := by
            have t1 : (w i * w j) * (a i * b j) = (w i * a i) * (w j * b j) := by
              rw [Int.mul_assoc, Int.mul_left_comm (w j) (a i) (b j), ← Int.mul_assoc]
            have t2 : (w i * w j) * (a j * b i) = (w i * b i) * (w j * a j) := by
              rw [Int.mul_assoc, Int.mul_comm (a j) (b i), Int.mul_left_comm (w j) (b i) (a j), ← Int.mul_assoc]
            have t3 : (w i * w j) * (a j * b j) = w i * (w j * a j * b j) := by
              rw [Int.mul_assoc, Int.mul_assoc]
            have t4 : (w i * w j) * (a i * b i) = (w i * a i * b i) * w j := by
              rw [Int.mul_comm (w i) (w j), Int.mul_assoc, Int.mul_comm (w j), ← Int.mul_assoc]
            rw [t1, t2, t3, t4]
  have hL :
      finSum n (fun i => finSum n (fun j => w i * w j * (a i - a j) * (b j - b i))) =
      finSum n (fun i => finSum n (fun j =>
        ((w i * a i) * (w j * b j) + (w i * b i) * (w j * a j)) -
        (w i * (w j * a j * b j) + (w i * a i * b i) * w j))) := by
    have hcongr : ∀ m (f g : Nat → Int), (∀ i, f i = g i) → finSum m f = finSum m g := by
      intro m f g hfg
      induction m with
      | zero => rfl
      | succ k ih => simp [finSum, ih, hfg]
    apply hcongr
    intro i
    apply hcongr
    intro j
    exact expand_ij i j
  rw [hL]
  have step1 : ∀ i,
      finSum n (fun j =>
        ((w i * a i) * (w j * b j) + (w i * b i) * (w j * a j)) -
        (w i * (w j * a j * b j) + (w i * a i * b i) * w j)) =
      ((w i * a i) * finSum n (fun j => w j * b j) +
       (w i * b i) * finSum n (fun j => w j * a j)) -
      (w i * finSum n (fun j => w j * a j * b j) +
       (w i * a i * b i) * finSum n w) := by
    intro i
    rw [finSum_sub, finSum_add, finSum_add,
        finSum_mul_const_left, finSum_mul_const_left,
        finSum_mul_const_left, finSum_mul_const_left]
  have hcongr : ∀ m (f g : Nat → Int), (∀ i, f i = g i) → finSum m f = finSum m g := by
    intro m f g hfg
    induction m with
    | zero => rfl
    | succ k ih => simp [finSum, ih, hfg]
  rw [hcongr n _ _ step1]
  rw [finSum_sub, finSum_add, finSum_add,
      finSum_mul_const_right, finSum_mul_const_right,
      finSum_mul_const_right, finSum_mul_const_right]
  have hcomm : finSum n (fun i => w i * b i) * finSum n (fun j => w j * a j) =
               finSum n (fun i => w i * a i) * finSum n (fun j => w j * b j) := Int.mul_comm _ _
  have hcomm2 : finSum n (fun i => w i * a i * b i) * finSum n w =
                finSum n w * finSum n (fun j => w j * a j * b j) := Int.mul_comm _ _
  rw [hcomm, hcomm2]
  omega

/-- General finite Chebyshev sum inequality for oppositely monotone sequences
`a` (nonincreasing) and `b` (nondecreasing) with nonnegative weights `w`. -/
theorem chebyshev_sum_ineq (n : Nat) (w a b : Nat → Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (ha : ∀ i j, i ≤ j → j < n → a j ≤ a i)
    (hb : ∀ i j, i ≤ j → j < n → b i ≤ b j) :
    finSum n w * finSum n (fun i => w i * a i * b i) ≤
    finSum n (fun i => w i * a i) * finSum n (fun j => w j * b j) := by
  have hnonneg :
      0 ≤ finSum n (fun i => finSum n (fun j => w i * w j * (a i - a j) * (b j - b i))) := by
    apply finSum_nonneg
    intro i hi
    apply finSum_nonneg
    intro j hj
    have hwi : 0 ≤ w i := hw i hi
    have hwj : 0 ≤ w j := hw j hj
    have hww : 0 ≤ w i * w j := Int.mul_nonneg hwi hwj
    have hprod : 0 ≤ (a i - a j) * (b j - b i) := by
      cases Nat.le_total i j with
      | inl hij =>
        have h1 : 0 ≤ a i - a j := Int.sub_nonneg.mpr (ha i j hij hj)
        have h2 : 0 ≤ b j - b i := Int.sub_nonneg.mpr (hb i j hij hj)
        exact Int.mul_nonneg h1 h2
      | inr hji =>
        have h1 : 0 ≤ a j - a i := Int.sub_nonneg.mpr (ha j i hji hi)
        have h2 : 0 ≤ b i - b j := Int.sub_nonneg.mpr (hb j i hji hi)
        have h3 : 0 ≤ (a j - a i) * (b i - b j) := Int.mul_nonneg h1 h2
        have heq : (a j - a i) * (b i - b j) = (a i - a j) * (b j - b i) := by
          rw [← Int.neg_sub (a i) (a j), ← Int.neg_sub (b j) (b i), Int.neg_mul_neg]
        rw [← heq]
        exact h3
    rw [Int.mul_assoc]
    exact Int.mul_nonneg hww hprod
  rw [chebyshev_double_sum_identity] at hnonneg
  have hsub : 0 ≤ finSum n (fun i => w i * a i) * finSum n (fun j => w j * b j) -
                  finSum n w * finSum n (fun i => w i * a i * b i) := by
    have h2 : (0 : Int) < 2 := by decide
    exact Int.nonneg_of_mul_nonneg_right hnonneg h2
  exact Int.sub_nonneg.mp hsub

/-! ## 3. All-order tangent-derivative polynomial recurrence positivity (Theorem 1, even case) -/

/-- Derivative of a polynomial represented by its `Nat` coefficient list `[c_0, c_1, ...]`. -/
def polyDerivAux (idx : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => (idx * c) :: polyDerivAux (idx + 1) cs

def polyDeriv : List Nat → List Nat
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

def polyAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

/-- Multiply a polynomial by `1 + y^2`. -/
def mulOnePlusY2 (p : List Nat) : List Nat :=
  polyAdd p (0 :: 0 :: p)

/-- Recurrence `P_0(y) = y`, `P_{r+1}(y) = (1 + y^2) P_r'(y)` where `P_r(tan phi) = (tan)^{(r)}(phi)`. -/
def tanPoly : Nat → List Nat
  | 0 => [0, 1]
  | r + 1 => mulOnePlusY2 (polyDeriv (tanPoly r))

def coeffAt : List Nat → Nat → Nat
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => coeffAt cs k

theorem coeffAt_polyDerivAux (idx k : Nat) (p : List Nat) :
    coeffAt (polyDerivAux idx p) k = (idx + k) * coeffAt p k := by
  induction p generalizing idx k with
  | nil => simp [polyDerivAux, coeffAt]
  | cons c cs ih =>
    cases k with
    | zero => simp [polyDerivAux, coeffAt]
    | succ m =>
      simp only [polyDerivAux, coeffAt, ih]
      have h : idx + 1 + m = idx + (m + 1) := by omega
      rw [h]

theorem coeffAt_polyDeriv (k : Nat) (p : List Nat) :
    coeffAt (polyDeriv p) k = (k + 1) * coeffAt p (k + 1) := by
  cases p with
  | nil => simp [polyDeriv, coeffAt]
  | cons c cs =>
    simp only [polyDeriv, coeffAt, coeffAt_polyDerivAux]
    have h : 1 + k = k + 1 := by omega
    rw [h]

theorem coeffAt_polyAdd (p q : List Nat) (k : Nat) :
    coeffAt (polyAdd p q) k = coeffAt p k + coeffAt q k := by
  induction p generalizing q k with
  | nil => simp [polyAdd, coeffAt]
  | cons x xs ih =>
    cases q with
    | nil => simp [polyAdd, coeffAt]
    | cons y ys =>
      cases k with
      | zero => simp [polyAdd, coeffAt]
      | succ m => simp [polyAdd, coeffAt, ih]

theorem coeffAt_mulOnePlusY2_zero (p : List Nat) :
    coeffAt (mulOnePlusY2 p) 0 = coeffAt p 0 := by
  simp [mulOnePlusY2, coeffAt_polyAdd, coeffAt]

theorem coeffAt_mulOnePlusY2_one (p : List Nat) :
    coeffAt (mulOnePlusY2 p) 1 = coeffAt p 1 := by
  simp [mulOnePlusY2, coeffAt_polyAdd, coeffAt]

theorem coeffAt_mulOnePlusY2_two (p : List Nat) :
    coeffAt (mulOnePlusY2 p) 2 = coeffAt p 2 + coeffAt p 0 := by
  simp [mulOnePlusY2, coeffAt_polyAdd, coeffAt]

/-- By induction on `k`, for every `k ≥ 1`, the `(2k-1)`-th tangent derivative at `0`,
`P_{2k-1}(0)`, is strictly positive (in fact `≥ 1`), and `P_{2k}(y)` has positive linear term. -/
theorem tanPoly_pos_inv (k : Nat) :
    0 < coeffAt (tanPoly (2 * k)) 1 ∧
    0 < coeffAt (tanPoly (2 * k + 1)) 0 ∧
    0 < coeffAt (tanPoly (2 * k + 1)) 2 := by
  induction k with
  | zero =>
    decide
  | succ m ih =>
    have h2 : 0 < coeffAt (tanPoly (2 * m + 1)) 2 := ih.2.2
    have h_even1 : 0 < coeffAt (tanPoly (2 * (m + 1))) 1 := by
      have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [heq, tanPoly, coeffAt_mulOnePlusY2_one, coeffAt_polyDeriv]
      change 0 < 2 * coeffAt (tanPoly (2 * m + 1)) 2
      omega
    have h_odd0 : 0 < coeffAt (tanPoly (2 * (m + 1) + 1)) 0 := by
      rw [tanPoly, coeffAt_mulOnePlusY2_zero, coeffAt_polyDeriv]
      change 0 < 1 * coeffAt (tanPoly (2 * (m + 1))) 1
      omega
    have h_odd2 : 0 < coeffAt (tanPoly (2 * (m + 1) + 1)) 2 := by
      rw [tanPoly, coeffAt_mulOnePlusY2_two, coeffAt_polyDeriv, coeffAt_polyDeriv]
      change 0 < 3 * coeffAt (tanPoly (2 * (m + 1))) 3 + 1 * coeffAt (tanPoly (2 * (m + 1))) 1
      omega
    exact ⟨h_even1, h_odd0, h_odd2⟩

theorem tanPoly_odd_const_pos (k : Nat) : 0 < coeffAt (tanPoly (2 * k + 1)) 0 :=
  (tanPoly_pos_inv k).2.1

/-! ## 4. Irrationality of `alpha_*(6) = 2 log 2 / log 3` (Corollary 1.1) -/

theorem pow_three_odd (p : Nat) : 3 ^ p % 2 = 1 := by
  induction p with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem alpha6_irrational (p q : Nat) (hq : 0 < q) : 3 ^ p ≠ 4 ^ q := by
  have hodd : 3 ^ p % 2 = 1 := pow_three_odd p
  have heven : 4 ^ q % 2 = 0 := by
    cases q with
    | zero => omega
    | succ r =>
      rw [Nat.pow_succ]
      omega
  omega

/-! ## 5. Parametric exact algebraic identities for `Q_{PG(2, m^2)}` for all `m : Int` (Theorem 3) -/

theorem pg2_square_diag_id (m : Int) :
    (m ^ 2 + 1) * (m * (m + 1)) ^ 2 + m ^ 4 = (m * (m ^ 2 + m + 1)) ^ 2 := by
  have h : ∀ x : Int, (x * x + 1) * ((x * (x + 1)) * (x * (x + 1))) + (x * x) * (x * x) =
                      (x * (x * x + x + 1)) * (x * (x * x + x + 1)) := by
    intro x
    -- Expand both sides cleanly by distributivity
    have L : (x * x + 1) * ((x * (x + 1)) * (x * (x + 1))) =
             x * x * x * x * x * x + 2 * (x * x * x * x * x) +
             2 * (x * x * x * x) + 2 * (x * x * x) + x * x := by
      have p1 : x * (x + 1) = x * x + x := by rw [Int.mul_add, Int.mul_one]
      rw [p1]
      have p2 : (x * x + x) * (x * x + x) =
                x * x * x * x + 2 * (x * x * x) + x * x := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have a1 : x * x * (x * x) = x * x * x * x := by rw [← Int.mul_assoc]
        have a2 : x * x * x = x * (x * x) := by rw [Int.mul_assoc]
        rw [a1, ← a2]
        omega
      rw [p2, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add]
      have b1 : x * x * (x * x * x * x) = x * x * x * x * x * x := by
        simp [Int.mul_assoc]
      have b2 : x * x * (2 * (x * x * x)) = 2 * (x * x * x * x * x) := by
        rw [Int.mul_left_comm]; simp [Int.mul_assoc]
      have b3 : x * x * (x * x) = x * x * x * x := by rw [← Int.mul_assoc]
      rw [b1, b2, b3]
      omega
    have R : (x * (x * x + x + 1)) * (x * (x * x + x + 1)) =
             x * x * x * x * x * x + 2 * (x * x * x * x * x) +
             3 * (x * x * x * x) + 2 * (x * x * x) + x * x := by
      have q1 : x * (x * x + x + 1) = x * x * x + x * x + x := by
        rw [Int.mul_add, Int.mul_add, Int.mul_one, ← Int.mul_assoc]
      rw [q1]
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      simp only [Int.mul_assoc]
      omega
    have h4 : (x * x) * (x * x) = x * x * x * x := by rw [← Int.mul_assoc]
    rw [L, R, h4]
    omega
  have hp2 : m ^ 2 = m * m := by simp [Int.pow_succ]
  have hp4 : m ^ 4 = (m * m) * (m * m) := by simp [Int.pow_succ, Int.mul_assoc]
  have hpA : (m * (m + 1)) ^ 2 = (m * (m + 1)) * (m * (m + 1)) := by simp [Int.pow_succ]
  have hpB : (m * (m ^ 2 + m + 1)) ^ 2 = (m * (m ^ 2 + m + 1)) * (m * (m ^ 2 + m + 1)) := by simp [Int.pow_succ]
  rw [hpA, hpB, hp2, hp4]
  exact h m

theorem pg2_square_off_id (m : Int) :
    (m * (m + 1)) ^ 2 - 2 * m ^ 2 * (m * (m + 1)) + (m ^ 4 - m ^ 2) = 0 := by
  have hp2 : m ^ 2 = m * m := by simp [Int.pow_succ]
  have hp4 : m ^ 4 = m * m * m * m := by simp [Int.pow_succ, Int.mul_assoc]
  have hpA : (m * (m + 1)) ^ 2 = (m * (m + 1)) * (m * (m + 1)) := by simp [Int.pow_succ]
  rw [hpA, hp2, hp4]
  have p1 : m * (m + 1) = m * m + m := by rw [Int.mul_add, Int.mul_one]
  rw [p1]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  simp only [Int.mul_assoc]
  omega

theorem pg2_square_rowsum_id (m : Int) :
    (m ^ 2 + 1) * (m * (m + 1)) - m ^ 4 = m * (m ^ 2 + m + 1) := by
  have hp2 : m ^ 2 = m * m := by simp [Int.pow_succ]
  have hp4 : m ^ 4 = m * m * m * m := by simp [Int.pow_succ, Int.mul_assoc]
  rw [hp2, hp4]
  rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
  simp only [Int.mul_assoc]
  omega

end GkrRealCone
