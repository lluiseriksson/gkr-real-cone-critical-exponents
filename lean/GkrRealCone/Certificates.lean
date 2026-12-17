/-!
# Exact Finite Matrix and Integer Certificates for Signed Powers on `K_{n,n}`

Machine-checked exact integer certificates for Theorem 4:
- `Q_6 = (1/14) circ(14 I_2 - J_2, 3 J_2, -2 J_2)` (`n = 6`): orthogonality, row/col sums,
  exact integer derivative certificate `13^13 * 3^6 > 2^4 * 14^14`, and exact 20th-power
  rational interval certificate proving `21/20 ∉ H_{K_{6,6}}^psi`.
- Fano plane `PG(2, 2)` (`n = 7`, Singer difference set `{0, 1, 3} mod 7`): BIBD identity
  `N_7 N_7^T = 2 I_7 + J_7` and exact 5th-power integer certificate proving `6/5 ∉ H_{K_{7,7}}^psi`.
- Rational projective plane `PG(2, 4)` (`n = 21`, Singer difference set `{0, 1, 4, 14, 16} mod 21`):
  BIBD identity `N_21 N_21^T = 4 I_21 + J_21`, exact orthogonality `(14 Q_21)(14 Q_21)^T = 196 I_21`,
  row sums `= 14`, and exact integer certificate `75^2 > 14^3` proving `3/2 ∉ H_{K_{21,21}}^psi`.
-/

namespace GkrRealCone

/-! ## 1. Exact `6 x 6` block-circulant orthogonal witness `Q_6` (`14 * Q_6`) -/

def M14 (i j : Fin 6) : Int :=
  let br := i.val / 2
  let bc := j.val / 2
  let d := (bc + 3 - br) % 3
  if d = 0 then
    if i.val = j.val then 13 else -1
  else if d = 1 then
    3
  else
    -2

def dotFin (n : Nat) (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc k => acc + f k) 0

theorem q6_orthogonal :
    ∀ i j : Fin 6, dotFin 6 (fun k => M14 i k * M14 j k) = (if i = j then 196 else 0) := by
  decide

theorem q6_row_sum :
    ∀ i : Fin 6, dotFin 6 (fun k => M14 i k) = 14 := by
  decide

theorem q6_col_sum :
    ∀ j : Fin 6, dotFin 6 (fun k => M14 k j) = 14 := by
  decide

/-- Exact integer certificate for `d/dalpha|_{1^+} lambda_1(psi_alpha(Q_6)) > 0`. -/
theorem q6_deriv_pos_int : (2 ^ 4) * (14 ^ 14) < (13 ^ 13) * (3 ^ 6) := by
  decide

/-- Exact integer 20th-power bounds certifying `lambda_1(psi_{21/20}(Q_6)) > 1`
with `L13 = 5542/375`, `L3 = 2377/750`, `U2 = 1553/750`, `U14 = 639/40`. -/
theorem q6_alpha_21_20_cert :
    5542 ^ 20 < 13 ^ 21 * 375 ^ 20 ∧
    2377 ^ 20 < 3 ^ 21 * 750 ^ 20 ∧
    2 ^ 21 * 750 ^ 20 < 1553 ^ 20 ∧
    14 ^ 21 * 40 ^ 20 < 639 ^ 20 ∧
    -- L13 + 2*L3 - 2*U2 - 1 - U14 = 1/1000 > 0, cleared by common denominator 3000:
    8 * 5542 + 8 * 2377 > 8 * 1553 + 3000 + 75 * 639 := by
  decide

/-! ## 2. Fano plane `PG(2, 2)` Singer circulant (`n = 7`) -/

def isFanoDiff (r : Nat) : Bool :=
  r == 0 || r == 1 || r == 3

def N7 (i j : Fin 7) : Int :=
  if isFanoDiff ((j.val + 7 - i.val) % 7) then 1 else 0

theorem fano_bibd :
    ∀ i j : Fin 7, dotFin 7 (fun k => N7 i k * N7 j k) = (if i = j then 3 else 1) := by
  decide

/-- Exact integer 5th-power certificate proving `6/5 ∉ H_{K_{7,7}}^psi` via `Q_{PG(2,2)}`.
Uses `1393/985 < sqrt(2) < 577/408`, giving `a_2 > 3771/6895`, `b_2 < 305/1904`,
`L_a = 121/250 < (3771/6895)^(6/5)`, `U_b = 14/125 > (305/1904)^(6/5)`, and `3 L_a - 4 U_b = 251/250 > 1`. -/
theorem fano_alpha_6_5_cert :
    1393 ^ 2 < 2 * 985 ^ 2 ∧
    2 * 408 ^ 2 < 577 ^ 2 ∧
    (2 * 1393 + 985 = 3771 ∧ 7 * 985 = 6895) ∧
    (3 * 577 - 2 * 408 = 915 ∧ 14 * 408 = 5712 ∧ 915 * 1904 = 305 * 5712) ∧
    121 ^ 5 * 6895 ^ 6 < 3771 ^ 6 * 250 ^ 5 ∧
    305 ^ 6 * 125 ^ 5 < 14 ^ 5 * 1904 ^ 6 ∧
    3 * 121 > 4 * 28 + 250 := by
  decide

/-! ## 3. Exact rational `PG(2, 4)` Singer circulant (`n = 21`) -/

def isPG24Diff (r : Nat) : Bool :=
  r == 0 || r == 1 || r == 4 || r == 14 || r == 16

def N21 (i j : Fin 21) : Int :=
  if isPG24Diff ((j.val + 21 - i.val) % 21) then 1 else 0

/-- `14 * Q_{PG(2, 4)}` has `+6` on `N_21` (`3/7 = 6/14`) and `-1` off `N_21` (`-1/14`). -/
def Q21_14 (i j : Fin 21) : Int :=
  if isPG24Diff ((j.val + 21 - i.val) % 21) then 6 else -1

theorem pg24_bibd :
    ∀ i j : Fin 21, dotFin 21 (fun k => N21 i k * N21 j k) = (if i = j then 5 else 1) := by
  decide

theorem pg24_orthogonal :
    ∀ i j : Fin 21, dotFin 21 (fun k => Q21_14 i k * Q21_14 j k) = (if i = j then 196 else 0) := by
  decide

theorem pg24_row_sum :
    ∀ i : Fin 21, dotFin 21 (fun k => Q21_14 i k) = 14 := by
  decide

/-- Exact integer certificate `75^2 = 5625 > 2744 = 14^3` certifying
`5 (3/7)^(3/2) - 16 (1/14)^(3/2) > 1`, i.e., `3/2 ∉ H_{K_{21,21}}^psi`. -/
theorem pg24_alpha_3_2_cert :
    15 ^ 2 * 6 = 1350 ∧
    8 ^ 2 + 7 ^ 2 * 14 = 750 ∧
    1350 - 750 = 600 ∧
    8 * 75 = 600 ∧
    8 * 14 = 112 ∧
    14 ^ 3 < 75 ^ 2 := by
  decide

end GkrRealCone
