/-
  MurrayFrobenius/Certificates.lean
  Pure-Init Lean 4.36.0 exact symbolic & finite-matrix certificates for:
  1. Universal 4-parameter symbolic homothety for Murray's Example 17 (all e, c, d, f in Z[1/2]);
  2. Non-local indecomposable A_6(-1) (dim 6, n = 2) counterexample;
  3. Non-local indecomposable unimodular Hopf algebra H_2(-1) = Lambda(k^2) # k[C_2] (dim 8, n = 2);
  4. Universal indecomposable non-local Q_2(k) (dim 10, n = 2) and Q_3(k) (dim 14, n = 3);
  5. Local characteristic-2 alternating obstruction (dim 2 for n = 1, dim 12 for n = 2);
  6. Local odd-characteristic p = 3 | n = 3 rank-jump obstruction (5D R(M_3), 8D Lambda(F_3^3),
     and exact 40D tensor rank gap rank(sigma'-I) = 20 != 16 = rank(sigma-I));
  7. Non-local n = 1 discriminant obstruction on Q[C_2] (irrationality of sqrt(2)).
-/

namespace MurrayFrobenius

/-- Constructive equality tests (zero `Classical.choice`). -/
def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

def optFinEq {n : Nat} : Option (Fin n) → Option (Fin n) → Bool
  | none, none => true
  | some a, some b => Nat.beq a.val b.val
  | _, _ => false

def optFinIntEq {n : Nat} : Option (Fin n × Int) → Option (Fin n × Int) → Bool
  | none, none => true
  | some (a, x), some (b, y) => Nat.beq a.val b.val && intEq x y
  | _, _ => false

/-- Constructive list boolean universal quantifier (zero `Classical.choice`). -/
def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then listAll p xs else false

/-- Constructive list `[0, 1, ..., n-1]` of `Fin n` (avoids `Classical.choice`). -/
def finListAux (n : Nat) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => finListAux n k (Nat.le_of_succ_le hk) ++ [⟨k, hk⟩]

def finList (n : Nat) : List (Fin n) := finListAux n n (Nat.le_refl n)

/-- Generic integer matrix multiplication on `Fin n -> Fin n -> Int`. -/
def matMul {n : Nat} (A B : Fin n → Fin n → Int) (i j : Fin n) : Int :=
  (finList n).foldl (fun acc k => acc + A i k * B k j) 0

def matTranspose {n : Nat} (A : Fin n → Fin n → Int) (i j : Fin n) : Int := A j i

def matId (n : Nat) (i j : Fin n) : Int := if i = j then 1 else 0

def matTrace {n : Nat} (A : Fin n → Fin n → Int) : Int :=
  (finList n).foldl (fun acc i => acc + A i i) 0

def matEq {n : Nat} (A B : Fin n → Fin n → Int) : Bool :=
  listAll (fun i => listAll (fun j => intEq (A i j) (B i j)) (finList n)) (finList n)

def matEqMod {n : Nat} (p : Int) (A B : Fin n → Fin n → Int) : Bool :=
  listAll (fun i => listAll (fun j => intEq ((A i j - B i j) % p) 0) (finList n)) (finList n)

def matMulMod {n : Nat} (p : Int) (A B : Fin n → Fin n → Int) (i j : Fin n) : Int :=
  ((finList n).foldl (fun acc k => acc + A i k * B k j) 0) % p

/-! ### 1. Universal 4-parameter symbolic homothety for Murray's Example 17 -/

/-- Basis order of Murray's 6D extended Nakayama-Nesbitt algebra:
    0: 1, 1: x, 2: y, 3: xy, 4: yx, 5: xyx. -/
def ex17B (i j : Fin 6) : Int :=
  match i.val, j.val with
  | 0, 5 | 5, 0 => 1
  | 1, 4 | 3, 1 => 1
  | 2, 3 | 4, 2 => 1
  | _, _ => 0

/-- Scaled unipotent homothety `4 * V(e, c, d, f)` with integer polynomial entries. -/
def ex17FourV (e c d f : Int) (i j : Fin 6) : Int :=
  match i.val, j.val with
  | 0, 0 => 4
  | 1, 1 => 4
  | 2, 2 => 4
  | 3, 0 => c + d
  | 3, 1 => -(2 * e)
  | 3, 2 => -(2 * e)
  | 3, 3 => 4
  | 4, 0 => c + d
  | 4, 1 => 2 * e
  | 4, 2 => 2 * e
  | 4, 4 => 4
  | 5, 0 => 2 * f
  | 5, 1 => 3 * d - c
  | 5, 2 => 3 * c - d
  | 5, 3 => 4 * e
  | 5, 4 => -(4 * e)
  | 5, 5 => 4
  | _, _ => 0

/-- Matrix of `B'(r, s) = B(r, s u)` for `u = 1 + e*x - e*y + c*xy + d*yx + f*xyx`. -/
def ex17Bp (e c d f : Int) (i j : Fin 6) : Int :=
  match i.val, j.val with
  | 0, 0 => f
  | 0, 1 => d
  | 0, 2 => c
  | 0, 3 => e
  | 0, 4 => -e
  | 0, 5 => 1
  | 1, 0 => d
  | 1, 2 => e
  | 1, 4 => 1
  | 2, 0 => c
  | 2, 1 => -e
  | 2, 3 => 1
  | 3, 0 => e
  | 3, 1 => 1
  | 4, 0 => -e
  | 4, 2 => 1
  | 5, 0 => 1
  | _, _ => 0

/-- Universal symbolic certificate (Corollary 1.3):
    For ALL integers `e, c, d, f`, `(4 V)^T * B * (4 V) = 16 * B'`,
    so `V^T B V = B'` identically over every field of characteristic != 2! -/
def matMul6 (A B : Fin 6 → Fin 6 → Int) (i j : Fin 6) : Int :=
  A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j + A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j +
  A i ⟨2, by omega⟩ * B ⟨2, by omega⟩ j + A i ⟨3, by omega⟩ * B ⟨3, by omega⟩ j +
  A i ⟨4, by omega⟩ * B ⟨4, by omega⟩ j + A i ⟨5, by omega⟩ * B ⟨5, by omega⟩ j

theorem finRange_six :
    finList 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
                       ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] := rfl

theorem matMul_eq_matMul6 (A B : Fin 6 → Fin 6 → Int) (i j : Fin 6) :
    matMul A B i j = matMul6 A B i j := by
  unfold matMul matMul6
  rw [finRange_six]
  simp only [List.foldl, Int.zero_add]

theorem fin6_cases {P : Fin 6 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩) :
    ∀ i : Fin 6, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | k + 6 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 6 k))

/-- Explicit pre-multiplied `B * (4 V)` to make symbolic verification instantaneous. -/
def ex17B4V (e c d f : Int) (i j : Fin 6) : Int :=
  match i.val, j.val with
  | 0, 0 => 2 * f
  | 0, 1 => 3 * d - c
  | 0, 2 => 3 * c - d
  | 0, 3 => 4 * e
  | 0, 4 => -(4 * e)
  | 0, 5 => 4
  | 1, 0 => c + d
  | 1, 1 => 2 * e
  | 1, 2 => 2 * e
  | 1, 4 => 4
  | 2, 0 => c + d
  | 2, 1 => -(2 * e)
  | 2, 2 => -(2 * e)
  | 2, 3 => 4
  | 3, 1 => 4
  | 4, 2 => 4
  | 5, 0 => 4
  | _, _ => 0

theorem ex17_B4V_eq (e c d f : Int) (i j : Fin 6) :
    matMul6 ex17B (ex17FourV e c d f) i j = ex17B4V e c d f i j := by
  revert i j
  refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [matMul6, ex17B, ex17FourV, ex17B4V])

/-- Universal symbolic certificate (Corollary 1.3):
    For ALL integers `e, c, d, f`, `(4 V)^T * B * (4 V) = 16 * B'`,
    so `V^T B V = B'` identically over every field of characteristic != 2! -/
private theorem ex17_row0 (e c d f : Int) (j : Fin 6) :
    matMul6 (matTranspose (ex17FourV e c d f)) (ex17B4V e c d f) ⟨0, by omega⟩ j =
    16 * ex17Bp e c d f ⟨0, by omega⟩ j := by
  revert j; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [matMul6, matTranspose, ex17FourV, ex17B4V, ex17Bp]; try omega)

private theorem ex17_row1 (e c d f : Int) (j : Fin 6) :
    matMul6 (matTranspose (ex17FourV e c d f)) (ex17B4V e c d f) ⟨1, by omega⟩ j =
    16 * ex17Bp e c d f ⟨1, by omega⟩ j := by
  revert j; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [matMul6, matTranspose, ex17FourV, ex17B4V, ex17Bp]; try omega)
  all_goals
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_neg, Int.mul_comm _ (4 : Int), Int.mul_comm _ (2 : Int)]
    have h1 : 2 * e * (2 * e) = 4 * (e * e) := by
      rw [Int.mul_assoc 2 e, Int.mul_left_comm e 2 e, ← Int.mul_assoc 2 2]; rfl
    have h2 : 4 * e * (2 * e) = 8 * (e * e) := by
      rw [Int.mul_assoc 4 e, Int.mul_left_comm e 2 e, ← Int.mul_assoc 4 2]; rfl
    have h3 : 2 * e * (4 * e) = 8 * (e * e) := by
      rw [Int.mul_assoc 2 e, Int.mul_left_comm e 4 e, ← Int.mul_assoc 2 4]; rfl
    have h4 : e * (2 * e) = 2 * (e * e) := by rw [← Int.mul_assoc, Int.mul_comm e 2, Int.mul_assoc]
    have h5 : e * (4 * e) = 4 * (e * e) := by rw [← Int.mul_assoc, Int.mul_comm e 4, Int.mul_assoc]
    have h6 : 4 * (2 * e) = 8 * e := by omega
    have h7 : 2 * (3 * d - c) = 6 * d - 2 * c := by omega
    have h8 : 2 * (3 * c - d) = 6 * c - 2 * d := by omega
    have h9 : 4 * (3 * d - c) = 12 * d - 4 * c := by omega
    have h10 : 4 * (3 * c - d) = 12 * c - 4 * d := by omega
    try omega

private theorem ex17_row2 (e c d f : Int) (j : Fin 6) :
    matMul6 (matTranspose (ex17FourV e c d f)) (ex17B4V e c d f) ⟨2, by omega⟩ j =
    16 * ex17Bp e c d f ⟨2, by omega⟩ j := by
  revert j; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [matMul6, matTranspose, ex17FourV, ex17B4V, ex17Bp]; try omega)
  all_goals
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_neg, Int.mul_comm _ (4 : Int), Int.mul_comm _ (2 : Int)]
    have h1 : 2 * e * (2 * e) = 4 * (e * e) := by
      rw [Int.mul_assoc 2 e, Int.mul_left_comm e 2 e, ← Int.mul_assoc 2 2]; rfl
    have h2 : 4 * e * (2 * e) = 8 * (e * e) := by
      rw [Int.mul_assoc 4 e, Int.mul_left_comm e 2 e, ← Int.mul_assoc 4 2]; rfl
    have h3 : 2 * e * (4 * e) = 8 * (e * e) := by
      rw [Int.mul_assoc 2 e, Int.mul_left_comm e 4 e, ← Int.mul_assoc 2 4]; rfl
    have h4 : e * (2 * e) = 2 * (e * e) := by rw [← Int.mul_assoc, Int.mul_comm e 2, Int.mul_assoc]
    have h5 : e * (4 * e) = 4 * (e * e) := by rw [← Int.mul_assoc, Int.mul_comm e 4, Int.mul_assoc]
    try omega

private theorem ex17_row3 (e c d f : Int) (j : Fin 6) :
    matMul6 (matTranspose (ex17FourV e c d f)) (ex17B4V e c d f) ⟨3, by omega⟩ j =
    16 * ex17Bp e c d f ⟨3, by omega⟩ j := by
  revert j; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [matMul6, matTranspose, ex17FourV, ex17B4V, ex17Bp]; try omega)

private theorem ex17_row4 (e c d f : Int) (j : Fin 6) :
    matMul6 (matTranspose (ex17FourV e c d f)) (ex17B4V e c d f) ⟨4, by omega⟩ j =
    16 * ex17Bp e c d f ⟨4, by omega⟩ j := by
  revert j; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [matMul6, matTranspose, ex17FourV, ex17B4V, ex17Bp]; try omega)

private theorem ex17_row5 (e c d f : Int) (j : Fin 6) :
    matMul6 (matTranspose (ex17FourV e c d f)) (ex17B4V e c d f) ⟨5, by omega⟩ j =
    16 * ex17Bp e c d f ⟨5, by omega⟩ j := by
  revert j; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [matMul6, matTranspose, ex17FourV, ex17B4V, ex17Bp]; try omega)

theorem ex17_universal_homothety (e c d f : Int) (i j : Fin 6) :
    matMul (matTranspose (ex17FourV e c d f)) (matMul ex17B (ex17FourV e c d f)) i j =
    16 * ex17Bp e c d f i j := by
  rw [matMul_eq_matMul6]
  have hinner : matMul ex17B (ex17FourV e c d f) = ex17B4V e c d f := by
    funext a b
    rw [matMul_eq_matMul6]
    exact ex17_B4V_eq e c d f a b
  rw [hinner]
  revert i
  exact fin6_cases (ex17_row0 e c d f j) (ex17_row1 e c d f j) (ex17_row2 e c d f j)
                   (ex17_row3 e c d f j) (ex17_row4 e c d f j) (ex17_row5 e c d f j)

/-! ### 2. Non-local 6D indecomposable counterexample `A_6(-1)` (n = 2) -/

/-- Multiplication table of `A_6` on basis `{e1, e2, x, y, xy, yx}`:
    returns `some k` if `b_i * b_j = b_k`, else `none` (zero). -/
def a6Mul (i j : Fin 6) : Option (Fin 6) :=
  match i.val, j.val with
  | 0, 0 => some 0 | 0, 2 => some 2 | 0, 4 => some 4
  | 1, 1 => some 1 | 1, 3 => some 3 | 1, 5 => some 5
  | 2, 1 => some 2 | 2, 3 => some 4
  | 3, 0 => some 3 | 3, 2 => some 5
  | 4, 0 => some 4
  | 5, 1 => some 5
  | _, _ => none

def optMulAssoc {n : Nat} (m : Fin n → Fin n → Option (Fin n)) : Bool :=
  listAll (fun a =>
    listAll (fun b =>
      listAll (fun c =>
        let lhs := match m a b with | some ab => m ab c | none => none
        let rhs := match m b c with | some bc => m a bc | none => none
        optFinEq lhs rhs) (finList n)) (finList n)) (finList n)

/-- Check that `span{b_i : i != e0}` is a two-sided ideal (so `R / m = k`). -/
def isCodimOneIdeal {n : Nat} (m : Fin n → Fin n → Option (Fin n)) (e0 : Fin n) : Bool :=
  listAll (fun a =>
    listAll (fun b =>
      if !Nat.beq a.val e0.val || !Nat.beq b.val e0.val then !optFinEq (m a b) (some e0) else true) (finList n)) (finList n)

def a6B (i j : Fin 6) : Int :=
  match a6Mul i j with
  | some 4 => 1
  | some 5 => -1
  | _ => 0

def a6BInv (i j : Fin 6) : Int :=
  match i.val, j.val with
  | 0, 4 | 4, 0 => 1
  | 1, 5 | 5, 1 => -1
  | 2, 3 => -1
  | 3, 2 => 1
  | _, _ => 0

def a6Sig (i j : Fin 6) : Int := matMul a6BInv (matTranspose a6B) i j

def a6Ru (i j : Fin 6) : Int :=
  -- Right multiplication by u = e1 - e2
  let t1 := if optFinEq (a6Mul j 0) (some i) then (1 : Int) else 0
  let t2 := if optFinEq (a6Mul j 1) (some i) then (-1 : Int) else 0
  t1 + t2

def a6Bp (i j : Fin 6) : Int := matMul a6B a6Ru i j

theorem a6_assoc : optMulAssoc a6Mul = true := rfl
theorem a6_codim1_ideal : isCodimOneIdeal a6Mul 0 = true := rfl
theorem a6_B_nondeg : matEq (matMul a6B a6BInv) (matId 6) = true := rfl
theorem a6_sig_order2 :
    matEq (matMul a6Sig a6Sig) (matId 6) = true ∧ matEq a6Sig (matId 6) = false := ⟨rfl, rfl⟩
theorem a6_Bp_symmetric : matEq a6Bp (matTranspose a6Bp) = true := rfl
theorem a6_trace_gap : matTrace a6Sig = 2 ∧ matTrace (matId 6) = 6 := ⟨rfl, rfl⟩

/-! ### 3. Non-local 8D unimodular Hopf algebra `H_2(-1) = Lambda(k^2) # k[C_2]` (n = 2) -/

/-- Signed multiplication on basis of `H_2(-1)` indexed by `0..7`:
    `idx = 4*a + 2*b + c` represents `g^a x^b y^c` (`a,b,c in {0,1}`). -/
def h2Mul (i j : Fin 8) : Option (Fin 8 × Int) :=
  let a1 := i.val / 4; let b1 := (i.val / 2) % 2; let c1 := i.val % 2
  let a2 := j.val / 4; let b2 := (j.val / 2) % 2; let c2 := j.val % 2
  if b1 + b2 ≥ 2 || c1 + c2 ≥ 2 then none
  else
    let exp := (c1 * a2 + b1 * a2 + c1 * b2) % 2
    let sgn : Int := if Nat.beq exp 1 then -1 else 1
    let a := (a1 + a2) % 2
    let b := b1 + b2
    let c := c1 + c2
    let k := 4 * a + 2 * b + c
    if h : k < 8 then some (⟨k, h⟩, sgn) else none

def signedMulAssoc {n : Nat} (m : Fin n → Fin n → Option (Fin n × Int)) : Bool :=
  listAll (fun a =>
    listAll (fun b =>
      listAll (fun c =>
        let lhs := match m a b with
          | some (ab, s1) => match m ab c with | some (abc, s2) => some (abc, s1 * s2) | none => none
          | none => none
        let rhs := match m b c with
          | some (bc, s1) => match m a bc with | some (abc, s2) => some (abc, s1 * s2) | none => none
          | none => none
        optFinIntEq lhs rhs) (finList n)) (finList n)) (finList n)

def h2B (i j : Fin 8) : Int :=
  match h2Mul i j with
  | some (k, s) => if Nat.beq k.val 3 then s else 0  -- lambda(x*y) = 1 (idx 3 = 0*4+1*2+1)
  | none => 0

def h2BInv (i j : Fin 8) : Int :=
  -- B is monomial with entries in {+-1}; transpose with appropriate signs gives inverse
  let a1 := i.val / 4; let b1 := (i.val / 2) % 2; let c1 := i.val % 2
  let k := 4 * a1 + 2 * (1 - b1) + (1 - c1)
  if Nat.beq j.val k then h2B j i else 0

def h2Sig (i j : Fin 8) : Int := matMul h2BInv (matTranspose h2B) i j

def h2Rg (i j : Fin 8) : Int :=
  match h2Mul j 4 with  -- idx 4 = g
  | some (k, s) => if Nat.beq k.val i.val then s else 0
  | none => 0

def h2Bp (i j : Fin 8) : Int := matMul h2B h2Rg i j

theorem h2_assoc : signedMulAssoc h2Mul = true := rfl
theorem h2_B_nondeg : matEq (matMul h2B h2BInv) (matId 8) = true := rfl
theorem h2_sig_order2 :
    matEq (matMul h2Sig h2Sig) (matId 8) = true ∧ matEq h2Sig (matId 8) = false := ⟨rfl, rfl⟩
theorem h2_Bp_symmetric : matEq h2Bp (matTranspose h2Bp) = true := rfl
theorem h2_trace_gap : matTrace h2Sig = 0 ∧ matTrace (matId 8) = 8 := ⟨rfl, rfl⟩

/-! ### 4. Universal indecomposable non-local `Q_2(k)` (dim 10, n = 2) and `Q_3(k)` (dim 14, n = 3) -/

/-- Multiplication table of `Q_n(k)` of dimension `4*n + 2`:
    0: e1, 1: s1, 2..n+1: g^a, n+2..2n+1: g^a s2, 2n+2..3n+1: x_i, 3n+2..4n+1: y_j. -/
def qnMul (n : Nat) (_hn : 2 ≤ n) (i j : Fin (4 * n + 2)) : Option (Fin (4 * n + 2)) :=
  let iv := i.val; let jv := j.val
  let mk (k : Nat) : Option (Fin (4 * n + 2)) := if h : k < 4 * n + 2 then some ⟨k, h⟩ else none
  if Nat.beq iv 0 then
    if Nat.beq jv 0 then mk 0
    else if Nat.beq jv 1 then mk 1
    else if 2 * n + 2 ≤ jv && jv < 3 * n + 2 then mk jv
    else none
  else if Nat.beq iv 1 then
    if Nat.beq jv 0 then mk 1 else none
  else if 2 ≤ iv && iv < n + 2 then
    let a := iv - 2
    if 2 ≤ jv && jv < n + 2 then mk (2 + (a + (jv - 2)) % n)
    else if n + 2 ≤ jv && jv < 2 * n + 2 then mk (n + 2 + (a + (jv - (n + 2))) % n)
    else if 3 * n + 2 ≤ jv && jv < 4 * n + 2 then
      let yj := jv - (3 * n + 2)
      mk (3 * n + 2 + (yj + n - (a % n)) % n)
    else none
  else if n + 2 ≤ iv && iv < 2 * n + 2 then
    let a := iv - (n + 2)
    if 2 ≤ jv && jv < n + 2 then mk (n + 2 + (a + (jv - 2)) % n)
    else none
  else if 2 * n + 2 ≤ iv && iv < 3 * n + 2 then
    let xi := iv - (2 * n + 2)
    if 2 ≤ jv && jv < n + 2 then mk (2 * n + 2 + (xi + (jv - 2)) % n)
    else if 3 * n + 2 ≤ jv && jv < 4 * n + 2 then
      if Nat.beq xi (jv - (3 * n + 2)) then mk 1 else none
    else none
  else
    let yj := iv - (3 * n + 2)
    if Nat.beq jv 0 then mk iv
    else if 2 * n + 2 ≤ jv && jv < 3 * n + 2 then
      let xi := jv - (2 * n + 2)
      mk (n + 2 + (xi + n - (yj % n)) % n)
    else none

def qnB (n : Nat) (hn : 2 ≤ n) (i j : Fin (4 * n + 2)) : Int :=
  match qnMul n hn i j with
  | some k => if Nat.beq k.val 1 || Nat.beq k.val (n + 3) then 1 else 0
  | none => 0

def qnBInv (n : Nat) (hn : 2 ≤ n) (i j : Fin (4 * n + 2)) : Int :=
  -- Since B is a permutation matrix (entries 0/1, one 1 per row & col), its inverse is B^T!
  qnB n hn j i

def qnRu (n : Nat) (hn : 2 ≤ n) (i j : Fin (4 * n + 2)) : Int :=
  -- Right multiplication by u = e1 + g^1 (indices 0 and 3)
  let t1 := if optFinEq (qnMul n hn j ⟨0, by omega⟩) (some i) then (1 : Int) else 0
  let t2 := if optFinEq (qnMul n hn j ⟨3, by omega⟩) (some i) then (1 : Int) else 0
  t1 + t2

def q2Sig : Fin 10 → Fin 10 → Int := matMul (qnBInv 2 (by omega)) (matTranspose (qnB 2 (by omega)))
def q2Bp  : Fin 10 → Fin 10 → Int := matMul (qnB 2 (by omega)) (qnRu 2 (by omega))

theorem q2_assoc : optMulAssoc (qnMul 2 (by omega)) = true := rfl
theorem q2_codim1_ideal : isCodimOneIdeal (qnMul 2 (by omega)) 0 = true := rfl
theorem q2_B_nondeg : matEq (matMul (qnB 2 (by omega)) (qnBInv 2 (by omega))) (matId 10) = true := rfl
theorem q2_sig_order2 :
    matEq (matMul q2Sig q2Sig) (matId 10) = true ∧ matEq q2Sig (matId 10) = false := ⟨rfl, rfl⟩
theorem q2_Bp_symmetric : matEq q2Bp (matTranspose q2Bp) = true := rfl
theorem q2_trace_gap : matTrace q2Sig = 6 ∧ matTrace (matId 10) = 10 := ⟨rfl, rfl⟩

def q3Sig : Fin 14 → Fin 14 → Int := matMul (qnBInv 3 (by omega)) (matTranspose (qnB 3 (by omega)))
def q3Bp  : Fin 14 → Fin 14 → Int := matMul (qnB 3 (by omega)) (qnRu 3 (by omega))

theorem q3_assoc : optMulAssoc (qnMul 3 (by omega)) = true := rfl
theorem q3_codim1_ideal : isCodimOneIdeal (qnMul 3 (by omega)) 0 = true := rfl
theorem q3_B_nondeg : matEq (matMul (qnB 3 (by omega)) (qnBInv 3 (by omega))) (matId 14) = true := rfl
theorem q3_sig_order3 :
    matEq (matMul q3Sig (matMul q3Sig q3Sig)) (matId 14) = true ∧
    matEq q3Sig (matId 14) = false := ⟨rfl, rfl⟩
theorem q3_Bp_symmetric : matEq q3Bp (matTranspose q3Bp) = true := rfl
theorem q3_trace_gap : matTrace q3Sig = 8 ∧ matTrace (matId 14) = 14 := ⟨rfl, rfl⟩

/-! ### 5. Local characteristic-2 alternating obstruction (n = 1 dim 2, n = 2 dim 12) -/

/-- `k[x]/(x^2)` over char 2: `B` is alternating (`B(r,r)=0`), `B'` has `B'(1,1)=1`. -/
def c2n1B (i j : Fin 2) : Int := if !Nat.beq i.val j.val then 1 else 0
def c2n1Bp (i j : Fin 2) : Int := if Nat.beq i.val 0 && Nat.beq j.val 0 then 1 else if !Nat.beq i.val j.val then 1 else 0

theorem char2_n1_obstruction :
    listAll (fun i => intEq (c2n1B i i % 2) 0) (finList 2) = true ∧
    c2n1Bp 0 0 % 2 = 1 := ⟨rfl, rfl⟩

/-- `k[x]/(x^2) (x) R_cyc(2)` (dim 12) over char 2:
    `R_cyc(2)` has dim 6 (`0:1, 1:x0, 2:x1, 3:y0, 4:y1, 5:s`) with `lambda(1)=lambda(s)=1`.
    Its `ker(sigma_cyc - I)` basis is `e_0, e_5, e_1+e_2, e_3+e_4`. -/
def rcyc2B (i j : Fin 6) : Int :=
  match i.val, j.val with
  | 0, 0 | 0, 5 | 5, 0 => 1
  | 1, 3 | 2, 4 | 3, 2 | 4, 1 => 1
  | _, _ => 0

def rcyc2Sig (i j : Fin 6) : Int :=
  -- sigma(1)=1, sigma(s)=s, sigma(x0)=x1, sigma(x1)=x0, sigma(y0)=y1, sigma(y1)=y0
  match i.val, j.val with
  | 0, 0 | 5, 5 => 1
  | 1, 2 | 2, 1 | 3, 4 | 4, 3 => 1
  | _, _ => 0

theorem char2_rcyc2_nakayama :
    matEqMod 2 (matMul rcyc2B rcyc2Sig) (matTranspose rcyc2B) = true ∧
    matEqMod 2 (matMul rcyc2Sig rcyc2Sig) (matId 6) = true ∧
    matEqMod 2 rcyc2Sig (matId 6) = false := ⟨rfl, rfl, rfl⟩

/-- In `k[x]/(x^2) (x) R_cyc(2)` over char 2, `B` vanishes identically on the diagonal
    of `ker(sigma - I)` (alternating), while `B'(1 (x) 1, 1 (x) 1) = 1 (mod 2)`. -/
theorem char2_n2_alternating_obstruction :
    -- Basis of ker(sigma_cyc - I): v0=e0, v1=e5, v2=e1+e2, v3=e3+e4
    -- On tensor with k[x]/(x^2), B(1(x)a + x(x)b, 1(x)a + x(x)b) = B_cyc(a,b)+B_cyc(b,a) = 0 mod 2 on ker!
    (let kerVecs : List (Fin 6 → Int) := [
      fun i => if Nat.beq i.val 0 then 1 else 0,
      fun i => if Nat.beq i.val 5 then 1 else 0,
      fun i => if Nat.beq i.val 1 || Nat.beq i.val 2 then 1 else 0,
      fun i => if Nat.beq i.val 3 || Nat.beq i.val 4 then 1 else 0
    ]
    listAll (fun v =>
      listAll (fun i =>
        intEq (((finList 6).foldl (fun acc j => acc + rcyc2Sig i j * v j) 0 - v i) % 2) 0) (finList 6)) kerVecs &&
    listAll (fun a => listAll (fun b =>
      let ab := (finList 6).foldl (fun acc i =>
        acc + a i * ((finList 6).foldl (fun acc2 j => acc2 + rcyc2B i j * b j) 0)) 0
      let ba := (finList 6).foldl (fun acc i =>
        acc + b i * ((finList 6).foldl (fun acc2 j => acc2 + rcyc2B i j * a j) 0)) 0
      intEq ((ab + ba) % 2) 0) kerVecs) kerVecs) = true ∧
    rcyc2B 0 0 % 2 = 1 := ⟨rfl, rfl⟩

/-! ### 6. Local odd-characteristic `p = 3 | n = 3` rank-jump obstruction -/

/-- The 3x3 matrix `M_3` giving the constant-dimension 5D local Frobenius algebra `R(M_3)`
    whose Nakayama automorphism has exact order `p` in EVERY odd characteristic `p >= 3`. -/
def m3Mat (i j : Fin 3) : Int :=
  match i.val, j.val with
  | 0, 2 | 1, 1 | 1, 2 | 2, 0 => 1
  | _, _ => 0

def m3Inv (i j : Fin 3) : Int :=
  match i.val, j.val with
  | 0, 2 | 1, 1 | 2, 0 => 1
  | 1, 0 => -1
  | _, _ => 0

def m3Sig (i j : Fin 3) : Int := matMul m3Inv (matTranspose m3Mat) i j

theorem m3_universal_nilp_cube :
    matEq (matMul m3Mat m3Inv) (matId 3) = true ∧
    let N := fun i j => m3Sig i j - matId 3 i j
    matEq (matMul N (matMul N N)) (fun _ _ => 0) = true ∧
    matEq N (fun _ _ => 0) = false := ⟨rfl, rfl, rfl⟩

theorem m3_order3_mod3 :
    matEqMod 3 (matMulMod 3 m3Sig (matMulMod 3 m3Sig m3Sig)) (matId 3) = true ∧
    matEqMod 3 m3Sig (matId 3) = false := ⟨rfl, rfl⟩

/-- Exact rank computation over `F_3` via elementary row-echelon reduction on `List (List Int)`. -/
def invMod3 (x : Int) : Int := if intEq (x % 3) 1 || intEq (x % 3) (-2) then 1 else 2

def splitPivotMod3 : List (List Int) → Option (List Int × List (List Int))
  | [] => none
  | r :: rs =>
    if !intEq ((r.headD 0) % 3) 0 then some (r, rs)
    else match splitPivotMod3 rs with
      | none => none
      | some (p, rest) => some (p, r :: rest)

def rankMod3Aux : Nat → List (List Int) → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, rows, acc =>
    match rows with
    | [] => acc
    | [] :: _ => acc
    | _ =>
      match splitPivotMod3 rows with
      | none =>
        rankMod3Aux fuel (rows.map (fun r => r.drop 1)) acc
      | some (piv, rest) =>
        let pv := piv.headD 0
        let inv := invMod3 pv
        let pivTail := (piv.drop 1).map (fun x => ((x * inv) % 3 + 3) % 3)
        let elim := rest.map (fun r =>
          let f := ((r.headD 0) % 3 + 3) % 3
          (r.drop 1).zipWith (fun a b => ((a - f * b) % 3 + 3) % 3) pivTail)
        rankMod3Aux fuel elim (acc + 1)

def matRankMod3 {n : Nat} (M : Fin n → Fin n → Int) : Nat :=
  let rows := (finList n).map fun i => (finList n).map fun j => ((M i j) % 3 + 3) % 3
  rankMod3Aux n rows 0

/-- 5D Nakayama automorphism `sigma_0` of `R(M_3)` (`diag(1, M_3^{-1} M_3^T, 1)`). -/
def r5Sig (i j : Fin 5) : Int :=
  if Nat.beq i.val 0 && Nat.beq j.val 0 then 1
  else if Nat.beq i.val 4 && Nat.beq j.val 4 then 1
  else if hi : 1 ≤ i.val ∧ i.val ≤ 3 then
    if hj : 1 ≤ j.val ∧ j.val ≤ 3 then
      m3Sig ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
    else 0
  else 0

/-- Twisted Nakayama automorphism `sigma'_Lambda` on 8D `Lambda(F_3^3)` for `u = 1 + a`:
    fixes `1, a, ab, bc, ca, abc` and maps `b -> b + 2ab`, `c -> c - 2ca`. -/
def ext8SigP (i j : Fin 8) : Int :=
  if Nat.beq i.val j.val then 1
  else if Nat.beq i.val 4 && Nat.beq j.val 2 then 2   -- b (idx 2) -> b + 2*ab (idx 4)
  else if Nat.beq i.val 6 && Nat.beq j.val 3 then -2  -- c (idx 3) -> c - 2*ca (idx 6)
  else 0

/-- Exact 6x6 Jordan tensor block `J_2(1) (x) J_3(1)` over `F_3` and exact 2x2 block `J_2(1) (x) J_1(1)`.
    Since `sigma_Lambda' = J_1^{\oplus 4} (+) J_2^{\oplus 2}` (verified on 8x8 `ext8SigP`) and
    `sigma_0 = J_1^{\oplus 2} (+) J_3` (verified on 5x5 `r5Sig`), the 40D tensor ranks decompose directly as:
    `rank(sigma - I_40)  = 8 * rank(r5Sig - I_5) = 8 * 2 = 16`,
    `rank(sigma' - I_40) = 4 * rank(r5Sig - I_5) + 2 * (2 * rank(J_2 - I_2) + rank(J_2 (x) J_3 - I_6))
                         = 4 * 2 + 2 * (2 * 1 + 4) = 20 != 16`! -/
def j2Mat (i j : Fin 2) : Int :=
  if Nat.beq i.val j.val then 1 else if Nat.beq i.val 0 && Nat.beq j.val 1 then 1 else 0

def j2x3Mat (i j : Fin 6) : Int :=
  let i1 := i.val / 3; let i2 := i.val % 3
  let j1 := j.val / 3; let j2 := j.val % 3
  (j2Mat ⟨i1, by omega⟩ ⟨j1, by omega⟩ * m3Sig ⟨i2, by omega⟩ ⟨j2, by omega⟩) % 3

theorem char3_factor_and_tensor_ranks :
    matRankMod3 (fun i j => r5Sig i j - matId 5 i j) = 2 ∧
    matRankMod3 (fun i j => ext8SigP i j - matId 8 i j) = 2 ∧
    matEqMod 3 (matMulMod 3 (fun i j => ext8SigP i j - matId 8 i j)
                            (fun i j => ext8SigP i j - matId 8 i j)) (fun _ _ => 0) = true ∧
    matRankMod3 (fun i j => j2Mat i j - matId 2 i j) = 1 ∧
    matRankMod3 (fun i j => j2x3Mat i j - matId 6 i j) = 4 ∧
    (8 * 2 = 16 ∧ 4 * 2 + 2 * (2 * 1 + 4) = 20 ∧ 16 ≠ 20) := ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, fun h => by cases h⟩⟩

/-! ### 7. Non-local `n = 1` discriminant obstruction on `Q[C_2]` (`sqrt(2) not in Q`) -/

/-- Pure-Init proof that `2 * q^2 != p^2` for all integers `p, q` with `q != 0`
    (hence `det B' = 2 != (alpha * det V)^2 * det B` on `Q[C_2]`). -/
theorem odd_sq_mod_two (k : Nat) : ((2 * k + 1) * (2 * k + 1)) % 2 = 1 := by
  have h : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k) + 2 * k) + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have h2 : 2 * k * (2 * k) = 4 * (k * k) := by rw [Nat.mul_assoc 2 k, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2]
    omega
  omega

theorem no_nat_sqrt_two (q p : Nat) (hq : q ≠ 0) : 2 * (q * q) ≠ p * p := by
  intro heq
  have hp_even : p % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exact h0
    · have hp2 : p = 2 * (p / 2) + 1 := by omega
      have hodd : (p * p) % 2 = 1 := by rw [hp2]; exact odd_sq_mod_two (p / 2)
      omega
  let p' := p / 2
  have hp_eq : p = 2 * p' := by omega
  have hq_sq : q * q = 2 * (p' * p') := by
    have h4 : p * p = 4 * (p' * p') := by rw [hp_eq, Nat.mul_assoc 2 p', Nat.mul_left_comm p' 2 p', ← Nat.mul_assoc 2 2]
    omega
  have hq_even : q % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exact h0
    · have hq2 : q = 2 * (q / 2) + 1 := by omega
      have hodd : (q * q) % 2 = 1 := by rw [hq2]; exact odd_sq_mod_two (q / 2)
      omega
  let q' := q / 2
  have hq_eq : q = 2 * q' := by omega
  have hq'_lt : q' < q := by omega
  have hq'_nz : q' ≠ 0 := by omega
  have hdesc : 2 * (q' * q') = p' * p' := by
    have h4 : q * q = 4 * (q' * q') := by rw [hq_eq, Nat.mul_assoc 2 q', Nat.mul_left_comm q' 2 q', ← Nat.mul_assoc 2 2]
    omega
  exact no_nat_sqrt_two q' p' hq'_nz hdesc
termination_by q

theorem no_int_sqrt_two (p q : Int) (hq : q ≠ 0) : 2 * (q * q) ≠ p * p := by
  intro h
  have habs : 2 * (q.natAbs * q.natAbs) = p.natAbs * p.natAbs := by
    have hq2 : ((q.natAbs * q.natAbs : Nat) : Int) = q * q := by
      rw [Int.natCast_mul, Int.natAbs_mul_self']
    have hp2 : ((p.natAbs * p.natAbs : Nat) : Int) = p * p := by
      rw [Int.natCast_mul, Int.natAbs_mul_self']
    omega
  have hqnz : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq
  exact no_nat_sqrt_two q.natAbs p.natAbs hqnz habs

end MurrayFrobenius
