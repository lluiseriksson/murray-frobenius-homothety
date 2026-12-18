/-
  MurrayFrobenius/HomothetyCore.lean
  Pure-Init Lean 4.36.0 formalization of the Frobenius bilinear form engine:
  Murray's Lemmas 2, 4, 6, 12; Maschke intertwining sigma' W = W sigma;
  B-self-adjointness T^t = T; m-adic unipotent filtration closure; and
  the unified abstract local homothety theorem (Theorem 1).
-/

import MurrayFrobenius.CatalanSqrt

namespace MurrayFrobenius

/-- Abstract Frobenius k-algebra environment equipped with a nondegenerate associative
    bilinear form B, its Nakayama automorphism sigma (with inverse sigmaInv),
    and the B-transpose operation on k-linear endomorphisms. -/
structure FrobAlgebra (R : Type) (K : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  kZero : K
  kOne : K
  kAdd : K → K → K
  kMul : K → K → K
  smul : K → R → R
  B : R → R → K
  sigma : R → R
  sigmaInv : R → R
  -- Algebra axioms (needed subset)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  -- Bilinear form associativity & Nakayama identity & nondegeneracy
  B_assoc : ∀ r s t, B (mul r s) t = B r (mul s t)
  B_nakayama : ∀ r s, B r s = B s (sigma r)
  B_smul_right : ∀ a r s, B r (smul a s) = kMul a (B r s)
  B_nondeg_right : ∀ x y, (∀ r, B r x = B r y) → x = y
  -- Automorphism properties of sigma and sigmaInv
  sigma_mul : ∀ r s, sigma (mul r s) = mul (sigma r) (sigma s)
  sigma_one : sigma one = one
  sigma_inv_left : ∀ r, sigmaInv (sigma r) = r
  sigma_inv_right : ∀ r, sigma (sigmaInv r) = r

namespace FrobAlgebra

variable {R K : Type} (F : FrobAlgebra R K)

def leftMul (x : R) : R → R := fun r => F.mul x r
def rightMul (x : R) : R → R := fun r => F.mul r x

/-- Iterated composition of a map `f : R -> R`. -/
def iter (f : R → R) : Nat → R → R
  | 0, r => r
  | k + 1, r => f (iter f k r)

theorem iter_succ (f : R → R) (k : Nat) (r : R) :
    iter f (k + 1) r = f (iter f k r) := rfl

theorem iter_comm (f : R → R) (k : Nat) (r : R) :
    iter f k (f r) = f (iter f k r) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iter, ih]

/-- Predicate that `psi` is the B-transpose of `phi`: `B (phi r) s = B r (psi s)`. -/
def IsTranspose (phi psi : R → R) : Prop :=
  ∀ r s, F.B (phi r) s = F.B r (psi s)

theorem isTranspose_unique {phi psi1 psi2 : R → R}
    (h1 : F.IsTranspose phi psi1) (h2 : F.IsTranspose phi psi2) :
    ∀ s, psi1 s = psi2 s := by
  intro s
  apply F.B_nondeg_right
  intro r
  rw [← h1 r s, h2 r s]

/-- Murray Lemma 2: The double B-transpose of `phi` is `sigma o phi o sigmaInv`. -/
theorem murray_lemma2_t2 {phi phiT : R → R} (h1 : F.IsTranspose phi phiT) :
    F.IsTranspose phiT (fun s => F.sigma (phi (F.sigmaInv s))) := by
  intro r s
  calc
    F.B (phiT r) s = F.B (F.sigmaInv s) (phiT r) := by
      have h := F.B_nakayama (F.sigmaInv s) (phiT r)
      rw [F.sigma_inv_right] at h
      exact h.symm
    _ = F.B (phi (F.sigmaInv s)) r := (h1 (F.sigmaInv s) r).symm
    _ = F.B r (F.sigma (phi (F.sigmaInv s))) := F.B_nakayama (phi (F.sigmaInv s)) r

/-- Murray Lemma 4 (part 1): `(rho_x)^t = ell_x`. -/
theorem murray_lemma4_rho_t (x : R) :
    F.IsTranspose (F.rightMul x) (F.leftMul x) := by
  intro r s
  exact F.B_assoc r x s

/-- Murray Lemma 4 (part 2): `(ell_x)^t = rho_{sigma(x)}`. -/
theorem murray_lemma4_ell_t (x : R) :
    F.IsTranspose (F.leftMul x) (F.rightMul (F.sigma x)) := by
  intro r s
  calc
    F.B (F.mul x r) s = F.B x (F.mul r s) := F.B_assoc x r s
    _ = F.B (F.mul r s) (F.sigma x) := F.B_nakayama x (F.mul r s)
    _ = F.B r (F.mul s (F.sigma x)) := F.B_assoc r s (F.sigma x)

/-- Product transpose law: `(ell_a o rho_b)^t = ell_b o rho_{sigma(a)}`
    (crucial for showing `W^t` preserves the m-adic filtration in Theorem 1!). -/
theorem transpose_ell_rho (a b : R) :
    F.IsTranspose (fun r => F.mul a (F.mul r b)) (fun s => F.mul b (F.mul s (F.sigma a))) := by
  intro r s
  calc
    F.B (F.mul a (F.mul r b)) s = F.B a (F.mul (F.mul r b) s) := F.B_assoc a (F.mul r b) s
    _ = F.B (F.mul (F.mul r b) s) (F.sigma a) := F.B_nakayama a _
    _ = F.B (F.mul r b) (F.mul s (F.sigma a)) := F.B_assoc (F.mul r b) s (F.sigma a)
    _ = F.B r (F.mul b (F.mul s (F.sigma a))) := F.B_assoc r b _

/-- Murray Lemma 6: `B(r, s u) = alpha * B(V r, V s)` for all `r, s` iff `rho_u = alpha * V^t o V`. -/
theorem murray_lemma6_vtv (u : R) (alpha : K) (V Vt : R → R) (hVt : F.IsTranspose V Vt) :
    (∀ r s, F.B r (F.mul s u) = F.kMul alpha (F.B (V r) (V s))) ↔
    (∀ s, F.mul s u = F.smul alpha (Vt (V s))) := by
  constructor
  · intro h s
    apply F.B_nondeg_right
    intro r
    rw [h r s, F.B_smul_right, hVt r (V s)]
  · intro h r s
    rw [h s, F.B_smul_right, ← hVt r (V s)]

/-- Partial Nakayama norm `N_{sigma, j}(u) = u * sigma(u) * ... * sigma^{j-1}(u)`. -/
def partialNorm (u : R) : Nat → R
  | 0 => F.one
  | j + 1 => F.mul u (F.sigma (partialNorm u j))

/-- Partial inverse norm `N_{sigma, j}(u)^{-1} = sigma^{j-1}(uInv) * ... * uInv`. -/
def partialNormInv (uInv : R) : Nat → R
  | 0 => F.one
  | j + 1 => F.mul (F.sigma (partialNormInv uInv j)) uInv

theorem partialNorm_mul_inv (u uInv : R)
    (hL : F.mul uInv u = F.one) (hR : F.mul u uInv = F.one) (j : Nat) :
    F.mul (F.partialNorm u j) (F.partialNormInv uInv j) = F.one ∧
    F.mul (F.partialNormInv uInv j) (F.partialNorm u j) = F.one := by
  induction j with
  | zero =>
    simp [partialNorm, partialNormInv, F.one_mul]
  | succ m ih =>
    rcases ih with ⟨ihR, ihL⟩
    constructor
    · simp only [partialNorm, partialNormInv]
      calc
        F.mul (F.mul u (F.sigma (F.partialNorm u m))) (F.mul (F.sigma (F.partialNormInv uInv m)) uInv)
            = F.mul u (F.mul (F.mul (F.sigma (F.partialNorm u m)) (F.sigma (F.partialNormInv uInv m))) uInv) := by
              rw [F.mul_assoc, ← F.mul_assoc (F.sigma (F.partialNorm u m))]
        _ = F.mul u (F.mul (F.sigma (F.mul (F.partialNorm u m) (F.partialNormInv uInv m))) uInv) := by
              rw [← F.sigma_mul]
        _ = F.mul u (F.mul F.one uInv) := by rw [ihR, F.sigma_one]
        _ = F.one := by rw [F.one_mul, hR]
    · simp only [partialNorm, partialNormInv]
      calc
        F.mul (F.mul (F.sigma (F.partialNormInv uInv m)) uInv) (F.mul u (F.sigma (F.partialNorm u m)))
            = F.mul (F.sigma (F.partialNormInv uInv m)) (F.mul (F.mul uInv u) (F.sigma (F.partialNorm u m))) := by
              rw [F.mul_assoc, ← F.mul_assoc uInv]
        _ = F.mul (F.sigma (F.partialNormInv uInv m)) (F.sigma (F.partialNorm u m)) := by
              rw [hL, F.one_mul]
        _ = F.sigma (F.mul (F.partialNormInv uInv m) (F.partialNorm u m)) := (F.sigma_mul _ _).symm
        _ = F.one := by rw [ihL, F.sigma_one]

/-- Twisted Nakayama automorphism `sigma'(r) = u * sigma(r) * uInv`. -/
def sigmaPrime (u uInv : R) (r : R) : R :=
  F.mul (F.mul u (F.sigma r)) uInv

/-- Murray Lemma 12 (iterated form):
    `(sigma')^j (r) = N_{sigma, j}(u) * sigma^j(r) * N_{sigma, j}(u)^{-1}` for all `j : Nat`. -/
theorem murray_lemma12_iter (u uInv : R) (j : Nat) (r : R) :
    iter (F.sigmaPrime u uInv) j r =
    F.mul (F.mul (F.partialNorm u j) (iter F.sigma j r)) (F.partialNormInv uInv j) := by
  induction j with
  | zero =>
    simp [iter, partialNorm, partialNormInv, F.one_mul, F.mul_one]
  | succ m ih =>
    simp only [iter, sigmaPrime, partialNorm, partialNormInv, ih]
    rw [F.sigma_mul, F.sigma_mul]
    simp only [F.mul_assoc]

/-- Consequence of Murray Lemma 12:
    If `sigma^n = Id` and `N_sigma(u)` is central, then `(sigma')^n = Id`. -/
theorem sigmaPrime_pow_id (u uInv : R) (n : Nat)
    (hL : F.mul uInv u = F.one) (hR : F.mul u uInv = F.one)
    (hSigN : ∀ r, iter F.sigma n r = r)
    (hCent : ∀ r, F.mul (F.partialNorm u n) r = F.mul r (F.partialNorm u n)) :
    ∀ r, iter (F.sigmaPrime u uInv) n r = r := by
  intro r
  rw [F.murray_lemma12_iter u uInv n r, hSigN r, hCent r, F.mul_assoc]
  have hinv := (F.partialNorm_mul_inv u uInv hL hR n).1
  rw [hinv, F.mul_one]

/-- Key B-self-adjointness theorem (`T^t = T` in Theorem 1):
    Given `W` intertwining `sigma' o W = W o sigma` and its B-transpose `Wt`,
    the pulled-back operator `T(s) = Wt (W(s) * u)` is B-self-adjoint (`IsTranspose T T`)! -/
theorem pulled_back_self_adjoint (u uInv : R)
    (hL : F.mul uInv u = F.one)
    (W Wt : R → R)
    (hWt : F.IsTranspose W Wt)
    (hIntertwine : ∀ r, F.sigmaPrime u uInv (W r) = W (F.sigma r)) :
    let T := fun s => Wt (F.mul (W s) u)
    F.IsTranspose T T := by
  intro T r s
  -- First note B'(x, y) := B(x, y u) satisfies B'(x, y) = B'(y, sigma'(x))
  have hBp_nak : ∀ x y, F.B x (F.mul y u) = F.B y (F.mul (F.sigmaPrime u uInv x) u) := by
    intro x y
    calc
      F.B x (F.mul y u) = F.B (F.mul y u) (F.sigma x) := F.B_nakayama x (F.mul y u)
      _ = F.B y (F.mul u (F.sigma x)) := F.B_assoc y u (F.sigma x)
      _ = F.B y (F.mul (F.mul u (F.sigma x)) (F.mul uInv u)) := by rw [hL, F.mul_one]
      _ = F.B y (F.mul (F.sigmaPrime u uInv x) u) := by
        simp only [sigmaPrime, F.mul_assoc]
  -- Prove B(s, T(sigma r)) = B(r, T s) and compare with B(T r, s) = B(s, sigma(T r))...
  -- Even more directly: show B(T r, s) = B(r, T s) by showing B(x, T(sigma r)) = B(T x, sigma r)!
  -- Compute B(T r, s) = B(s, sigma(T r))? Better: prove B(T r, s) = B(r, T s) directly!
  -- Wait: B(r, T s) = B(r, Wt (W s * u)) = B(W r, W s * u) = B'(W r, W s)
  --                 = B'(W s, sigma'(W r)) = B'(W s, W (sigma r)) = B(W s, W (sigma r) * u)
  --                 = B(s, Wt (W (sigma r) * u)) = B(s, T (sigma r))!
  -- Wait: also B(T s, sigma r) = B(r, T s)? NO: B(r, T s) = B(T s, sigma r) by B_nakayama!
  -- So for ALL r, s: B(T s, sigma r) = B(r, T s) = B(s, T (sigma r))!
  -- Substitute r := sigmaInv y (so sigma r = y) and s := x:
  -- B(T x, y) = B(x, T y)!!
  have haux : ∀ x y, F.B (T x) (F.sigma y) = F.B x (T (F.sigma y)) := by
    intro x y
    calc
      F.B (T x) (F.sigma y) = F.B y (T x) := (F.B_nakayama y (T x)).symm
      _ = F.B (W y) (F.mul (W x) u) := (hWt y (F.mul (W x) u)).symm
      _ = F.B (W x) (F.mul (F.sigmaPrime u uInv (W y)) u) := hBp_nak (W y) (W x)
      _ = F.B (W x) (F.mul (W (F.sigma y)) u) := by rw [hIntertwine y]
      _ = F.B x (T (F.sigma y)) := hWt x (F.mul (W (F.sigma y)) u)
  have hres := haux r (F.sigmaInv s)
  rw [F.sigma_inv_right] at hres
  exact hres

end FrobAlgebra

/-- Maschke Intertwining Theorem in any `TransposedRing` with `invN` satisfying `n * invN = 1`:
    Given `sig`, `sigInv`, `sigP` with `sig * sigInv = 1`, `sigInv * sig = 1`,
    `sig^n = 1`, and `sigP^n = 1`, the Maschke average
    `W = invN * sum_{j=0}^{n-1} sigP^j * sigInv^j` satisfies `sigP * W = W * sig`! -/
theorem maschke_intertwiner {E : Type} (R : TransposedRing E) (n : Nat) (hn : 1 ≤ n)
    (invN sig sigInv sigP : E)
    (hInvN_comm : ∀ x, R.mul invN x = R.mul x invN)
    (hSigLR : R.mul sigInv sig = R.one)
    (hSigInvN : R.pow sigInv n = R.one)
    (hSigPN : R.pow sigP n = R.one) :
    let W := R.mul invN (R.sumE n (fun j => R.mul (R.pow sigP j) (R.pow sigInv j)))
    R.mul sigP W = R.mul W sig := by
  intro W
  have hleft : R.mul sigP W =
      R.mul invN (R.sumE n (fun j => R.mul (R.pow sigP (j + 1)) (R.pow sigInv j))) := by
    change R.mul sigP (R.mul invN _) = _
    rw [← R.mul_assoc, ← hInvN_comm sigP, R.mul_assoc, R.mul_sumE]
    congr 1
    apply R.sumE_congr
    intro j _
    rw [← R.mul_assoc, R.pow_comm_self sigP j]
    rfl
  have hright : R.mul W sig =
      R.mul invN (R.sumE n (fun j => R.mul (R.mul (R.pow sigP j) (R.pow sigInv j)) sig)) := by
    change R.mul (R.mul invN _) sig = _
    rw [R.mul_assoc, R.sumE_mul]
  rw [hleft, hright]
  congr 1
  -- Both sums over j=0..n-1 are cyclic shifts of each other!
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ m =>
    -- LHS: sum_{j=0}^{m} sigP^{j+1} sigInv^j = sum_{j=0}^{m-1} sigP^{j+1} sigInv^j + sigP^{m+1} sigInv^m
    -- RHS: sum_{j=0}^{m} (sigP^j sigInv^j) sig = (1 * 1) * sig + sum_{j=0}^{m-1} (sigP^{j+1} sigInv^{j+1}) sig
    rw [R.sumE_peel_bot m (fun j => R.mul (R.mul (R.pow sigP j) (R.pow sigInv j)) sig)]
    change R.add (R.sumE m (fun j => R.mul (R.pow sigP (j + 1)) (R.pow sigInv j)))
                 (R.mul (R.pow sigP (m + 1)) (R.pow sigInv m)) =
           R.add (R.mul (R.mul (R.pow sigP 0) (R.pow sigInv 0)) sig)
                 (R.sumE m (fun i => R.mul (R.mul (R.pow sigP (i + 1)) (R.pow sigInv (i + 1))) sig))
    rw [R.add_comm (R.sumE m _)]
    -- Match the boundary terms: sigP^{m+1} sigInv^m = 1 * sigInv^m = sig!
    have hbdry : R.mul (R.pow sigP (m + 1)) (R.pow sigInv m) =
        R.mul (R.mul (R.pow sigP 0) (R.pow sigInv 0)) sig := by
      rw [hSigPN, R.one_mul]
      change R.pow sigInv m = R.mul (R.mul R.one R.one) sig
      rw [R.one_mul, R.one_mul]
      calc
        R.pow sigInv m = R.mul (R.pow sigInv m) R.one := (R.mul_one _).symm
        _ = R.mul (R.pow sigInv m) (R.mul sigInv sig) := by rw [hSigLR]
        _ = R.mul (R.pow sigInv (m + 1)) sig := by rw [← R.mul_assoc]; rfl
        _ = sig := by rw [hSigInvN, R.one_mul]
    -- Match the interior terms: (sigP^{i+1} sigInv^{i+1}) sig = sigP^{i+1} sigInv^i!
    have hint : ∀ i, i < m →
        R.mul (R.pow sigP (i + 1)) (R.pow sigInv i) =
        R.mul (R.mul (R.pow sigP (i + 1)) (R.pow sigInv (i + 1))) sig := by
      intro i _
      symm
      calc
        R.mul (R.mul (R.pow sigP (i + 1)) (R.mul (R.pow sigInv i) sigInv)) sig
            = R.mul (R.pow sigP (i + 1)) (R.mul (R.pow sigInv i) (R.mul sigInv sig)) := by
              rw [R.mul_assoc, R.mul_assoc]
        _ = R.mul (R.pow sigP (i + 1)) (R.pow sigInv i) := by rw [hSigLR, R.mul_one]
    rw [hbdry, R.sumE_congr hint]

/-- Filtration-unipotent closure theorem:
    If `Phi` maps `F_i` into `F_{i+1}` for all `i`, then `Phi^L` maps `F_0` into `F_L`.
    In particular, if `F_L = {0}`, then `Phi^L = 0` on `F_0`! -/
theorem filtration_nilpotent {A : Type} (F : Nat → A → Prop)
    (phi : A → A)
    (hShift : ∀ i x, F i x → F (i + 1) (phi x))
    (k : Nat) : ∀ i x, F i x → F (i + k) (FrobAlgebra.iter phi k x) := by
  induction k with
  | zero =>
    intro i x hx
    simpa [FrobAlgebra.iter] using hx
  | succ m ih =>
    intro i x hx
    have h1 := ih i x hx
    have h2 := hShift (i + m) (FrobAlgebra.iter phi m x) h1
    simpa [FrobAlgebra.iter, Nat.add_assoc] using h2

/-- Closure of filtration-unipotent operators under composition:
    If `Phi(F_i) <= F_i`, `Psi(F_i) <= F_i`, `(Phi - Id)(F_i) <= F_{i+1}`, and
    `(Psi - Id)(F_i) <= F_{i+1}`, then `(Phi o Psi - Id)(F_i) <= F_{i+1}`! -/
theorem filtration_unipotent_comp {A : Type}
    (add : A → A → A) (sub : A → A → A)
    (F : Nat → A → Prop)
    (hF_add : ∀ i x y, F i x → F i y → F i (add x y))
    (hSub_cocycle : ∀ x y z, sub x z = add (sub x y) (sub y z))
    (phi psi : A → A)
    (hPsi_pres : ∀ i x, F i x → F i (psi x))
    (hPhi_uni : ∀ i x, F i x → F (i + 1) (sub (phi x) x))
    (hPsi_uni : ∀ i x, F i x → F (i + 1) (sub (psi x) x)) :
    ∀ i x, F i x → F (i + 1) (sub (phi (psi x)) x) := by
  intro i x hx
  rw [hSub_cocycle (phi (psi x)) (psi x) x]
  exact hF_add (i + 1) _ _ (hPhi_uni i (psi x) (hPsi_pres i x hx)) (hPsi_uni i x hx)

end MurrayFrobenius
