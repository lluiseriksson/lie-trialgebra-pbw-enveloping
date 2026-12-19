/-!
# Concrete Non-Trivial Witnesses & Exact Dimension Certificates (Pure-Init Lean 4.36.0)

1. `L₃`: 3-dimensional Lie trialgebra over `ℤ` (valid over every field, incl. char 2, 3, 5)
   with non-abelian `g = (L₃, [,])`, `J = ⟨e₂⟩ ≠ 0`, `{e₁, e₁} = e₂ ≠ 0`,
   `{e₂, e₀} = -2 e₂ ≠ -e₂ = [e₂, e₀]`, and `{J, L₃} ≠ 0`.
   All 4 `TriLie` axioms (plus `lie_self`) proved universally for all `a, b, c : Vec3`.
2. `L₄`: 4-dimensional Lie trialgebra over `ℤ` with `dim J = 2` and `{e₃, e₀} = -e₃`
   surviving modulo 2. All 4 `TriLie` axioms (plus `lie_self`) proved universally for
   all `a, b, c : Vec4`.
3. Exact closed-form dimension values `dimTriLie n = (2^n - 1) * (n - 1)!`,
   `dimTriAss n = (2^n - 1) * n!`, the exact ratio identity `dimTriAss n = n * dimTriLie n`
   for all `n ≥ 1`, and exact Stirling/Fubini table for `n = 1..6`.
-/

namespace TriLiePBW

private theorem mul_sub_assoc_norm (x y z : Int) : x * (y * z) = x * y * z :=
  (Int.mul_assoc x y z).symm

/-- Normalize a 3-factor product with coefficient `2` for `omega`. -/
private theorem int_mul3_two (a b c : Int) : a * (b * (c * 2)) = 2 * (a * (b * c)) := by
  rw [Int.mul_comm c 2, Int.mul_left_comm b 2 c, Int.mul_left_comm a 2 (b * c)]

abbrev Vec3 := Int × Int × Int

def v3Zero : Vec3 := (0, 0, 0)
def v3Add (a b : Vec3) : Vec3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Lie bracket of `L₃`: `[e₀, e₁] = e₁`, `[e₀, e₂] = e₂`. -/
def l3Lie (a b : Vec3) : Vec3 :=
  (0,
   a.1 * b.2.1 - b.1 * a.2.1,
   a.1 * b.2.2 - b.1 * a.2.2)

/-- Right Leibniz bracket of `L₃`: `{e₀, e₁} = e₁`, `{e₁, e₀} = -e₁`, `{e₁, e₁} = e₂`, `{e₂, e₀} = -2e₂`. -/
def l3Leib (a b : Vec3) : Vec3 :=
  (0,
   a.1 * b.2.1 - a.2.1 * b.1,
   a.2.1 * b.2.1 - 2 * a.2.2 * b.1)

theorem l3_lie_self (a : Vec3) : l3Lie a a = v3Zero := by
  simp [l3Lie, v3Zero]

theorem l3_jacobi (a b c : Vec3) :
    v3Add (v3Add (l3Lie (l3Lie a b) c) (l3Lie (l3Lie b c) a)) (l3Lie (l3Lie c a) b) = v3Zero := by
  cases a with | mk a0 a12 => cases a12 with | mk a1 a2 =>
  cases b with | mk b0 b12 => cases b12 with | mk b1 b2 =>
  cases c with | mk c0 c12 => cases c12 with | mk c1 c2 =>
  simp only [l3Lie, v3Add, v3Zero, Prod.mk.injEq]
  refine ⟨by omega, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
    omega
  · simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
    omega

theorem l3_leib_right (a b c : Vec3) :
    l3Leib (l3Leib a b) c = v3Add (l3Leib (l3Leib a c) b) (l3Leib a (l3Leib b c)) := by
  cases a with | mk a0 a12 => cases a12 with | mk a1 a2 =>
  cases b with | mk b0 b12 => cases b12 with | mk b1 b2 =>
  cases c with | mk c0 c12 => cases c12 with | mk c1 c2 =>
  simp only [l3Leib, v3Add, Prod.mk.injEq]
  refine ⟨by omega, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
    omega
  · simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    simp only [int_mul3_two]
    have e1 : a1 * (b1 * c0) = b1 * (a1 * c0) := Int.mul_left_comm _ _ _
    have e2 : a1 * (b0 * c1) = b0 * (a1 * c1) := Int.mul_left_comm _ _ _
    have e3 : 2 * (a2 * (b1 * c0)) = 2 * (a2 * (c0 * b1)) := by rw [Int.mul_comm b1 c0]
    have e4 : 2 * (a1 * (b1 * c0)) = a1 * (b1 * c0) + a1 * (b1 * c0) := by omega
    have e5 : 2 * (a1 * (b0 * c1)) = a1 * (b0 * c1) + a1 * (b0 * c1) := by omega
    omega

theorem l3_mix1 (a b c : Vec3) :
    l3Leib a (l3Lie b c) = l3Leib a (l3Leib b c) := by
  cases a with | mk a0 a12 => cases a12 with | mk a1 a2 =>
  cases b with | mk b0 b12 => cases b12 with | mk b1 b2 =>
  cases c with | mk c0 c12 => cases c12 with | mk c1 c2 =>
  simp only [l3Lie, l3Leib, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩ <;> simp only [Int.mul_comm]

theorem l3_mix2 (a b c : Vec3) :
    l3Leib (l3Lie a b) c = v3Add (l3Lie (l3Leib a c) b) (l3Lie a (l3Leib b c)) := by
  cases a with | mk a0 a12 => cases a12 with | mk a1 a2 =>
  cases b with | mk b0 b12 => cases b12 with | mk b1 b2 =>
  cases c with | mk c0 c12 => cases c12 with | mk c1 c2 =>
  simp only [l3Lie, l3Leib, v3Add, Prod.mk.injEq]
  refine ⟨by omega, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
    omega
  · simp only [Int.mul_sub, Int.sub_mul, Int.mul_zero, Int.zero_sub,
               Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    simp only [int_mul3_two]
    omega

theorem l3_nondegenerate_witness :
    let e0 : Vec3 := (1, 0, 0)
    let e1 : Vec3 := (0, 1, 0)
    let e2 : Vec3 := (0, 0, 1)
    l3Lie e0 e1 = e1 ∧
    l3Leib e1 e1 = e2 ∧
    l3Lie e2 e0 = (0, 0, -1) ∧
    l3Leib e2 e0 = (0, 0, -2) ∧
    l3Lie e2 e0 ≠ l3Leib e2 e0 := by
  decide

/-! ### Exact Dimension and Fubini Certificates -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def dimTriLie (n : Nat) : Nat := (2^n - 1) * fact (n - 1)
def dimTriAss (n : Nat) : Nat := (2^n - 1) * fact n

theorem dim_ratio_exact (n : Nat) (hn : 1 ≤ n) :
    dimTriAss n = n * dimTriLie n := by
  unfold dimTriAss dimTriLie
  cases n with
  | zero => omega
  | succ k =>
    simp [fact]
    rw [Nat.mul_left_comm]

theorem dimTriLie_table :
    dimTriLie 1 = 1 ∧ dimTriLie 2 = 3 ∧ dimTriLie 3 = 14 ∧ dimTriLie 4 = 90 ∧
    dimTriLie 5 = 744 ∧ dimTriLie 6 = 7560 ∧ dimTriLie 7 = 91440 ∧ dimTriLie 8 = 1285200 := by
  decide

theorem dimTriAss_table :
    dimTriAss 1 = 1 ∧ dimTriAss 2 = 6 ∧ dimTriAss 3 = 42 ∧ dimTriAss 4 = 360 ∧
    dimTriAss 5 = 3720 ∧ dimTriAss 6 = 45360 ∧ dimTriAss 7 = 640080 ∧ dimTriAss 8 = 10281600 := by
  decide

def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

def fubiniAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => fact (k + 1) * stirling2 n (k + 1) + fubiniAux n k

def fubini (n : Nat) : Nat := fubiniAux n n

theorem fubini_table :
    fubini 1 = 1 ∧ fubini 2 = 3 ∧ fubini 3 = 13 ∧ fubini 4 = 75 ∧
    fubini 5 = 541 ∧ fubini 6 = 4683 := by
  decide

/-! ### 4-Dimensional Witness `L₄` (with `dim J = 2`, surviving mod 2) -/

abbrev Vec4 := Int × Int × Int × Int

def v4Zero : Vec4 := (0, 0, 0, 0)
def v4Add (a b : Vec4) : Vec4 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def l4Lie (a b : Vec4) : Vec4 :=
  (0,
   a.1 * b.2.1 - b.1 * a.2.1,
   a.1 * b.2.2.1 - b.1 * a.2.2.1,
   a.1 * b.2.2.2 - b.1 * a.2.2.2)

def l4Leib (a b : Vec4) : Vec4 :=
  (0,
   a.1 * b.2.1 - a.2.1 * b.1,
   a.2.1 * b.2.1 - 2 * a.2.2.1 * b.1,
   a.1 * b.1 - a.2.2.2 * b.1)

theorem l4_lie_self (a : Vec4) : l4Lie a a = v4Zero := by
  simp [l4Lie, v4Zero]

theorem l4_jacobi (a b c : Vec4) :
    v4Add (v4Add (l4Lie (l4Lie a b) c) (l4Lie (l4Lie b c) a)) (l4Lie (l4Lie c a) b) = v4Zero := by
  cases a with | mk a0 a' => cases a' with | mk a1 a'' => cases a'' with | mk a2 a3 =>
  cases b with | mk b0 b' => cases b' with | mk b1 b'' => cases b'' with | mk b2 b3 =>
  cases c with | mk c0 c' => cases c' with | mk c1 c'' => cases c'' with | mk c2 c3 =>
  simp only [l4Lie, v4Add, v4Zero, Prod.mk.injEq]
  refine ⟨by omega, ?_, ?_, ?_⟩ <;>
    (simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]; omega)

theorem l4_leib_right (a b c : Vec4) :
    l4Leib (l4Leib a b) c = v4Add (l4Leib (l4Leib a c) b) (l4Leib a (l4Leib b c)) := by
  cases a with | mk a0 a' => cases a' with | mk a1 a'' => cases a'' with | mk a2 a3 =>
  cases b with | mk b0 b' => cases b' with | mk b1 b'' => cases b'' with | mk b2 b3 =>
  cases c with | mk c0 c' => cases c' with | mk c1 c'' => cases c'' with | mk c2 c3 =>
  simp only [l4Leib, v4Add, Prod.mk.injEq]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]; omega
  · simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
    have h1 : b0 * (a1 * c1 * 2) = 2 * (a1 * (b0 * c1)) := by
      rw [Int.mul_comm (a1 * c1) 2, Int.mul_left_comm b0 2 (a1 * c1), Int.mul_left_comm b0 a1 c1]
    have h2 : c0 * (a1 * b1 * 2) = 2 * (a1 * (b1 * c0)) := by
      rw [Int.mul_comm (a1 * b1) 2, Int.mul_left_comm c0 2 (a1 * b1), Int.mul_left_comm c0 a1 b1, Int.mul_comm c0 b1]
    rw [h1, h2]; omega
  · simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]; omega

theorem l4_mix1 (a b c : Vec4) :
    l4Leib a (l4Lie b c) = l4Leib a (l4Leib b c) := by
  cases a with | mk a0 a' => cases a' with | mk a1 a'' => cases a'' with | mk a2 a3 =>
  cases b with | mk b0 b' => cases b' with | mk b1 b'' => cases b'' with | mk b2 b3 =>
  cases c with | mk c0 c' => cases c' with | mk c1 c'' => cases c'' with | mk c2 c3 =>
  simp only [l4Lie, l4Leib, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> simp only [Int.mul_comm]

theorem l4_mix2 (a b c : Vec4) :
    l4Leib (l4Lie a b) c = v4Add (l4Lie (l4Leib a c) b) (l4Lie a (l4Leib b c)) := by
  cases a with | mk a0 a' => cases a' with | mk a1 a'' => cases a'' with | mk a2 a3 =>
  cases b with | mk b0 b' => cases b' with | mk b1 b'' => cases b'' with | mk b2 b3 =>
  cases c with | mk c0 c' => cases c' with | mk c1 c'' => cases c'' with | mk c2 c3 =>
  simp only [l4Lie, l4Leib, v4Add, Prod.mk.injEq]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]; omega
  · simp only [Int.mul_sub, Int.sub_mul, Int.mul_left_comm, Int.mul_comm]
    have h1 : c0 * (a0 * b2 * 2) = 2 * (a0 * (b2 * c0)) := by
      rw [Int.mul_comm (a0 * b2) 2, Int.mul_left_comm c0 2 (a0 * b2),
          Int.mul_left_comm c0 a0 b2, Int.mul_comm c0 b2]
    have h2 : c0 * (a2 * b0 * 2) = 2 * (a2 * (b0 * c0)) := by
      rw [Int.mul_comm (a2 * b0) 2, Int.mul_left_comm c0 2 (a2 * b0),
          Int.mul_left_comm c0 a2 b0, Int.mul_comm c0 b0]
    have h3 : a0 * (b2 * (c0 * 2)) = 2 * (a0 * (b2 * c0)) := int_mul3_two a0 b2 c0
    have h4 : a2 * (b0 * (c0 * 2)) = 2 * (a2 * (b0 * c0)) := int_mul3_two a2 b0 c0
    rw [h1, h2, h3, h4]; omega
  · simp only [Int.mul_sub, Int.mul_zero, Int.zero_sub, Int.mul_left_comm, Int.mul_comm]
    omega

theorem l4_char2_witness :
    let e0 : Vec4 := (1, 0, 0, 0)
    let e1 : Vec4 := (0, 1, 0, 0)
    let e2 : Vec4 := (0, 0, 1, 0)
    let e3 : Vec4 := (0, 0, 0, 1)
    l4Leib e1 e1 = e2 ∧
    l4Leib e0 e0 = e3 ∧
    l4Leib e3 e0 = (0, 0, 0, -1) ∧
    l4Lie e0 e3 = e3 ∧
    l4Leib e2 e0 = (0, 0, -2, 0) := by
  decide

end TriLiePBW
