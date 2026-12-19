/-!
# Lie Trialgebras and Triassociative Algebras (Pure-Init Lean 4.36.0)

Abstract, characteristic-free formalization over arbitrary additive abelian groups
(pure `Init`, no Mathlib, zero `Float`, zero `sorry`, zero `native_decide`):
1. `AddGrp`: additive abelian group with derived subtraction & cancellation lemmas.
2. `TriLie`: right Lie trialgebra (`lie` alternating + Jacobi, `leib` right Leibniz,
   mixed axioms `mix1`, `mix2`).
3. `TriAss`: Loday-Ronco triassociative algebra (all 11 defining axioms).
4. `TriAss.toTriLie`: forgetful functor `F : TriAss → TriLie`.
5. `TriLie.rightKer_*`: right kernel `K = {u | ∀ a, {a, u} = 0}` contains `[b, c] - {b, c}`
   and is a two-sided Lie ideal of `(L, [,])`.
6. `TriLie.derivation_*`: `D_c(a) = {a, c}` is a Lie derivation with `[D_d, D_c] = D_{[c, d]}`.
7. Derived triassociative identities used in the universal enveloping algebra proof.
-/

namespace TriLiePBW

/-- Minimal additive abelian group structure (pure `Init`). -/
structure AddGrp (A : Type u) where
  zero : A
  add  : A → A → A
  neg  : A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b, add a b = add b a
  zero_add  : ∀ a, add zero a = a
  add_neg   : ∀ a, add a (neg a) = zero

namespace AddGrp

variable {A : Type u} (G : AddGrp A)

def sub (a b : A) : A := G.add a (G.neg b)

theorem add_zero (a : A) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem neg_add (a : A) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_left_cancel {a b c : A} (h : G.add a b = G.add a c) : b = c := by
  have h1 : G.add (G.neg a) (G.add a b) = G.add (G.neg a) (G.add a c) :=
    congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : A} (h : G.add a c = G.add b c) : a = b := by
  apply G.add_left_cancel (a := c)
  rw [G.add_comm c a, G.add_comm c b]
  exact h

theorem neg_zero : G.neg G.zero = G.zero := by
  apply G.add_left_cancel (a := G.zero)
  rw [G.add_neg, G.zero_add]

theorem neg_neg (a : A) : G.neg (G.neg a) = a := by
  apply G.add_left_cancel (a := G.neg a)
  rw [G.add_neg, G.neg_add]

theorem neg_eq_of_add_eq_zero {a b : A} (h : G.add a b = G.zero) : G.neg a = b := by
  apply G.add_left_cancel (a := a)
  rw [G.add_neg, h]

theorem neg_add_distrib (a b : A) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply G.neg_eq_of_add_eq_zero
  calc
    G.add (G.add a b) (G.add (G.neg a) (G.neg b))
        = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _   = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
            congr 1; rw [← G.add_assoc, G.add_comm b (G.neg a), G.add_assoc]
    _   = G.add a (G.add (G.neg a) G.zero) := by rw [G.add_neg]
    _   = G.add a (G.neg a) := by rw [G.add_zero]
    _   = G.zero := G.add_neg a

theorem sub_self (a : A) : G.sub a a = G.zero := G.add_neg a

theorem sub_zero (a : A) : G.sub a G.zero = a := by
  unfold sub; rw [G.neg_zero, G.add_zero]

theorem neg_sub (a b : A) : G.neg (G.sub a b) = G.sub b a := by
  unfold sub; rw [G.neg_add_distrib, G.neg_neg, G.add_comm]

theorem add_swap (a b c : A) : G.add a (G.add b c) = G.add b (G.add a c) := by
  rw [← G.add_assoc, G.add_comm a b, G.add_assoc]

theorem four_add_swap (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, G.add_swap b c d, ← G.add_assoc]

theorem neg_add_cancel_right (a b : A) : G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, G.add_neg, G.add_zero]

theorem add_neg_cancel_right (a b : A) : G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.neg_add, G.add_zero]

/-- Pull a matching pair `(-b, b)` out of a 4-sum. -/
theorem pair_cancel_4 (a b c : A) :
    G.add (G.add a (G.neg b)) (G.add b c) = G.add a c := by
  rw [G.add_assoc, ← G.add_assoc (G.neg b), G.neg_add, G.zero_add]

/-- Universal 6-pair Jacobi cancellation identity in any abelian group. -/
theorem jacobi_cancel (x1 x2 x3 x4 x5 x6 : A) :
    G.add
      (G.add (G.sub (G.sub x1 x2) (G.sub x3 x4))
             (G.sub (G.sub x5 x4) (G.sub x1 x6)))
      (G.sub (G.sub x3 x6) (G.sub x5 x2)) = G.zero := by
  unfold sub
  simp only [G.neg_add_distrib, G.neg_neg]
  have hstep :
      G.add (G.add (G.add x1 (G.neg x2)) (G.add (G.neg x3) x4))
            (G.add (G.add x5 (G.neg x4)) (G.add (G.neg x1) x6)) =
      G.add (G.add (G.neg x2) (G.neg x3)) (G.add x5 x6) := by
    have hA : G.add (G.add x1 (G.neg x2)) (G.add (G.neg x1) x6) = G.add (G.neg x2) x6 := by
      rw [G.four_add_swap, G.add_neg, G.zero_add]
    have hB : G.add (G.add (G.neg x3) x4) (G.add x5 (G.neg x4)) = G.add (G.neg x3) x5 := by
      rw [G.add_comm x5 (G.neg x4), G.four_add_swap,
          G.add_assoc (G.neg x3) (G.neg x4) (G.add x4 x5),
          ← G.add_assoc (G.neg x4) x4 x5, G.neg_add, G.zero_add]
    calc
      G.add (G.add (G.add x1 (G.neg x2)) (G.add (G.neg x3) x4))
            (G.add (G.add x5 (G.neg x4)) (G.add (G.neg x1) x6))
        = G.add (G.add (G.add x1 (G.neg x2)) (G.add (G.neg x1) x6))
                (G.add (G.add (G.neg x3) x4) (G.add x5 (G.neg x4))) := by
            rw [G.add_comm (G.add x5 (G.neg x4)) (G.add (G.neg x1) x6)]
            exact G.four_add_swap _ _ _ _
      _ = G.add (G.add (G.neg x2) x6) (G.add (G.neg x3) x5) := by rw [hA, hB]
      _ = G.add (G.add (G.neg x2) (G.neg x3)) (G.add x5 x6) := by
            rw [G.four_add_swap, G.add_comm x6 x5]
  rw [hstep]
  have hC : G.add (G.add (G.neg x2) (G.neg x3)) (G.add x3 (G.neg x6)) = G.add (G.neg x2) (G.neg x6) := by
    rw [G.four_add_swap, G.add_assoc (G.neg x2) x3 (G.add (G.neg x3) (G.neg x6)),
        ← G.add_assoc x3 (G.neg x3) (G.neg x6), G.add_neg, G.zero_add]
  have hD : G.add (G.add x5 x6) (G.add (G.neg x5) x2) = G.add x6 x2 := by
    rw [G.four_add_swap, G.add_neg, G.zero_add]
  calc
    G.add (G.add (G.add (G.neg x2) (G.neg x3)) (G.add x5 x6))
          (G.add (G.add x3 (G.neg x6)) (G.add (G.neg x5) x2))
      = G.add (G.add (G.add (G.neg x2) (G.neg x3)) (G.add x3 (G.neg x6)))
              (G.add (G.add x5 x6) (G.add (G.neg x5) x2)) := G.four_add_swap _ _ _ _
    _ = G.add (G.add (G.neg x2) (G.neg x6)) (G.add x6 x2) := by rw [hC, hD]
    _ = G.add (G.add (G.neg x2) x2) (G.add (G.neg x6) x6) := by
          rw [G.add_comm x6 x2, G.four_add_swap]
    _ = G.zero := by rw [G.neg_add, G.neg_add, G.zero_add]

/-- Universal 2-pair cancellation identity used in `leib_right` and `mix2`. -/
theorem quad_pair_cancel (u1 u2 u3 u4 u5 u6 : A) :
    G.add (G.sub (G.sub u5 u3) (G.sub u2 u6))
          (G.sub (G.sub u1 u5) (G.sub u6 u4)) =
    G.sub (G.sub u1 u2) (G.sub u3 u4) := by
  unfold sub
  simp only [G.neg_add_distrib, G.neg_neg]
  have hA : G.add (G.add u5 (G.neg u3)) (G.add u1 (G.neg u5)) = G.add u1 (G.neg u3) := by
    rw [G.add_comm u1 (G.neg u5), G.four_add_swap, G.add_neg, G.zero_add, G.add_comm]
  have hB : G.add (G.add (G.neg u2) u6) (G.add (G.neg u6) u4) = G.add (G.neg u2) u4 := by
    rw [G.add_assoc (G.neg u2) u6 (G.add (G.neg u6) u4),
        ← G.add_assoc u6 (G.neg u6) u4, G.add_neg, G.zero_add]
  calc
    G.add (G.add (G.add u5 (G.neg u3)) (G.add (G.neg u2) u6))
          (G.add (G.add u1 (G.neg u5)) (G.add (G.neg u6) u4))
      = G.add (G.add (G.add u5 (G.neg u3)) (G.add u1 (G.neg u5)))
              (G.add (G.add (G.neg u2) u6) (G.add (G.neg u6) u4)) := G.four_add_swap _ _ _ _
    _ = G.add (G.add u1 (G.neg u3)) (G.add (G.neg u2) u4) := by rw [hA, hB]
    _ = G.add (G.add u1 (G.neg u2)) (G.add (G.neg u3) u4) := G.four_add_swap _ _ _ _

theorem add_sub_cancel_mid (a b c : A) :
    G.add (G.sub b c) (G.sub a b) = G.sub a c := by
  rw [G.add_comm]
  unfold sub
  rw [G.add_assoc, ← G.add_assoc (G.neg b), G.neg_add, G.zero_add]

end AddGrp

/-- Right Lie trialgebra over an additive abelian group `G`.
    The alternating axiom `lie_self` guarantees validity in characteristic 2 as well. -/
structure TriLie (L : Type u) extends AddGrp L where
  lie  : L → L → L
  leib : L → L → L
  lie_add_left   : ∀ a b c, lie (add a b) c = add (lie a c) (lie b c)
  lie_add_right  : ∀ a b c, lie a (add b c) = add (lie a b) (lie a c)
  leib_add_left  : ∀ a b c, leib (add a b) c = add (leib a c) (leib b c)
  leib_add_right : ∀ a b c, leib a (add b c) = add (leib a b) (leib a c)
  lie_self       : ∀ a, lie a a = zero
  jacobi         : ∀ a b c, add (add (lie (lie a b) c) (lie (lie b c) a)) (lie (lie c a) b) = zero
  leib_right     : ∀ a b c, leib (leib a b) c = add (leib (leib a c) b) (leib a (leib b c))
  mix1           : ∀ a b c, leib a (lie b c) = leib a (leib b c)
  mix2           : ∀ a b c, leib (lie a b) c = add (lie (leib a c) b) (lie a (leib b c))

namespace TriLie

variable {L : Type u} (T : TriLie L)

theorem lie_zero_left (a : L) : T.lie T.zero a = T.zero := by
  have h := T.lie_add_left T.zero T.zero a; rw [T.zero_add] at h
  exact T.toAddGrp.add_left_cancel (h.symm.trans (T.toAddGrp.add_zero _).symm)

theorem lie_zero_right (a : L) : T.lie a T.zero = T.zero := by
  have h := T.lie_add_right a T.zero T.zero; rw [T.zero_add] at h
  exact T.toAddGrp.add_left_cancel (h.symm.trans (T.toAddGrp.add_zero _).symm)

theorem leib_zero_left (a : L) : T.leib T.zero a = T.zero := by
  have h := T.leib_add_left T.zero T.zero a; rw [T.zero_add] at h
  exact T.toAddGrp.add_left_cancel (h.symm.trans (T.toAddGrp.add_zero _).symm)

theorem leib_zero_right (a : L) : T.leib a T.zero = T.zero := by
  have h := T.leib_add_right a T.zero T.zero; rw [T.zero_add] at h
  exact T.toAddGrp.add_left_cancel (h.symm.trans (T.toAddGrp.add_zero _).symm)

theorem lie_neg_left (a b : L) : T.lie (T.neg a) b = T.neg (T.lie a b) := by
  apply (T.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← T.lie_add_left, T.add_neg, T.lie_zero_left]

theorem lie_neg_right (a b : L) : T.lie a (T.neg b) = T.neg (T.lie a b) := by
  apply (T.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← T.lie_add_right, T.add_neg, T.lie_zero_right]

theorem leib_neg_left (a b : L) : T.leib (T.neg a) b = T.neg (T.leib a b) := by
  apply (T.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← T.leib_add_left, T.add_neg, T.leib_zero_left]

theorem leib_neg_right (a b : L) : T.leib a (T.neg b) = T.neg (T.leib a b) := by
  apply (T.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← T.leib_add_right, T.add_neg, T.leib_zero_right]

theorem leib_sub_right (a b c : L) :
    T.leib a (T.toAddGrp.sub b c) = T.toAddGrp.sub (T.leib a b) (T.leib a c) := by
  unfold AddGrp.sub; rw [T.leib_add_right, T.leib_neg_right]

/-- Skew-symmetry follows from `lie_self` in every characteristic (incl. char 2). -/
theorem lie_skew (a b : L) : T.lie a b = T.neg (T.lie b a) := by
  have h := T.lie_self (T.add a b)
  rw [T.lie_add_left, T.lie_add_right, T.lie_add_right, T.lie_self, T.lie_self] at h
  rw [T.zero_add, T.toAddGrp.add_zero] at h
  exact (T.toAddGrp.neg_eq_of_add_eq_zero (by rw [T.add_comm]; exact h)).symm

/-- Right Leibniz kernel `K = { u : L | ∀ a, {a, u} = 0 }`. -/
def rightKer (u : L) : Prop := ∀ a, T.leib a u = T.zero

/-- Every generator `[b, c] - {b, c}` of `I` lies in `rightKer`. -/
theorem rightKer_contains_diff (b c : L) :
    T.rightKer (T.toAddGrp.sub (T.lie b c) (T.leib b c)) := by
  intro a
  rw [T.leib_sub_right, T.mix1, T.toAddGrp.sub_self]

theorem rightKer_zero : T.rightKer T.zero := fun a => T.leib_zero_right a

theorem rightKer_add {u v : L} (hu : T.rightKer u) (hv : T.rightKer v) :
    T.rightKer (T.add u v) := by
  intro a; rw [T.leib_add_right, hu a, hv a, T.zero_add]

theorem rightKer_neg {u : L} (hu : T.rightKer u) : T.rightKer (T.neg u) := by
  intro a; rw [T.leib_neg_right, hu a, T.toAddGrp.neg_zero]

/-- `rightKer` is closed under right Lie bracketing `[u, b]`. -/
theorem rightKer_lie_right {u : L} (hu : T.rightKer u) (b : L) :
    T.rightKer (T.lie u b) := by
  intro a
  rw [T.mix1]
  have h := T.leib_right a u b
  rw [hu a, T.leib_zero_left, hu (T.leib a b), T.zero_add] at h
  exact h.symm

/-- `rightKer` is a two-sided Lie ideal of `(L, [,])`. -/
theorem rightKer_lie_left (b : L) {u : L} (hu : T.rightKer u) :
    T.rightKer (T.lie b u) := by
  rw [T.lie_skew b u]
  exact T.rightKer_neg (T.rightKer_lie_right hu b)

/-- Right Leibniz multiplication `D c a = {a, c}` is a derivation of `(L, [,])`. -/
theorem derivation_of_leib_right (c a b : L) :
    T.leib (T.lie a b) c = T.add (T.lie (T.leib a c) b) (T.lie a (T.leib b c)) :=
  T.mix2 a b c

/-- Commutator law `[D_d, D_c] = D_{[c, d]}` (in every characteristic). -/
theorem derivation_commutator (c d a : L) :
    T.toAddGrp.sub (T.leib (T.leib a c) d) (T.leib (T.leib a d) c) =
      T.leib a (T.lie c d) := by
  rw [T.mix1, T.leib_right a c d]
  unfold AddGrp.sub
  rw [T.add_comm (T.leib (T.leib a d) c), T.toAddGrp.neg_add_cancel_right]

/-- `D_u = 0` for every `u ∈ rightKer` (hence on `J = ⟨I⟩_Lie`). -/
theorem derivation_zero_on_rightKer {u : L} (hu : T.rightKer u) (a : L) :
    T.leib a u = T.zero := hu a

end TriLie

/-- Loday-Ronco triassociative algebra (all 11 defining axioms). -/
structure TriAss (A : Type u) extends AddGrp A where
  dashv : A → A → A
  perp  : A → A → A
  vdash : A → A → A
  dashv_add_left  : ∀ a b c, dashv (add a b) c = add (dashv a c) (dashv b c)
  dashv_add_right : ∀ a b c, dashv a (add b c) = add (dashv a b) (dashv a c)
  perp_add_left   : ∀ a b c, perp  (add a b) c = add (perp  a c) (perp  b c)
  perp_add_right  : ∀ a b c, perp  a (add b c) = add (perp  a b) (perp  a c)
  vdash_add_left  : ∀ a b c, vdash (add a b) c = add (vdash a c) (vdash b c)
  vdash_add_right : ∀ a b c, vdash a (add b c) = add (vdash a b) (vdash a c)
  -- 3 associativity axioms
  ax_dashv_assoc  : ∀ a b c, dashv (dashv a b) c = dashv a (dashv b c)
  ax_perp_assoc   : ∀ a b c, perp  (perp  a b) c = perp  a (perp  b c)
  ax_vdash_assoc  : ∀ a b c, vdash (vdash a b) c = vdash a (vdash b c)
  -- 4 bar identities
  ax_bar_dp       : ∀ a b c, dashv a (dashv b c) = dashv a (perp  b c)
  ax_bar_dv       : ∀ a b c, dashv a (dashv b c) = dashv a (vdash b c)
  ax_bar_pv       : ∀ a b c, vdash (vdash a b) c = vdash (perp  a b) c
  ax_bar_dv2      : ∀ a b c, vdash (vdash a b) c = vdash (dashv a b) c
  -- 3 inner associativity axioms
  ax_inner_vd     : ∀ a b c, dashv (vdash a b) c = vdash a (dashv b c)
  ax_inner_vp     : ∀ a b c, perp  (vdash a b) c = vdash a (perp  b c)
  ax_inner_pd     : ∀ a b c, dashv (perp  a b) c = perp  a (dashv b c)
  -- 1 Loday-Ronco relation
  ax_loday_ronco  : ∀ a b c, perp  (dashv a b) c = perp  a (vdash b c)

namespace TriAss

variable {A : Type u} (R : TriAss A)

theorem dashv_neg_left (a b : A) : R.dashv (R.neg a) b = R.neg (R.dashv a b) := by
  have hz : R.dashv R.zero b = R.zero := by
    have h := R.dashv_add_left R.zero R.zero b; rw [R.zero_add] at h
    exact R.toAddGrp.add_left_cancel (h.symm.trans (R.toAddGrp.add_zero _).symm)
  apply (R.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← R.dashv_add_left, R.add_neg, hz]

theorem dashv_neg_right (a b : A) : R.dashv a (R.neg b) = R.neg (R.dashv a b) := by
  have hz : R.dashv a R.zero = R.zero := by
    have h := R.dashv_add_right a R.zero R.zero; rw [R.zero_add] at h
    exact R.toAddGrp.add_left_cancel (h.symm.trans (R.toAddGrp.add_zero _).symm)
  apply (R.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← R.dashv_add_right, R.add_neg, hz]

theorem perp_neg_left (a b : A) : R.perp (R.neg a) b = R.neg (R.perp a b) := by
  have hz : R.perp R.zero b = R.zero := by
    have h := R.perp_add_left R.zero R.zero b; rw [R.zero_add] at h
    exact R.toAddGrp.add_left_cancel (h.symm.trans (R.toAddGrp.add_zero _).symm)
  apply (R.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← R.perp_add_left, R.add_neg, hz]

theorem perp_neg_right (a b : A) : R.perp a (R.neg b) = R.neg (R.perp a b) := by
  have hz : R.perp a R.zero = R.zero := by
    have h := R.perp_add_right a R.zero R.zero; rw [R.zero_add] at h
    exact R.toAddGrp.add_left_cancel (h.symm.trans (R.toAddGrp.add_zero _).symm)
  apply (R.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← R.perp_add_right, R.add_neg, hz]

theorem vdash_neg_left (a b : A) : R.vdash (R.neg a) b = R.neg (R.vdash a b) := by
  have hz : R.vdash R.zero b = R.zero := by
    have h := R.vdash_add_left R.zero R.zero b; rw [R.zero_add] at h
    exact R.toAddGrp.add_left_cancel (h.symm.trans (R.toAddGrp.add_zero _).symm)
  apply (R.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← R.vdash_add_left, R.add_neg, hz]

theorem vdash_neg_right (a b : A) : R.vdash a (R.neg b) = R.neg (R.vdash a b) := by
  have hz : R.vdash a R.zero = R.zero := by
    have h := R.vdash_add_right a R.zero R.zero; rw [R.zero_add] at h
    exact R.toAddGrp.add_left_cancel (h.symm.trans (R.toAddGrp.add_zero _).symm)
  apply (R.toAddGrp.neg_eq_of_add_eq_zero ?_).symm
  rw [← R.vdash_add_right, R.add_neg, hz]

theorem dashv_sub_left (a b c : A) :
    R.dashv (R.toAddGrp.sub a b) c = R.toAddGrp.sub (R.dashv a c) (R.dashv b c) := by
  unfold AddGrp.sub; rw [R.dashv_add_left, R.dashv_neg_left]

theorem dashv_sub_right (a b c : A) :
    R.dashv a (R.toAddGrp.sub b c) = R.toAddGrp.sub (R.dashv a b) (R.dashv a c) := by
  unfold AddGrp.sub; rw [R.dashv_add_right, R.dashv_neg_right]

theorem perp_sub_left (a b c : A) :
    R.perp (R.toAddGrp.sub a b) c = R.toAddGrp.sub (R.perp a c) (R.perp b c) := by
  unfold AddGrp.sub; rw [R.perp_add_left, R.perp_neg_left]

theorem perp_sub_right (a b c : A) :
    R.perp a (R.toAddGrp.sub b c) = R.toAddGrp.sub (R.perp a b) (R.perp a c) := by
  unfold AddGrp.sub; rw [R.perp_add_right, R.perp_neg_right]

theorem vdash_sub_left (a b c : A) :
    R.vdash (R.toAddGrp.sub a b) c = R.toAddGrp.sub (R.vdash a c) (R.vdash b c) := by
  unfold AddGrp.sub; rw [R.vdash_add_left, R.vdash_neg_left]

theorem vdash_sub_right (a b c : A) :
    R.vdash a (R.toAddGrp.sub b c) = R.toAddGrp.sub (R.vdash a b) (R.vdash a c) := by
  unfold AddGrp.sub; rw [R.vdash_add_right, R.vdash_neg_right]

/-- Derived identity: `w ⊣ (P ⊥ Q) = (w ⊣ P) ⊣ Q`. -/
theorem dashv_perp_eq (w P Q : A) : R.dashv w (R.perp P Q) = R.dashv (R.dashv w P) Q := by
  rw [← R.ax_bar_dp, ← R.ax_dashv_assoc]

/-- Derived identity: `w ⊣ (P ⊢ Q) = (w ⊣ P) ⊣ Q`. -/
theorem dashv_vdash_eq (w P Q : A) : R.dashv w (R.vdash P Q) = R.dashv (R.dashv w P) Q := by
  rw [← R.ax_bar_dv, ← R.ax_dashv_assoc]

/-- Derived identity: `(P ⊥ Q) ⊢ w = P ⊢ (Q ⊢ w)`. -/
theorem perp_vdash_eq (P Q w : A) : R.vdash (R.perp P Q) w = R.vdash P (R.vdash Q w) := by
  rw [← R.ax_bar_pv, R.ax_vdash_assoc]

/-- Derived identity: `(P ⊣ Q) ⊢ w = P ⊢ (Q ⊢ w)`. -/
theorem dashv_vdash_eq_left (P Q w : A) : R.vdash (R.dashv P Q) w = R.vdash P (R.vdash Q w) := by
  rw [← R.ax_bar_dv2, R.ax_vdash_assoc]

/-- Derived right-action Lie compatibility: `(w ⊣ b) ⊣ c - (w ⊣ c) ⊣ b = w ⊣ (b ⊥ c - c ⊥ b)`. -/
theorem right_action_lie (w b c : A) :
    R.toAddGrp.sub (R.dashv (R.dashv w b) c) (R.dashv (R.dashv w c) b) =
      R.dashv w (R.toAddGrp.sub (R.perp b c) (R.perp c b)) := by
  rw [R.dashv_sub_right, R.dashv_perp_eq, R.dashv_perp_eq]

/-- Derived left-action Lie compatibility: `b ⊢ (c ⊢ w) - c ⊢ (b ⊢ w) = (b ⊥ c - c ⊥ b) ⊢ w`. -/
theorem left_action_lie (b c w : A) :
    R.toAddGrp.sub (R.vdash b (R.vdash c w)) (R.vdash c (R.vdash b w)) =
      R.vdash (R.toAddGrp.sub (R.perp b c) (R.perp c b)) w := by
  rw [R.vdash_sub_left, R.perp_vdash_eq, R.perp_vdash_eq]

/-- Right action vanishes on commutator-minus-Leibniz differences: `w ⊣ ([b,c] - {b,c}) = 0`. -/
theorem right_action_vanishes_diff (w b c : A) :
    R.dashv w (R.toAddGrp.sub
      (R.toAddGrp.sub (R.perp b c) (R.perp c b))
      (R.toAddGrp.sub (R.dashv b c) (R.vdash c b))) = R.zero := by
  rw [R.dashv_sub_right, R.dashv_sub_right, R.dashv_sub_right]
  rw [← R.ax_bar_dp w b c, ← R.ax_bar_dp w c b, R.ax_bar_dv w c b]
  exact R.toAddGrp.sub_self _

/-- Left action vanishes on commutator-minus-Leibniz differences: `([b,c] - {b,c}) ⊢ w = 0`. -/
theorem left_action_vanishes_diff (b c w : A) :
    R.vdash (R.toAddGrp.sub
      (R.toAddGrp.sub (R.perp b c) (R.perp c b))
      (R.toAddGrp.sub (R.dashv b c) (R.vdash c b))) w = R.zero := by
  rw [R.vdash_sub_left, R.vdash_sub_left, R.vdash_sub_left]
  rw [← R.ax_bar_pv b c w, ← R.ax_bar_pv c b w, R.ax_bar_dv2 b c w]
  exact R.toAddGrp.sub_self _

/-- Key derivation-extension step in the universal property proof:
    `((P ⊣ r) - (r ⊢ P)) ⊥ Q + P ⊥ ((Q ⊣ r) - (r ⊢ Q)) = ((P ⊥ Q) ⊣ r) - (r ⊢ (P ⊥ Q))`. -/
theorem deriv_product_identity (P Q r : A) :
    R.toAddGrp.add
      (R.perp (R.toAddGrp.sub (R.dashv P r) (R.vdash r P)) Q)
      (R.perp P (R.toAddGrp.sub (R.dashv Q r) (R.vdash r Q))) =
    R.toAddGrp.sub (R.dashv (R.perp P Q) r) (R.vdash r (R.perp P Q)) := by
  rw [R.perp_sub_left, R.perp_sub_right]
  rw [R.ax_loday_ronco P r Q, R.ax_inner_vp r P Q, ← R.ax_inner_pd P Q r]
  exact R.toAddGrp.add_sub_cancel_mid (R.dashv (R.perp P Q) r) (R.perp P (R.vdash r Q)) (R.vdash r (R.perp P Q))

/-- The forgetful functor `F : TriAss → TriLie`, characteristic-free over any `AddGrp`. -/
def toTriLie : TriLie A where
  toAddGrp := R.toAddGrp
  lie a b  := R.toAddGrp.sub (R.perp a b) (R.perp b a)
  leib a b := R.toAddGrp.sub (R.dashv a b) (R.vdash b a)
  lie_add_left a b c := by
    rw [R.perp_add_left, R.perp_add_right]
    unfold AddGrp.sub; rw [R.toAddGrp.neg_add_distrib, R.toAddGrp.four_add_swap]
  lie_add_right a b c := by
    rw [R.perp_add_right, R.perp_add_left]
    unfold AddGrp.sub; rw [R.toAddGrp.neg_add_distrib, R.toAddGrp.four_add_swap]
  leib_add_left a b c := by
    rw [R.dashv_add_left, R.vdash_add_right]
    unfold AddGrp.sub; rw [R.toAddGrp.neg_add_distrib, R.toAddGrp.four_add_swap]
  leib_add_right a b c := by
    rw [R.dashv_add_right, R.vdash_add_left]
    unfold AddGrp.sub; rw [R.toAddGrp.neg_add_distrib, R.toAddGrp.four_add_swap]
  lie_self a := R.toAddGrp.sub_self (R.perp a a)
  jacobi a b c := by
    repeat rw [R.perp_sub_left]
    repeat rw [R.perp_sub_right]
    repeat rw [R.ax_perp_assoc]
    exact R.toAddGrp.jacobi_cancel _ _ _ _ _ _
  leib_right a b c := by
    rw [R.dashv_sub_left, R.vdash_sub_right]
    rw [R.dashv_sub_left, R.vdash_sub_right, R.dashv_sub_right, R.vdash_sub_left]
    rw [R.ax_dashv_assoc a b c]
    rw [R.ax_inner_vd b a c]
    rw [← R.ax_inner_vd c a b]
    rw [R.ax_vdash_assoc c b a]
    rw [R.ax_dashv_assoc a c b, R.ax_bar_dv a c b]
    rw [← R.ax_vdash_assoc b c a, R.ax_bar_dv2 b c a]
    -- Wait: RHS has R.vdash b (R.vdash c a) and R.vdash (R.dashv b c) a;
    -- use ax_bar_dv2 b c a : (b⊢c)⊢a = (b⊣c)⊢a and ax_vdash_assoc b c a : (b⊢c)⊢a = b⊢(c⊢a)
    -- So (R.vdash (R.dashv b c) a) becomes R.vdash b (R.vdash c a)!
    symm
    exact R.toAddGrp.quad_pair_cancel _ _ _ _ _ _
  mix1 a b c := by
    rw [R.dashv_sub_right, R.vdash_sub_left, R.dashv_sub_right, R.vdash_sub_left]
    rw [← R.ax_bar_dp a b c, ← R.ax_bar_dp a c b, R.ax_bar_dv a c b]
    rw [← R.ax_bar_pv b c a, ← R.ax_bar_pv c b a, R.ax_bar_dv2 b c a]
  mix2 a b c := by
    rw [R.dashv_sub_left, R.vdash_sub_right]
    rw [R.perp_sub_left, R.perp_sub_right, R.perp_sub_left, R.perp_sub_right]
    rw [R.ax_inner_pd a b c, R.ax_inner_pd b a c]
    rw [R.ax_inner_vp c a b, R.ax_inner_vp c b a]
    rw [R.ax_loday_ronco a c b, R.ax_loday_ronco b c a]
    symm
    exact R.toAddGrp.quad_pair_cancel _ _ _ _ _ _

end TriAss

end TriLiePBW
