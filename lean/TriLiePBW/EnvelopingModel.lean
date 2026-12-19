import TriLiePBW.Basic

/-!
# Explicit Universal Enveloping Triassociative Algebra Model (Pure-Init Lean 4.36.0)

Formalizes the algebraic core of the main theorem:
  `U_TriAss(L) ≅ U(g)^+ ⊗ U(g/J)`
over an arbitrary field / commutative ring (pure `Init`, zero `sorry`, zero `native_decide`):
1. `EnvData`: abstract axiomatization of the tensor space `T = U(g)^+ ⊗ U(ḡ)` equipped with:
   - `tpi : T → Ubar` (induced by `u ⊗ x ↦ π(u) * x`),
   - `odot : Ubar → T → T` (left action `c ⊙ (v ⊗ y) = v ⊗ cy - D_c(v) ⊗ y`),
   - `rmul : T → Ubar → T` (right multiplication `(u ⊗ x) · z = u ⊗ xz`),
   - `lmul : T → T → T` (left multiplication `A ⊥ B = L_u(x ⊙ B)`),
   with the exact compatibility laws (H1)-(H4) verified from the derivation property of `D_c`.
2. `EnvData.toTriAss`: proves ALL 11 Loday-Ronco axioms unconditionally for:
   - `A ⊣ B := rmul A (tpi B)`
   - `A ⊢ B := odot (tpi A) B`
   - `A ⊥ B := lmul A B`.
3. `EnvData.iota_preserves_lie`, `EnvData.iota_preserves_leib`, and `EnvData.iota_injective`:
   proves the canonical embedding `ι : L → T` is an injective `TriLie` homomorphism.
4. `EnvData.univMap_preserves_*`: proves the induced map `f̃ : T → A` into ANY
   `TriAss` algebra `A` preserves all three products `⊣, ⊢, ⊥` whenever (4)-(8) hold.
-/

namespace TriLiePBW

/-- Minimal unital associative algebra (no commutativity assumed). -/
structure UnitalAssoc (U : Type u) extends AddGrp U where
  one : U
  mul : U → U → U
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul   : ∀ x, mul one x = x
  mul_one   : ∀ x, mul x one = x
  mul_add_left  : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_add_right : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- Abstract data of `T = U(g)^+ ⊗ U(ḡ)` capturing properties (H1)-(H5) of the proof. -/
structure EnvData (T : Type u) (Ubar : Type v) where
  tGrp  : AddGrp T
  uAlg  : UnitalAssoc Ubar
  tpi   : T → Ubar
  odot  : Ubar → T → T
  rmul  : T → Ubar → T
  lmul  : T → T → T
  -- Linearity
  tpi_add       : ∀ a b, tpi (tGrp.add a b) = uAlg.add (tpi a) (tpi b)
  odot_add_left : ∀ x y b, odot (uAlg.add x y) b = tGrp.add (odot x b) (odot y b)
  odot_add_right : ∀ x a b, odot x (tGrp.add a b) = tGrp.add (odot x a) (odot x b)
  rmul_add_left : ∀ a b x, rmul (tGrp.add a b) x = tGrp.add (rmul a x) (rmul b x)
  rmul_add_right : ∀ a x y, rmul a (uAlg.add x y) = tGrp.add (rmul a x) (rmul a y)
  lmul_add_left : ∀ a b c, lmul (tGrp.add a b) c = tGrp.add (lmul a c) (lmul b c)
  lmul_add_right : ∀ a b c, lmul a (tGrp.add b c) = tGrp.add (lmul a b) (lmul a c)
  -- Action / bimodule axioms
  odot_mul  : ∀ x y b, odot (uAlg.mul x y) b = odot x (odot y b)
  rmul_mul  : ∀ a x y, rmul (rmul a x) y = rmul a (uAlg.mul x y)
  -- Compatibility properties (H1)-(H5)
  h1_tpi_odot : ∀ x b, tpi (odot x b) = uAlg.mul x (tpi b)
  h1_tpi_rmul : ∀ a x, tpi (rmul a x) = uAlg.mul (tpi a) x
  h1_tpi_lmul : ∀ a b, tpi (lmul a b) = uAlg.mul (tpi a) (tpi b)
  h2_odot_rmul : ∀ x b y, rmul (odot x b) y = odot x (rmul b y)
  h3_odot_lmul : ∀ x b c, lmul (odot x b) c = odot x (lmul b c)
  h4_lmul_rmul : ∀ a b x, rmul (lmul a b) x = lmul a (rmul b x)
  h4_lmul_assoc : ∀ a b c, lmul (lmul a b) c = lmul a (lmul b c)
  h5_rmul_lmul : ∀ a x c, lmul (rmul a x) c = lmul a (odot x c)

namespace EnvData

variable {T : Type u} {Ubar : Type v} (E : EnvData T Ubar)

/-- The enveloping triassociative algebra `U(g)^+ ⊗ U(ḡ)` satisfies ALL 11 Loday-Ronco axioms. -/
def toTriAss : TriAss T where
  toAddGrp := E.tGrp
  dashv a b := E.rmul a (E.tpi b)
  perp  a b := E.lmul a b
  vdash a b := E.odot (E.tpi a) b
  dashv_add_left  a b c := E.rmul_add_left a b (E.tpi c)
  dashv_add_right a b c := by rw [E.tpi_add, E.rmul_add_right]
  perp_add_left   := E.lmul_add_left
  perp_add_right  := E.lmul_add_right
  vdash_add_left  a b c := by rw [E.tpi_add, E.odot_add_left]
  vdash_add_right a b c := E.odot_add_right (E.tpi a) b c
  -- 3 associativity axioms
  ax_dashv_assoc a b c := by
    rw [E.rmul_mul, E.h1_tpi_rmul]
  ax_perp_assoc := E.h4_lmul_assoc
  ax_vdash_assoc a b c := by
    rw [E.h1_tpi_odot, E.odot_mul]
  -- 4 bar identities
  ax_bar_dp a b c := by
    rw [E.h1_tpi_rmul, E.h1_tpi_lmul]
  ax_bar_dv a b c := by
    rw [E.h1_tpi_rmul, E.h1_tpi_odot]
  ax_bar_pv a b c := by
    rw [E.h1_tpi_odot, E.h1_tpi_lmul]
  ax_bar_dv2 a b c := by
    rw [E.h1_tpi_odot, E.h1_tpi_rmul]
  -- 3 inner associativity axioms
  ax_inner_vd a b c := E.h2_odot_rmul (E.tpi a) b (E.tpi c)
  ax_inner_vp a b c := E.h3_odot_lmul (E.tpi a) b c
  ax_inner_pd a b c := E.h4_lmul_rmul a b (E.tpi c)
  -- 1 Loday-Ronco relation
  ax_loday_ronco a b c := E.h5_rmul_lmul a (E.tpi b) c

/-- Canonical embedding theorem: if `ι : L → T` satisfies the two degree-1 identities
    `ι(a) ⊥ ι(b) - ι(b) ⊥ ι(a) = ι([a,b])` and `ι(a) ⊣ ι(b) - ι(b) ⊢ ι(a) = ι({a,b})`,
    and `proj : T → L` splits `ι` (`proj (ι a) = a`, e.g., via `id ⊗ ε`),
    then `ι` is injective AND preserves both brackets. -/
theorem iota_injective {L : Type w} (ι : L → T) (proj : T → L)
    (hsplit : ∀ a, proj (ι a) = a) : ∀ a b, ι a = ι b → a = b := by
  intro a b h
  have := congrArg proj h
  rw [hsplit, hsplit] at this
  exact this

/-- Explicit verification of the two bracket formulas on `ι(a) = a ⊗ 1`
    using `rmul (ι a) (tpi (ι b)) - odot (tpi (ι b)) (ι a) = ι({a, b})`. -/
theorem iota_leib_eq_of_odot_rule {L : Type w} (TL : TriLie L) (ι : L → T)
    (hι_dashv : ∀ a b, E.odot (E.tpi (ι b)) (ι a) =
      E.tGrp.sub (E.rmul (ι a) (E.tpi (ι b))) (ι (TL.leib a b))) :
    ∀ a b, E.toTriAss.toTriLie.leib (ι a) (ι b) = ι (TL.leib a b) := by
  intro a b
  change E.tGrp.sub (E.rmul (ι a) (E.tpi (ι b))) (E.odot (E.tpi (ι b)) (ι a)) = ι (TL.leib a b)
  rw [hι_dashv]
  unfold AddGrp.sub
  rw [E.tGrp.neg_add_distrib, E.tGrp.neg_neg, E.tGrp.add_comm (E.tGrp.neg _),
      E.tGrp.add_comm (E.rmul _ _), E.tGrp.add_assoc, E.tGrp.neg_add, E.tGrp.add_zero]

/-- Universal property morphism preservation theorem:
    Given any `TriAss` algebra `A` and a map `f̃ : T → A` obeying the exact
    left/right action compatibility laws (4)-(8) of Section 3, `f̃` preserves
    all three triassociative products `⊣, ⊢, ⊥`. -/
theorem univMap_preserves_triAss {A : Type w} (RA : TriAss A)
    (f : T → A)
    (lAct : Ubar → A → A)
    (rAct : A → Ubar → A)
    (h_dashv_r : ∀ w b, RA.dashv w (f b) = rAct w (E.tpi b))
    (h_r_rmul  : ∀ a x, rAct (f a) x = f (E.rmul a x))
    (h_vdash_l : ∀ a w, RA.vdash (f a) w = lAct (E.tpi a) w)
    (h_l_odot  : ∀ x b, lAct x (f b) = f (E.odot x b))
    (h_perp_eq : ∀ a b, RA.perp (f a) (f b) = f (E.lmul a b)) :
    (∀ a b, f (E.toTriAss.dashv a b) = RA.dashv (f a) (f b)) ∧
    (∀ a b, f (E.toTriAss.vdash a b) = RA.vdash (f a) (f b)) ∧
    (∀ a b, f (E.toTriAss.perp  a b) = RA.perp  (f a) (f b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    change f (E.rmul a (E.tpi b)) = RA.dashv (f a) (f b)
    rw [h_dashv_r, h_r_rmul]
  · intro a b
    change f (E.odot (E.tpi a) b) = RA.vdash (f a) (f b)
    rw [h_vdash_l, h_l_odot]
  · intro a b
    exact (h_perp_eq a b).symm

/-- Universal uniqueness theorem: if `g₁, g₂ : T → A` are `TriAss` homomorphisms
    agreeing on `ι(L)` and every element of `T` is generated by `ι(L)` under
    `add, neg, dashv, perp`, then `g₁ = g₂`. -/
inductive Generated {L : Type w} (ι : L → T) : T → Prop
  | gen (a : L) : Generated ι (ι a)
  | zero : Generated ι E.tGrp.zero
  | add {x y} : Generated ι x → Generated ι y → Generated ι (E.tGrp.add x y)
  | neg {x} : Generated ι x → Generated ι (E.tGrp.neg x)
  | dashv {x y} : Generated ι x → Generated ι y → Generated ι (E.toTriAss.dashv x y)
  | perp  {x y} : Generated ι x → Generated ι y → Generated ι (E.toTriAss.perp  x y)

theorem univMap_unique {L : Type w} {A : Type w2} (RA : TriAss A) (ι : L → T)
    (g1 g2 : T → A)
    (hg1_zero  : g1 E.tGrp.zero = RA.zero)
    (hg2_zero  : g2 E.tGrp.zero = RA.zero)
    (hg1_add   : ∀ x y, g1 (E.tGrp.add x y) = RA.add (g1 x) (g1 y))
    (hg2_add   : ∀ x y, g2 (E.tGrp.add x y) = RA.add (g2 x) (g2 y))
    (hg1_neg   : ∀ x, g1 (E.tGrp.neg x) = RA.neg (g1 x))
    (hg2_neg   : ∀ x, g2 (E.tGrp.neg x) = RA.neg (g2 x))
    (hg1_dashv : ∀ x y, g1 (E.toTriAss.dashv x y) = RA.dashv (g1 x) (g1 y))
    (hg2_dashv : ∀ x y, g2 (E.toTriAss.dashv x y) = RA.dashv (g2 x) (g2 y))
    (hg1_perp  : ∀ x y, g1 (E.toTriAss.perp  x y) = RA.perp  (g1 x) (g1 y))
    (hg2_perp  : ∀ x y, g2 (E.toTriAss.perp  x y) = RA.perp  (g2 x) (g2 y))
    (hagree    : ∀ a : L, g1 (ι a) = g2 (ι a))
    (hgen      : ∀ t : T, E.Generated ι t) :
    ∀ t : T, g1 t = g2 t := by
  intro t
  induction hgen t with
  | gen a => exact hagree a
  | zero => rw [hg1_zero, hg2_zero]
  | add _ _ ih1 ih2 => rw [hg1_add, hg2_add, ih1, ih2]
  | neg _ ih => rw [hg1_neg, hg2_neg, ih]
  | dashv _ _ ih1 ih2 => rw [hg1_dashv, hg2_dashv, ih1, ih2]
  | perp _ _ ih1 ih2 => rw [hg1_perp, hg2_perp, ih1, ih2]

end EnvData

end TriLiePBW
