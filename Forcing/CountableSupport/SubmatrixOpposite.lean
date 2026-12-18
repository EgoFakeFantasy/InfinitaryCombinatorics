import SubmatrixPreservation

/-! The dual forcing test, with negation below the forcing operator. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (ψ : BinarySchema 1)

theoremₛ formulaAt_iff (ξ : Env M 3) :
    Formula.satisfies ξ ψ.code.erase ↔ FormulaAt_d M ψ (ξ.bound 2) (ξ.bound 1) (ξ.bound 0) := by
  let η : Env M 1 := ⟨Surface.sp_cons (ξ.bound 2) Fin.elim0,fun _ => ξ.bound 2⟩
  have eq : ξ.bound = ((η.push (ξ.bound 1)).push (ξ.bound 0)).bound :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  refine (YesMetaZFC.SetTheory.Definitional.ClosedFormula.denote_iff ψ.code ξ).symm.trans ?_
  rw [eq]
  exact Iff.rfl

theoremₛ absolute_iff :
    Absolute.{u} ψ.code.erase ↔
      ∀ {L K : Structure.{u}}, L.Models ZFC → K.Models ZFC →
        ∀ j : L.Domain → K.Domain, Function.Injective j →
          (∀ a y, K.mem y (j a) ↔ ∃ x, L.mem x a ∧ j x = y) →
          ∀ c x y, FormulaAt_d L ψ c x y ↔ FormulaAt_d K ψ (j c) (j x) (j y) := by
  constructor
  · intro abs L K z k j inj full c x y
    let ξ := env (M := L) c x y c
    exact (formulaAt_iff ψ ξ).symm.trans
      ((abs z k j inj full ξ).trans (formulaAt_iff ψ (image_env_l j ξ)))
  intro law L K z k j inj full ξ
  exact (formulaAt_iff ψ ξ).trans ((law z k j inj full _ _ _).trans
    (formulaAt_iff ψ (image_env_l j ξ)).symm)

variable (M : Structure.{u}) in
set_predicate Avoids_d / avoids_m (c y x) in M using ψ :=
  ⟪¬ FormulaAt_d(c,x,y)⟫

/-- Negation and swapping are performed inside the forced
formula. Negating a ground relation on names would only say that
some condition forces failure. -/
noncomputable def opposite : BinarySchema 1 :=
  ⟨.of_open (avoids_m ψ (.bound 2) (.bound 1) .newest)
    (avoids_m_freeClosed ψ _ _ _ rfl rfl rfl)⟩

theoremₛ opposite_iff (M : Structure.{u}) (c x y : M.Domain) :
    FormulaAt_d M (opposite ψ) c y x ↔ ¬ FormulaAt_d M ψ c x y := by
  let η : Env M 1 := ⟨Surface.sp_cons c Fin.elim0,fun _ => c⟩
  exact (BinarySchema.read_open _ _ η y x).trans
    (avoids_sat_l ψ M ((η.push y).push x) (.bound 2) (.bound 1) .newest)

theoremₛ absolute_opposite (h : Absolute.{u} ψ.code.erase) :
    Absolute.{u} (opposite ψ).code.erase := by
  apply (absolute_iff _).mpr
  intro L K z k j inj full c y x
  rw [opposite_iff ψ L,opposite_iff ψ K]
  exact not_congr ((absolute_iff ψ).mp h z k j inj full c x y)

theoremₛ derives_opposite_preservation (h : Absolute.{0} ψ.code.erase) :
    Derives ZFC (preservation (opposite ψ)) :=
  derives_preservation _ (absolute_opposite ψ h)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
