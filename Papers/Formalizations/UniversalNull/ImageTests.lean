import Formalizations.UniversalNull.RowOpens

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ou : Cond_order_d M U T U) (hb : M.mem b U) (top : ∀ u, M.mem u U → ent u b T)
    (oc : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M U T B V z) (alg : BooleanZF.Cba_d pairs B V z)
    (ro : Regular_d M C S A R z) (big : BooleanZF.Cba_d pairs A R z)
    (rows : ClosedRows_d M U T C S H)
    (img : SampleImage_d zf U T b C S c B V A R z H F Q t L Y)
    (law : ∀ u i, ent u i k → Rpr_d U T U u i)
    (rule : ∀ x a, ent x a h → Rpr_d C S C x a)
variable (pos : ∀ i, M.mem i D ↔ M.mem i B ∧ i ≠ z)
    (adj : ∀ a j, ent a j f → BooleanZF.Badj_d pairs B V A R L a j)

include enum onto ou hb top oc hc high reg alg ro big rows img law rule pos adj in
theoremₛ image_tests : TestsRows M D V f S h k H := by
  intro u x i a j ui xa aj
  obtain_dep ⟨W,_,iw⟩ := img.2.2.2.2.2.2.2.1.function.2.2 i ((reg.1 _).mpr (law _ _ ui).1)
  refine (image_compatible Z enum onto ou hb top oc hc high ro big rows img
    (law _ _ ui) iw (rule _ _ xa)).trans ?_
  refine (badj_cmp_l zf alg.toBoolean_d big.toBoolean_d
    img.2.2.2.2.2.2.2.1.toBh_d (adj _ _ aj) iw).trans ?_
  constructor
  · rintro ⟨r,rj,ri⟩
    have hr := (pos _).mpr ⟨rj.1,rj.2.1⟩
    exact ⟨r,⟨hr,proper Z hr,ri⟩,rj.2.2⟩
  rintro ⟨r,ri,rj⟩
  have hr := (pos _).mp ri.1
  exact ⟨r,⟨hr.1,hr.2,rj⟩,ri.2.2⟩

include law reg pos in
theoremₛ principal_push (fk : fn k U B) {Γ Ω : M.Domain → Prop}
    (gg : Generic_d M U T U Γ) (read : ∀ i, Ω i ↔ M.mem i B ∧ ∃ u, Γ u ∧ M.mem u i) :
    ∀ i, Ω i ↔ M.mem i D ∧ ∃ u j, Γ u ∧ ent u j k ∧ ent j i V := by
  intro i
  rw [read]
  constructor
  · rintro ⟨hi,u,gu,ui⟩
    obtain_dep ⟨j,hj,uj⟩ := fk.2.2 _ (gg.proper _ gu).1
    exact ⟨(pos _).mpr ⟨hi,fun eq => reg.2.1 _ (eq ▸ ui)⟩,u,j,gu,uj,(reg.2.2 _ _).mpr
      ⟨hj,hi,(law _ _ uj).2.2 _ ((reg.1 _).mp hi) ui⟩⟩
  rintro ⟨hi,u,j,gu,uj,ji⟩
  exact ⟨((pos _).mp hi).1,u,gu,((reg.2.2 _ _).mp ji).2.2 _ (law _ _ uj).2.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
