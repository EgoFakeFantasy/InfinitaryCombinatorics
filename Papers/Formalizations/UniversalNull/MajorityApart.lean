import Formalizations.UniversalNull.HalfBounds

/-! A measurable majority excludes a second majority disjoint modulo null sets. Both errors use the same internal precision. -/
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

open Prefix RandomInput

include hw py in
theoremₛ minority_of_disjoint (cu : Clopen_d M w P U) (meas : Meas_d pairs w P s)
    (maj : ¬ AtMostHalf_d pairs w P U s) (cut : ∀ x, M.mem x I ↔ M.mem x s ∧ M.mem x t)
    (null : Null_d pairs w P I) : AtMostHalf_d pairs w P U t := by
  intro i hi
  apply Classical.byContradiction
  intro no
  apply maj
  intro j hj
  obtain_dep ⟨a,sa,ha⟩ := hw.1.2 i hi
  obtain_dep ⟨k,hk,ak,jk⟩ := join_nat Z hw ha hj
  obtain_dep ⟨V,C,err,cc,out⟩ := meas.2 _ hk
  obtainₛ X,inside := ⟪x ∈ U | x ∈ C⟫
  obtainₛ Y,off := ⟪x ∈ U | x ∉ X⟫
  have cx := clopen_inter Z hw cu cc inside
  have cy := clopen_diff Z hw cu cx off
  have part : TwoParts_d M U X Y := by
    refine ⟨fun x => ⟨fun h => Classical.byCases Or.inl (fun miss => Or.inr
      ((off x).mpr ⟨h,miss⟩)),fun h => h.elim (fun a => ((inside _).mp a).1)
      (fun a => ((off _).mp a).1)⟩,fun x h g => ((off _).mp g).2 h⟩
  rcases fits_total Z hw py cx cy with xy|yx
  · exact ⟨V,X,Y,error_weaken Z err jk,cx,cy,part,xy,
      fun x xs xu nv => (inside _).mpr ⟨xu,(out x nv).mp xs⟩⟩
  obtain_dep ⟨A,op,light,cov⟩ := null.2 k hk
  obtain_dep ⟨W,ew,un⟩ := error_add Z hw py hk (ak i sa.predecessor_mem) err
    (B := A) ⟨op,light⟩
  apply False.elim
  apply no
  refine ⟨W,Y,X,ew,cy,cx,⟨fun x => (part.1 x).trans or_comm,
    fun x hx hy => part.2 x hy hx⟩,yx,?_⟩
  intro x xt xu nw
  apply (off x).mpr
  refine ⟨xu,fun xx => nw ((un _).mpr (.inr (cov _ ((cut x).mpr ⟨?_,xt⟩))))⟩
  exact (out x (fun h => nw ((un x).mpr (.inl h)))).mpr ((inside x).mp xx).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
