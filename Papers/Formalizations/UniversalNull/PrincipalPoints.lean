import Formalizations.UniversalNull.PlanSquare
import Formalizations.UniversalNull.PositiveGround
import Formalizations.UniversalNull.PositiveSection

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

variable (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (pos : ∀ x, M.mem x U ↔ M.mem x B ∧ x ≠ z)

include od hb top reg pos in
theoremₛ principal_points :
    ∃ k, fn k D B ∧ fn k D U ∧ Dmap_d D V D U T U k ∧
      ∀ p i, ent p i k → Rpr_d D V D p i := by
  obtain_dep ⟨k,fk,map,_,law⟩ := completion_principal Z od hb top reg
  have dm := principal_dense Z reg pos fk map law
  refine ⟨k,fk,⟨fk.1,fk.2.1,?_⟩,dm,law⟩
  intro p hp
  obtain_dep ⟨i,_,pi⟩ := fk.2.2 _ hp
  exact ⟨i,(dm.domain _ _ pi).2.1,pi⟩

theoremₛ principal_composite (fl : fn l P D) (fk : fn k D U) (ff : fn F P B)
    (law : ∀ p i, ent p i k → Rpr_d D V D p i)
    (rep : ∀ v p i, ent v p l → ent v i F → Rpr_d D V D p i) :
    Composite_d M l k F ∧ fn F P U := by
  have eq v p i j (vp : ent v p l) (vi : ent v i F) (pj : ent p j k) : i = j := by
    have a := rep _ _ _ vp vi
    have b := law _ _ pj
    exact Z.1.eq_of_same_members _ _ fun x =>
      ⟨a.2.2 _ b.1 b.2.1 x,b.2.2 _ a.1 a.2.1 x⟩
  have comp : Composite_d M l k F := by
    intro v i
    constructor
    · intro vi
      obtain_dep ⟨p,hp,vp⟩ := fl.2.2 _ (ff.input_mem_of_pairMember vi)
      obtain_dep ⟨j,_,pj⟩ := fk.2.2 _ hp
      exact ⟨p,vp,(eq _ _ _ _ vp vi pj).symm ▸ pj⟩
    rintro ⟨p,vp,pi⟩
    obtain_dep ⟨j,_,vj⟩ := ff.2.2 _ (fl.input_mem_of_pairMember vp)
    exact eq _ _ _ _ vp vj pi ▸ vj
  refine ⟨comp,ff.1,ff.2.1,?_⟩
  intro v hv
  obtain_dep ⟨i,_,vi⟩ := ff.2.2 _ hv
  obtain_dep ⟨p,_,pi⟩ := (comp _ _).mp vi
  exact ⟨i,fk.output_mem_of_pairMember pi,vi⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
