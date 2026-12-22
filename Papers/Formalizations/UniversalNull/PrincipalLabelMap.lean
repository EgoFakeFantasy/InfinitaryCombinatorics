import Formalizations.UniversalNull.PointedCompletion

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
open Insertion Forest
variable {Φ Ψ Λ : M.Domain} (oc : Cond_order_d M C K C)
variable (coding : OpensOn_d M C K u R Φ) (fw : fn W C u)
    (read : ∀ x a, ent x a W ↔ M.mem x C ∧ ∃ X, ent a X Φ ∧ Rpr_d C K C x X)

include coding read in
theoremₛ below_label (xa : ent x a W) (by' : ent b Y Φ) : ent a b R ↔ M.mem x Y := by
  obtain_dep ⟨_,X,ax,pr⟩ := (read _ _).mp xa
  exact (coding.2.2.2.2 _ _ _ _ ax by').trans
    ⟨fun sub => sub x pr.2.1,fun xy => pr.2.2 Y (coding.2.1 _ _ by').2.1 xy⟩

include Z oc coding fw read in
theoremₛ principal_regular
    (nz : ∀ a, M.mem a u → a ≠ B) : Reg_map_d M C K C u R B W := by
  refine ⟨fun p hp _ => (fw.2.2 _ hp).imp fun _ h => h.2,
    fun p a pa => ⟨fw.input_mem_of_pairMember pa,proper Z (fw.input_mem_of_pairMember pa),
      fw.output_mem_of_pairMember pa,nz _ (fw.output_mem_of_pairMember pa)⟩,?_,?_,?_⟩
  · intro p q a b pa qb pq
    obtain_dep ⟨hq,Y,by',pr⟩ := (read _ _).mp qb
    have hp := fw.input_mem_of_pairMember pa
    exact (below_label coding read pa by').mpr (pr.1.2.1 _ _ hq ⟨hp,proper Z hp,pq⟩ pr.2.1)
  · rintro p q a b pa qb ⟨d,⟨hd,_,da⟩,db⟩
    obtain_dep ⟨X,dx⟩ := coding.1 d hd
    obtain_dep ⟨r,rx⟩ := (coding.2.1 _ _ dx).2.2
    obtain_dep ⟨_,Y,ay,pr⟩ := (read _ _).mp pa
    obtain_dep ⟨_,U,bu,pr'⟩ := (read _ _).mp qb
    have ry := (coding.2.2.2.2 _ _ _ _ dx ay).mp da r rx
    have ru := (coding.2.2.2.2 _ _ _ _ dx bu).mp db r rx
    have hr := pr.1.1 _ ry
    obtain_dep ⟨t,tr,tp⟩ := pr.dense_l zf oc ry r (below_refl_l oc hr.1 hr.2)
    obtain_dep ⟨v,vt,vq⟩ := pr'.dense_l zf oc ru t tr
    exact ⟨v,⟨vt.1,vt.2.1,oc.trans _ _ _ vt.1 tr.1 (fw.input_mem_of_pairMember pa)
      vt.2.2 tp⟩,vq⟩
  intro d hd _ _ _ _ _
  obtain_dep ⟨X,dx⟩ := coding.1 d hd
  obtain_dep ⟨_,op,r,rx⟩ := coding.2.1 d X dx
  have hr := op.1 r rx
  refine ⟨r,hr.1,hr.2,?_⟩
  intro q a qa qr
  have hq := fw.input_mem_of_pairMember qa
  have ha := fw.output_mem_of_pairMember qa
  obtain_dep ⟨Y,ay⟩ := coding.1 a ha
  exact ⟨a,⟨ha,nz _ ha,(below_label coding read qa dx).mpr
    (op.2.1 _ _ hr.1 ⟨hq,proper Z hq,qr⟩ rx)⟩,
    (coding.2.2.2.2 _ _ _ _ ay ay).mpr (fun _ h => h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
