import Formalizations.UniversalNull.CompletionPull
import Formalizations.UniversalNull.FibrePrincipal
import Formalizations.UniversalNull.ProjectionExtension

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
    (pos : ∀ x, M.mem x U ↔ M.mem x B ∧ x ≠ z) (ord : Cond_order_d M U T U)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)

include alg pos gg in
theoremₛ positive_generic : Generic_d M B T z Ξ := by
  have ok p (gp : Ξ p) := (pos _).mp (gg.proper _ gp).1
  refine ⟨ok,gg.inhabited,?_,gg.directed,?_⟩
  · intro p q gp hq pq
    have nq : q ≠ z := by
      rintro rfl
      exact (ok _ gp).2 (alg.order.antisymm _ _ (ok _ gp).1 hq pq (alg.bot_le _ (ok _ gp).1))
    exact gg.upward _ _ gp ((pos _).mpr ⟨hq,nq⟩) pq
  intro p gp E dense
  refine gg.meets _ gp E ?_
  intro q qp
  obtain_dep ⟨r,rq,re⟩ := dense q ⟨((pos _).mp qp.1).1,((pos _).mp qp.1).2,qp.2.2⟩
  have hr := (pos _).mpr ⟨rq.1,rq.2.1⟩
  exact ⟨r,⟨hr,proper Z hr,rq.2.2⟩,re⟩

include Z reg pos in
theoremₛ principal_dense (ff : fn F D B) (map : Reg_map_d M D V D B T z F)
    (law : ∀ p Y, ent p Y F → Rpr_d D V D p Y) : Dmap_d D V D U T U F := by
  refine ⟨map.total,?_,ff.1.2,map.mono,?_,?_⟩
  · intro p x px
    obtain ⟨hp,np,xb,nx⟩ := map.domain _ _ px
    have hx := (pos _).mpr ⟨xb,nx⟩
    exact ⟨⟨hp,np⟩,hx,proper Z hx⟩
  · rintro p q x y px qy ⟨r,hr,ry⟩
    obtain ⟨rb,nr⟩ := (pos _).mp hr.1
    exact map.compat _ _ _ _ px qy ⟨r,⟨rb,nr,hr.2.2⟩,ry⟩
  intro X hx _
  obtain ⟨xb,nx⟩ := (pos X).mp hx
  obtain_dep ⟨p,px⟩ := nonempty_open Z reg nx
  have op := (reg.1 _).mp xb
  obtain_dep ⟨Y,hy,py⟩ := ff.2.2 _ (op.1 _ px).1
  exact ⟨p,Y,py,(reg.2.2 _ _).mpr ⟨hy,xb,(law _ _ py).2.2 _ op px⟩⟩

include od reg alg pos ord gg hb top in
theoremₛ positive_ground {c : M.Domain} (gc : Ξ c)
    (e : M.Domain → (extension_l M zf U T U Ξ).Domain)
    (chk : ∀ x s, Check_d M c x s → Qval_d M U T U Ξ s (e x)) :
    ∃ Ω, Generic_d M D V D Ω ∧ (∀ X, Ξ X ↔ M.mem X B ∧ ∃ p, Ω p ∧ M.mem p X) ∧
      Miso_over_d (atD Ω) (extension_l M zf U T U Ξ) (Gval_d M D V D Ω) (fun x y => e x = y) := by
  obtain_dep ⟨F,ff,map,great,law⟩ := completion_principal Z od hb top reg
  have dense := principal_dense Z reg pos ff map law
  obtain ⟨small,eq⟩ := recover_completion Z od reg alg ff map great law (positive_generic Z alg pos gg)
  obtain_dep ⟨m,rel,mi,mo,over⟩ := dense.ground_l zf od ord gg
  exact ⟨_,small,fun X => Iff.of_eq (congrFun eq X),m,rel,mi,mo,fun x y =>
    (over x y).trans (gval_check_map_l ord zf gg gc e chk _ _)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
