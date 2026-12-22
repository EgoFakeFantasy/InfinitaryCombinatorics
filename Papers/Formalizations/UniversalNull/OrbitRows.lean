import Formalizations.UniversalNull.FibreOrbit
import Formalizations.UniversalNull.FaGrid
import Formalizations.UniversalNull.FaRows

/-! A generic on the upper algebra and its translates cover the surviving conditions over the fixed algebra. Every translate gives a directed row. -/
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
open Support
variable (alg : BooleanZF.Cba_d pairs B W z) (act : Action_d pairs B W G A)
    (part : PositivePart_d M B W z C S) (fixedPart : PositivePart_d M A W z D V)
    (pr : Projection_d pairs C S D V f)
    (read : ∀ p i, ent p i f ↔ M.mem p C ∧ Ceiling_d M W A p i)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "baseGen" => projected M D V f Ξ
local_alias "alive" => Accepted M f baseGen

include alg act part fixedPart read gg in
theoremₛ hit_fixed (ap : alive p) (hx : M.mem x D) (px : ent p x S) : Ξ x := by
  obtain_dep ⟨i,pi,hi,y,j,gy,yj,ji⟩ := ap
  obtain ⟨hp,ci⟩ := (read _ _).mp pi
  obtain ⟨hy,cj⟩ := (read _ _).mp yj
  have xb := ((act.2.2.2.2 x).mp ((fixedPart.1 x).mp hx).1).1
  have ib := ((act.2.2.2.2 i).mp ci.1).1
  have jb := ((act.2.2.2.2 j).mp cj.1).1
  have ix := (ci.2 x ((fixedPart.1 _).mp hx).1).mpr (((part.2 _ _).mp px).2.2)
  have jx := alg.order.trans j i x jb ib xb (((fixedPart.2 _ _).mp ji).2.2) ix
  have yx := alg.order.trans y j x ((part.1 _).mp hy).1 jb xb (above Z alg act cj) jx
  exact gg.upward _ _ gy ((part.2 _ _).mp px).2.1
    ((part.2 _ _).mpr ⟨hy,((part.2 _ _).mp px).2.1,yx⟩)

include alg act part fixedPart pr read gg in
theoremₛ translated_live (hp : M.mem p C) (hg : M.mem g G) (py : ent p y g) (gy : Ξ y) :
    alive p := by
  obtain_dep ⟨i,hi,pi⟩ := pr.1.2.2 _ hp
  obtain_dep ⟨j,hj,yj⟩ := pr.1.2.2 _ (gg.proper _ gy).1
  have ci := ((read _ _).mp pi).2
  have cj := ((read _ _).mp yj).2
  have ii := ((act.2.2.2.2 _).mp ci.1).2 _ hg
  have yi := ((act.1 _ hg).2 _ _ _ _ py ii).mp (above Z alg act ci)
  exact ⟨i,pi,hi,y,j,gy,yj,(fixedPart.2 _ _).mpr ⟨hj,hi,(cj.2 _ ci.1).mpr yi⟩⟩

include alg act part fixedPart read gg in
theoremₛ orbit_hits (hp : M.mem p C) (ap : alive p) :
    ∃ g, M.mem g G ∧ ∃ y, ent p y g ∧ Ξ y := by
  obtain_dep ⟨x,hx,_,px,reach⟩ := spread Z alg act part
    (X := D) (fun _ h ne => (fixedPart.1 _).mpr ⟨h,ne⟩) _ hp
  have gx := hit_fixed Z alg act part fixedPart read gg ap hx px
  obtainₛ E,cut := ⟪r ∈ C | ∃ g ∈ G, ∃ y ∈ C, entry_sat_l(p,y,g) ∧ entry_sat_l(r,y,S)⟫
  obtain_dep ⟨r,gr,re⟩ := gg.meets _ gx E (by
    intro q qx
    obtain_dep ⟨g,hg,y,hy,py,s,sq,sy⟩ := reach _ qx.1 qx.2.2
    exact ⟨s,sq,(cut _).mpr ⟨sq.1,g,hg,y,hy,py,sy⟩⟩)
  obtain_dep ⟨_,g,hg,y,hy,py,ry⟩ := (cut _).mp re
  exact ⟨g,hg,y,py,gg.upward _ _ gr hy ry⟩

include alg act part fixedPart pr read gg in
theoremₛ orbit_directed (hg : M.mem g G)
    (hp : M.mem p C) (py : ent p y g) (gy : Ξ y)
    (hq : M.mem q C) (qx : ent q x g) (gx : Ξ x) :
    ∃ r, M.mem r C ∧ alive r ∧ (∃ v, ent r v g ∧ Ξ v) ∧ ent r p S ∧ ent r q S := by
  obtain_dep ⟨v,gv,vy,vx⟩ := gg.directed _ _ gy gx
  have hv := (gg.proper _ gv).1
  obtain_dep ⟨vb,nv⟩ := (part.1 _).mp hv
  obtain_dep ⟨bij,move⟩ := act.1 _ hg
  have aut := preserve_bottom Z alg bij move
  obtain_dep ⟨r,rv⟩ := aut.onto _ vb
  have hr := (part.1 _).mpr ⟨(aut.domain _ _ rv).1,fun e => nv ((aut.zero _ _ rv).mp e)⟩
  exact ⟨r,hr,translated_live Z alg act part fixedPart pr read gg hr hg rv gv,⟨v,rv,gv⟩,
    (part.2 _ _).mpr ⟨hr,hp,(move _ _ _ _ rv py).mpr (((part.2 _ _).mp vy).2.2)⟩,
    (part.2 _ _).mpr ⟨hr,hq,(move _ _ _ _ rv qx).mpr (((part.2 _ _).mp vx).2.2)⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
