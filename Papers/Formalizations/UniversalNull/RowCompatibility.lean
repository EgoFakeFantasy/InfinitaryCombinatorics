import Formalizations.UniversalNull.RowDescent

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
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g
local_alias "sees" => HoldsRow M D V b t
variable (lift : Descends M D V b t U C f H)
variable (ok : ∀ Ω, Generic_d M D V D Ω → FibreRows M D V b t U T g C S f Ω)
variable {Γ : M.Domain → Prop} (gu : Generic_d M U T U Γ)
    (lower : projected M D V g Γ = Ω)

include Z od gen in
theoremₛ meet_below_generic (abundant : ∀ i, Ω i → ∃ j, Below_d M D V D j i ∧ M.mem j J) :
    ∃ i, Ω i ∧ M.mem i J := by
  obtainₛ L,cut := ⟪i ∈ D | i ∈ J ∨ ¬ ∃ j ∈ D, entry_sat_l(j,i,V) ∧ j ∈ J⟫
  obtain_dep ⟨i,gi⟩ := gen.inhabited
  obtain_dep ⟨k,gk,kl⟩ := gen.meets i gi L (by
    intro r ri
    by_cases ex : ∃ j, M.mem j D ∧ ent j r V ∧ M.mem j J
    · obtain_dep ⟨j,hj,jr,jj⟩ := ex
      exact ⟨j,⟨hj,proper Z hj,jr⟩,(cut _).mpr ⟨hj,Or.inl jj⟩⟩
    exact ⟨r,below_refl_l od ri.1 ri.2.1,(cut _).mpr ⟨ri.1,Or.inr ex⟩⟩)
  obtain_dep ⟨j,jk,jj⟩ := abundant _ gk
  exact ⟨k,gk,(((cut _).mp kl).2.resolve_right fun no => no ⟨j,jk.1,jk.2.2,jj⟩)⟩

include od oc pr gen pg enum onto lift ok gu lower in
theoremₛ descend_compatible (hx : M.mem x C) :
    (∀ u, Γ u → ∃ y, ent y x S ∧ ent u y H) ↔
      ∀ u, Γ u → ∃ y, ent y x S ∧ sees Ω u y := by
  constructor
  · intro all u gu₀
    obtainₛ J,cut := ⟪j ∈ D | ∃ y ∈ C, entry_sat_l(y,x,S) ∧
      entry_sat_l(u,y,H) ∧ entry_sat_l(y,j,f)⟫
    have abundant i (gi : Ω i) : ∃ j, Below_d M D V D j i ∧ M.mem j J := by
      obtain_dep ⟨hi,v,k,gv,vk,ki⟩ := (show projected M D V g Γ i from lower.symm ▸ gi)
      obtain_dep ⟨w,gw,wu,wv⟩ := gu.directed _ _ gu₀ gv
      obtain_dep ⟨y,yx,wy⟩ := all _ gw
      have hy := ((lift _ _).mp wy).2.1
      obtain_dep ⟨Ξ,gg,ay⟩ := live_exists Z od pr enum onto hy
      have aw := ((ok _ gg).dom _ _ (((lift _ _).mp wy).2.2 _ gg ay)).1
      have av := live_up Z pg gg aw (gu.proper _ gv).1 wv
      have hit := gg.upward _ _ ((live_at Z pg vk).mp av) hi ki
      obtain_dep ⟨r,j,ry,rj,gj,ji⟩ := live_lower Z pr gg ay hit
      have hr := pr.1.input_mem_of_pairMember rj
      have ur : ent u r H := (lift _ _).mpr ⟨(gu.proper _ gu₀).1,hr,fun _ gs ar =>
        (ok _ gs).mono _ _ _ (gu.proper _ gu₀).1 wu (((lift _ _).mp
          (descend_down Z pr lift ok wy hr ry)).2.2 _ gs ar)⟩
      have hj := gg.proper _ gj
      exact ⟨j,⟨hj.1,hj.2,ji⟩,(cut _).mpr ⟨hj.1,r,hr,oc.trans _ _ _ hr hy hx ry yx,ur,rj⟩⟩
    obtain_dep ⟨j,gj,hj⟩ := meet_below_generic Z od gen abundant
    obtain_dep ⟨_,y,_,yx,uy,yj⟩ := (cut _).mp hj
    exact ⟨y,yx,((lift _ _).mp uy).2.2 _ gen ⟨j,yj,gj⟩⟩
  intro all u g
  obtain_dep ⟨y,yx,uy⟩ := all _ g
  obtain_dep ⟨r,ar,ry,ur⟩ := descend_refine Z pr gen pg lift ok uy
  exact ⟨r,oc.trans _ _ _ (live_mem Z pr ar) (live_mem Z pr ((ok _ gen).dom _ _ uy).2) hx ry yx,ur⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
