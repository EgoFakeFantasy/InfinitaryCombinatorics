import Formalizations.UniversalNull.FibrePrincipal
import Formalizations.UniversalNull.CommonColumn
import Formalizations.UniversalNull.AdjointSection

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
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable {Φ Ψ Λ Δ : M.Domain}
    (col : StageColumns_d M D V f B Φ) (reg : Regular_d M C S B O z)
    (lo : ∀ i, M.mem i a ↔ M.mem i B ∧ i ≠ z)
variable (oa : Cond_order_d M a O a)
    (oe : Cond_order_d M E J E) (pq : Projection_d pairs E J D V q)
    (ox : Cond_order_d M X R X) (pg : Projection_d pairs X R E J g)
    (big : Regular_d M X R A T z) (hi : ∀ i, M.mem i s ↔ M.mem i A ∧ i ≠ z)
    (row : StageColumns_d M E J g A Ψ) (fl : fn Φ D B) (fr : fn Ψ E A)
    (pp : Projection_d pairs s T a O p) (sc : Section_d pairs s T a O p I)
    (corr : ∀ v i x y j, ent v i q → ent i x Φ → ent v y Ψ → ent y j p → j = x)

include od pr col reg lo oa oe pq ox pg big hi row fl fr pp sc corr in
theoremₛ square_columns (sec : Section_d pairs E J D V q Q)
    (dv : ent d v Q) (di : ent d i Φ) (vy : ent v y Ψ) (iu : ent i u I) : u = y := by
  have hy := (hi _).mpr ⟨fr.output_mem_of_pairMember vy,live_column Z pg row vy big.2.1 oe⟩
  have hu := sc.1.output_mem_of_pairMember iu
  have hy' := ((hi _).mp hy).1
  have hu' := ((hi _).mp hu).1
  have below : ent y u T := by
    obtain_dep ⟨j,hj,yj⟩ := pp.1.2.2 _ hy
    have eq := corr _ _ _ _ _ (sec.2.1 _ _ dv) di vy yj
    exact (sc.2.2 _ _ _ _ yj iu).mpr (eq ▸ oa.refl _ hj)
  have oy := (big.1 _).mp hy'
  have ou := (big.1 _).mp hu'
  apply Z.1.eq_of_same_members
  intro x
  refine ⟨?_,((big.2.2 _ _).mp below).2.2 _⟩
  intro xu
  have hx := ou.1 _ xu
  apply oy.2.2 _ hx.1 hx.2
  intro r rx
  obtain_dep ⟨l,hl,rl⟩ := pg.1.2.2 _ rx.1
  obtain_dep ⟨b,hb,lb⟩ := pq.1.2.2 _ hl
  obtain_dep ⟨j,_,bj⟩ := fl.2.2 _ hb
  obtain_dep ⟨m,hm,lm⟩ := fr.2.2 _ hl
  have hm' := (hi _).mpr ⟨hm,live_column Z pg row lm big.2.1 oe⟩
  obtain_dep ⟨j',_,mj⟩ := pp.1.2.2 _ hm'
  have eq := corr _ _ _ _ _ lb bj lm mj
  subst j'
  have rm := ((row _ _ lm).2.2 _ _ rl).1 (oe.refl _ hl)
  obtain_dep ⟨H,fh,law⟩ := principal_table Z ox big
  obtain_dep ⟨Y,_,ry⟩ := fh.2.2 _ rx.1
  have hY := law _ _ ry
  have hy₀ := (hi _).mpr ⟨(big.1 _).mpr hY.1,fun eq => big.2.1 _ (eq ▸ hY.2.1)⟩
  obtain_dep ⟨k,hk,yk⟩ := pp.1.2.2 _ hy₀
  have ki := pp.2.2.1 _ _ _ _ yk (sc.2.1 _ _ iu) ((big.2.2 _ _).mpr
    ⟨(big.1 _).mpr hY.1,hu',hY.2.2 _ ou (ou.2.1 _ _ hx.1 rx xu)⟩)
  have kj := pp.2.2.1 _ _ _ _ yk mj ((big.2.2 _ _).mpr
    ⟨(big.1 _).mpr hY.1,hm,hY.2.2 _ ((big.1 _).mp hm) rm⟩)
  obtain_dep ⟨n,nb,nd⟩ := common_column Z od pr col reg lo bj di hk kj ki
  obtain_dep ⟨t,tl,tn⟩ := lift_below Z pq lb nb
  obtain_dep ⟨w,wr,wt⟩ := lift_below Z pg rl tl
  have tv := (sec.2.2 _ _ _ _ tn dv).mpr nd
  exact ⟨w,wr,((row _ _ vy).2.2 _ _ wt).1 tv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
