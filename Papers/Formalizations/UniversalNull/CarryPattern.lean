import Formalizations.UniversalNull.DecidePattern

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
open Samples.Pricing Samples.Disintegration Birth
variable (ord : Cond_order_d M C S C) (ro : Regular_d M C S A R o)
    (alg : BooleanZF.Cba_d pairs A R o) (voter : State_d pairs A R o U)
    (fe : fin E) (fj : fn j E C)
variable (od : Cond_order_d M D V D) (reg : Regular_d M D V B T z)
    (big : BooleanZF.Cba_d pairs B T z)
    (fh : fn h C D)
    (mon : ∀ p q x y, ent p x h → ent q y h → ent p q S → ent x y V)
    (cmp : ∀ p q x y, ent p x h → ent q y h → Cmp_d M D V D x y → Cmp_d M C S C p q)
    (img : ∀ X p, ent X p j → ∃ q, ent p q h ∧ Rpr_d D V D q X)
    (read : ∀ X Y, ent X Y k ↔ ∃ p, ent X p j ∧ Rpr_d C S C p Y)

include od reg in
theoremₛ principal_votes (st : State_d pairs B T z H)
    (ax : Rpr_d D V D a X) (by' : Rpr_d D V D b Y) (xh : M.mem X H) (yh : M.mem Y H) :
    Cmp_d M D V D a b := by
  obtain_dep ⟨W,wh,wx,wy⟩ := st.1.2.2.2 _ xh _ yh
  obtain_dep ⟨r,hr,rw⟩ := state_point Z reg st wh
  obtain_dep ⟨s,sr,sa⟩ := ax.dense_l zf od (((reg.2.2 _ _).mp wx).2.2 _ rw)
    _ (below_refl_l od hr (proper Z hr))
  obtain_dep ⟨v,vs,vb⟩ := by'.dense_l zf od (((reg.2.2 _ _).mp wy).2.2 _ rw) _ sr
  exact ⟨v,⟨vs.1,vs.2.1,od.trans _ _ _ vs.1 sr.1 (ax.1.1 _ ax.2.1).1 vs.2.2 sa⟩,vb⟩

include hw ord ro alg voter fe fj od reg big fh mon cmp img read in
theoremₛ carry_pattern : ∃ H, State_d pairs B T z H ∧
    ∀ X Y, ent X Y k → (M.mem X H ↔ M.mem Y U) := by
  obtain_dep ⟨W,wu⟩ := voter.1.2.2.1
  obtain_dep ⟨r,hr,_,ok⟩ := decide_pattern Z hw ord ro alg voter fe fj _ wu
  obtain_dep ⟨s,hs,rs⟩ := fh.2.2 _ hr
  obtain_dep ⟨F,ff,law⟩ := principal_table Z od reg
  obtain_dep ⟨L,hl,sl⟩ := ff.2.2 _ hs
  have pr := law _ _ sl
  have nz : L ≠ z := fun eq => reg.2.1 s (eq ▸ pr.2.1)
  obtain_dep ⟨H,st,lh⟩ := state_through Z hw ((boolean_iff Z).mpr big.toBoolean_d).1 hl nz
  refine ⟨H,st,?_⟩
  intro X Y xy
  obtain_dep ⟨p,xp,py⟩ := (read _ _).mp xy
  obtain_dep ⟨q,pq,qx⟩ := img _ _ xp
  have vote := ok _ (fj.input_mem_of_pairMember xp) _ xp _ py
  constructor
  · intro xh
    exact Classical.byContradiction fun no => vote.2 no
      (cmp _ _ _ _ rs pq (principal_votes Z od reg st pr qx lh xh))
  intro yu
  have sq := mon _ _ _ _ rs pq (vote.1 yu)
  have sx := qx.1.2.1 _ _ (fh.output_mem_of_pairMember pq) ⟨hs,proper Z hs,sq⟩ qx.2.1
  have xb := (reg.1 _).mpr qx.1
  exact st.2.1 _ lh _ xb ((reg.2.2 _ _).mpr ⟨hl,xb,pr.2.2 _ qx.1 sx⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
