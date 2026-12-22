import Formalizations.UniversalNull.RunChoice
import Formalizations.UniversalNull.PayloadCell

/-! A single move from a late tail, with one positive projected condition excluding every target majority. -/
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
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Birth
variable (part : PositivePart_d M D V z I J)
variable {α₁ δ : M.Domain}
variable {α₂ β₂ ψ γ₀ D₂ V₂ H₂ : M.Domain}
    (grid : Bits_d M w L O o e) (small : fin L)
    (hN : M.mem N w) (lay : Layout_d M P a₀ N L)
    (random : Full_d pairs w P D₂ V₂) (lk : ClopenLink_d pairs w P D₂ Ψ H₂)
open Compression
variable {π ξ₁ F₁ G₁ L₁ : M.Domain}
    (sec : ProjectSection_d pairs I J B R π Φ)
    (spec : Tests_d pairs w P D₂ L O o e δ a F₁ ψ H₂ G₁ D L₁)
    (run : Runs_d M D V G₁ L₁ q x)

variable (M : Structure.{u}) in
set_predicate Misses_d / misses_m (w P B R b X L Q m p) in M :=
  ⟪∀ u ∈ L, ∀ y U, entry_sat_l(u,y,Q) → CantorMass.tube_sat_l(P,m,y,U) →
     ¬ hasMajority_sat_l(B,R,b,w,X,U,p)⟫

include hw py onto stage part grid small hN lay random lk sec in
theoremₛ quiet_move (quiet : GridBound_d pairs w P B R b X D V z Φ Ψ I L O e n d)
    (hm : M.mem m w) (nm : M.MemberSubset n m) (fq : fn Q L P)
    (box : BoxVal_d pairs w P D₂ L O o e m Q U) (uv : ent U v H₂)
    (hd : M.mem d I) (hv : M.mem v D) (hr : M.mem r I) (rd : ent r d V) (rv : ent r v V)
    (rp : ent r p π) : Misses_d M w P B R b X L Q m p := by
  have st := stage
  obtain_dep ⟨ord,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  rintro u hu y Y uy cyl ⟨s,hs,sp,maj⟩
  obtain_dep ⟨t',ht,tr,ts⟩ := sec.1.2.2.2 _ _ rp _ hs sp
  have mem := fun x (hx : M.mem x I) => ((part.1 x).mp hx).1
  have down := ba.order.trans _ _ _ (mem _ ht) (mem _ hr) (mem _ hd) ((part.2 _ _).mp tr).2.2 rd
  have cut := ba.order.trans _ _ _ (mem _ ht) (mem _ hr) hv ((part.2 _ _).mp tr).2.2 rv
  obtain_dep ⟨i,_,si⟩ := sec.2.1.2.2 _ hs
  have ti := (sec.2.2.2 _ _ _ _ ts si).mpr (ord.refl _ hs)
  exact quiet_box Z hw py enum onto stage part grid small hN lay random lk quiet hm nm fq box uv
    ht down cut hu uy cyl maj si ((part.2 _ _).mp ti).2.2

include hw py onto stage part grid small hN lay random lk sec spec run in
theoremₛ quiet_run (quiet : GridBound_d pairs w P B R b X D V z Φ Ψ I L O e n d)
    (hn : M.mem n w) (hd : M.mem d I) (hx : M.mem x D) (dx : ent d x V) :
    ∃ g y r p m Q h, M.mem g G₁ ∧ M.mem y D ∧ ent q y g ∧ M.mem r I ∧ ent r y V ∧
      ent r d V ∧ ent r p π ∧ M.mem m w ∧ M.MemberSubset n m ∧ M.MemberSubset a m ∧
      Pattern_d pairs P L δ a m Q ∧ M.mem h F₁ ∧ ent h g ψ ∧ Sends_d pairs w P L Q m h ∧
      Misses_d M w P B R b X L Q m p := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  obtain_dep ⟨R',test,read⟩ := test_at_level Z spec hn
  obtain_dep ⟨g,y,v,r,hg,hy,hv,qy,gv,hr,rd,ry,rv⟩ := run_choice Z ba part run hx hd dx test
  obtain_dep ⟨_,_,m,hm,nm,am,Q,pat,⟨h,hh,hg',send⟩,U,box,uv⟩ := (read _ _).mp gv
  obtain_dep ⟨p,_,rp⟩ := sec.1.1.2.2 _ hr
  exact ⟨g,y,r,p,m,Q,h,hg,hy,qy,hr,ry,rd,rp,hm,nm,am,pat,hh,hg',send,
    quiet_move Z hw py enum onto stage part grid small hN lay random lk sec quiet hm nm pat.1.1
      box uv hd hv hr rd rv rp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
