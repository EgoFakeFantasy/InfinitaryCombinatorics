import Formalizations.UniversalNull.BoxTransport
import Formalizations.UniversalNull.BoxLocal
import Formalizations.UniversalNull.SeparatedRow

/-! Every positive invariant event meets the prescribed box. Cut by this box, transfer the local conclusion, then forget the cut. The coordinates may originally share keys. -/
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
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
    (mono : M.IsSetInjectionFromTo pairs g w w)
variable {F₀ U' G₃ G₄ Γ₃ Γ₄ Ξ Ξ' : M.Domain}
    (cart : prod X w P) (fam : Family_d pairs w P X F₀) (grp : AutGroup_d M X U' F₀)
    (alg : Cba_d pairs Y L z) (pp : PositivePart_d M Y L z B R)
    (rep : LabelAction_d pairs F₀ Y L G₃ Γ)
    (small : fin Ω) (idx : TapeIndex_d M w Ω Ω₀)
variable {W' : M.Domain} (subΩ : M.MemberSubset Ω w) (ne : ∃ i, M.mem i Ω)
    (keys : KeyTapes_d M w Ω Ω₀) (box : KeyCylinder_d M w P Ω Ω₀ U)
    (up : LabelAction_d pairs F₀ D V G₁ Γ₁)
    (moves : TensorMoves_d pairs w P Ω Ω₀ B Φ Ψ Γ Γ₁)
    (test : DenseBases_d pairs w P F₀ z B R Γ Ξ ∨ ProductBases_d pairs w P F₀ z B R Γ Δ W' Θ)

include hw py onto stage part cart fam rep small idx subΩ box up moves in
theoremₛ invariant_meets_box (us : ent U s Ψ) (hp : M.mem p I) (fixed : LabelInvariant_d M Γ₁ p)
    (cut : Meet_d pairs D V p s q) : q ≠ z := by
  obtain_dep ⟨Q,Y',i,d,left,one,yi,meet,nz⟩ := separated_row Z hw py enum onto stage part small idx hp
  obtain_dep ⟨O,right,two⟩ := target_row Z hw py idx subΩ box
  obtain_dep ⟨σ,hs,send⟩ := transport_row Z hw py cart fam small idx left right one two
  obtain_dep ⟨γ,_,sg⟩ := rep.1.2.2 _ hs
  obtain_dep ⟨β,_,sb⟩ := up.1.2.2 _ hs
  obtain_dep ⟨τ,α,act,ten,move⟩ := moves _ _ _ sg sb
  obtain_dep ⟨r,twin⟩ := move.2.2.1
  obtain_dep ⟨X',back⟩ := pre_exists Z P r Y'
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  have cy := (cm.2 _ _ yi).1
  have front := twin_pre Z (swap_twin Z twin) cy.1 back
  obtain_dep ⟨j,hj,xj⟩ := cm.1 _ (pre_clopen Z twin.2.1 twin.2.2.2.2 cy back)
  have ij := move.2.2.2 _ _ _ _ front yi xj
  have js : ent j s V := by
    apply clopen_cut Z hw py enum onto stage part xj xj us _ (meet_of_le_l pairs ba.order hj hj
      (ba.order.refl _ hj))
    intro y hy _
    obtain_dep ⟨_,x,hx,yx⟩ := (back _).mp hy
    exact send _ _ act ten _ _ hx ((twin.2.2.1 _ _).mpr yx)
  have aut := label_aut Z up sb
  have hom := complete_motion Z ba aut
  obtain_dep ⟨v,hv,dv⟩ := hom.function.2.2 _ meet.1
  obtain ⟨vj,vp⟩ := meet_bounds_d pairs ba.order
    (hom.meet _ _ _ _ _ _ ij (fixed _ _ sb) dv meet)
  have vq := (cut.2 v hv).mpr ⟨vp,ba.order.trans _ _ _ hv hj (cm.2 _ _ us).2.1 vj js⟩
  intro eq
  have vz := ba.order.antisymm _ _ hv ba.bot_mem (eq ▸ vq) (ba.bot_le _ hv)
  exact nz ((aut_bij_l Z.1 (KP.exists_pair kp) aut).1.2 _ _ _ (vz ▸ dv) hom.zero)

include hw py onto stage part cart fam grp alg pp rep small subΩ ne keys up moves test in
theoremₛ unmasked_local (hp : M.mem p I) (fixed : LabelInvariant_d M Γ₁ p) :
    (DenseBases_d pairs w P F₀ z B R Γ Ξ →
      ∃ θ, M.mem θ Ξ ∧ ∃ x, M.mem x I ∧ ent x p V ∧ InLift_d pairs D V z Φ Ψ θ x) ∧
    (ProductBases_d pairs w P F₀ z B R Γ Δ W' Θ →
      LiftRectangle_d pairs D V z I Φ Ψ Δ Θ p) := by
  obtain_dep ⟨U,box⟩ := key_cylinder Z w P Ω Ω₀
  obtain_dep ⟨g,shift⟩ := key_shift Z hw subΩ keys.1
  have cu := (key_slice Z hw py small subΩ keys.1 shift box).1
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  obtain_dep ⟨s,hs,us⟩ := cm.1 _ cu
  have hd := ((part.1 _).mp hp).1
  obtain_dep ⟨q,cut⟩ := ba.meet _ _ hd hs
  have nz := invariant_meets_box Z hw py enum onto stage part cart fam rep small keys.1
    subΩ box up moves us hp fixed cut
  obtain ⟨qp,qs⟩ := meet_bounds_d pairs ba.order cut
  have keep σ β (sb : ent σ β Γ₁) (fix : FixesKeys_d M σ) : ent q q β := by
    obtain_dep ⟨γ,_,sg⟩ := rep.1.2.2 _ (up.1.input_mem_of_pairMember sb)
    obtain_dep ⟨τ,α,act,ten,move⟩ := moves _ _ _ sg sb
    have ss := move.2.2.2 _ _ _ _ (box_pre Z hw py subΩ keys.1 shift box fix act ten) us us
    have hom := complete_motion Z ba (label_aut Z up sb)
    obtain_dep ⟨r,_,qr⟩ := hom.function.2.2 _ cut.1
    exact (hom.meet _ _ _ _ _ _ (fixed _ _ sb) ss qr cut).unique_l pairs ba.order cut ▸ qr
  obtain ⟨early,rect⟩ := box_local Z hw py enum onto stage part cart fam grp alg pp rep small
    subΩ ne keys box up moves test us ((part.1 _).mpr ⟨cut.1,nz⟩) qs keep
  constructor
  · intro dense
    obtain_dep ⟨θ,hθ,x,hx,xq,mem⟩ := early dense
    exact ⟨θ,hθ,x,hx,ba.order.trans _ _ _ ((part.1 _).mp hx).1 cut.1 hd xq qp,mem⟩
  intro legs
  obtain_dep ⟨x,i,a,v,d,hx,mem,ia,av,hv,meet,nd,dq⟩ := rect legs
  exact ⟨x,i,a,v,d,hx,mem,ia,av,hv,meet,nd,ba.order.trans _ _ _ meet.1 cut.1 hd dq qp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
