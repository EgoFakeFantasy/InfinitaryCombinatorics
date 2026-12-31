import Formalizations.UniversalNull.BoxConjugacy
import Formalizations.UniversalNull.TensorStage
import Formalizations.UniversalNull.FibreCompression
import Formalizations.UniversalNull.SliceTransfer

/-! On a genuine nonempty clopen of the original full random input, key-fixing invariance alone suffices for both density claims. -/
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

include hw py onto stage part cart fam grp alg pp rep small subΩ ne keys box up moves test in
theoremₛ box_local (us : ent U s Ψ) (hp : M.mem p I) (ps : ent p s V)
    (fixed : ∀ σ β, ent σ β Γ₁ → FixesKeys_d M σ → ent p p β) :
    (DenseBases_d pairs w P F₀ z B R Γ Ξ →
      ∃ θ, M.mem θ Ξ ∧ ∃ x, M.mem x I ∧ ent x p V ∧ InLift_d pairs D V z Φ Ψ θ x) ∧
    (ProductBases_d pairs w P F₀ z B R Γ Δ W' Θ →
      LiftRectangle_d pairs D V z I Φ Ψ Δ Θ p) := by
  have present : InputPresentation_d pairs w P z B R b D V Φ Ψ :=
    ⟨K,H,A,T,t,W,C,S,c,f,F,E,k,stage⟩
  obtain_dep ⟨base,Γ₀,read,acts,localTest⟩ := fibre_compression Z hw py cart fam (fun _ h => h)
    enum onto grp present part subΩ alg pp rep small ne keys test
  have bs : BooleanStage_d pairs B R := ⟨Y,L,z,alg,pp⟩
  have gen := tape_spanning Z hw py enum onto bs stage small ne _ keys
  obtain_dep ⟨i,hi⟩ := ne
  obtain_dep ⟨g,shift⟩ := key_shift Z hw subΩ keys.1
  have slice := key_slice Z hw py small subΩ keys.1 shift box
  obtain_dep ⟨G,track⟩ := free_track Z hw py enum onto bs stage shift.1 small hi
  obtain_dep ⟨N,ρ₀,L',iso⟩ := slice_map Z hw py enum onto bs stage part shift.1 track slice us small hi
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  have hN := (iso.2.2.1 _).mpr ⟨((part.1 _).mp hp).1,ps⟩
  have hom := iso.2.2.2.2.1
  have bij := iso.2.2.2.2.2.1
  obtain_dep ⟨q,hq,qp⟩ := bij.2 _ hN
  have fixed' : PackedFixed_d pairs w P Ω Ω₀ D V z Φ Ψ Γ₀ q := by
    intro σ γ entry
    obtain ⟨fix,sg⟩ := (read _ _).mp entry
    obtain_dep ⟨β,_,sb⟩ := up.1.2.2 _ (rep.1.input_mem_of_pairMember sg)
    obtain_dep ⟨τ,α,act,ten,move⟩ := moves _ _ _ sg sb
    obtain_dep ⟨δ,src,_,packed⟩ := acts _ _ entry
    have dst := complete_motion Z ba (label_aut Z up sb)
    have equiv := box_conjugacy Z hw py enum onto stage part track us iso subΩ keys.1 shift box
      fix act ten cart fam base sg src dst move packed gen
    obtain_dep ⟨r,hr,qr⟩ := src.function.2.2 _ hq
    obtain_dep ⟨v,_,rv⟩ := hom.function.2.2 _ hr
    have eq := dst.function.1.2 _ _ _ (equiv _ _ _ _ qr qp rv) (fixed _ _ sb fix)
    have rq := bij.1.2 _ _ _ (eq ▸ rv) qp
    exact ⟨δ,src,packed,rq ▸ qr⟩
  obtain ⟨early,rect⟩ := localTest _ ((slice_positive Z iso part qp).mpr hp) fixed'
  refine ⟨?_,fun legs =>
    slice_rectangle Z hw py stage part shift.1 track us iso ba qp (rect legs)⟩
  intro dense
  obtain_dep ⟨θ,hθ,x,hx,xq,mem⟩ := early dense
  exact ⟨θ,hθ,slice_earlier Z hw py stage part shift.1 track us iso ba qp hx xq mem⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
