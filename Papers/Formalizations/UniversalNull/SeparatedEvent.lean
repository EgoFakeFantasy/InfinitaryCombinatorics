import Formalizations.UniversalNull.BoxWitness
import Formalizations.UniversalNull.StageSlot
import Formalizations.UniversalNull.RejectedSlots
import Formalizations.UniversalNull.DominantCell
import Formalizations.UniversalNull.SliceTransfer

/-! Every positive event meets a separated clopen. Compute the separated majority inside a first-stage generic extension and lift a common condition back to the original two-step order. -/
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

include hw py onto stage part small idx in
theoremₛ separated_event (hp : M.mem p I) :
    ∃ m U i x, M.mem m w ∧ Clopen_d M w P U ∧ (∃ y, M.mem y U) ∧
      (∀ u, M.mem u U → SeparatedTapes_d M w Ω Ω₀ m u) ∧ ent U i Ψ ∧ M.mem x p ∧ M.mem x i := by
  have st := stage
  obtain_dep ⟨ord,hb,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,_,_,ev,cm,_⟩ := st
  obtain ⟨hd,nz⟩ := (part.1 _).mp hp
  obtain_dep ⟨x,hx⟩ := nonempty_open Z reg nz
  have op := (reg.1 _).mp hd
  have xc := (op.1 _ hx).1
  obtain_dep ⟨q,s,xq,sw,hq,_⟩ := (step.conditions _).mp xc
  obtain_dep ⟨Γ,g,gq⟩ := internal_generic_l ord enum onto hq.1 hq.2.1
  have gb := g.upward q b gq hb hq.2.2
  obtain_dep ⟨e,ch,all,inj⟩ := check_map_l ord zf g gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Γ) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Γ) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Γ) names.2.2.1
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Γ)
    (show Name_d M B s from ⟨W,sw,step.closed⟩)
  have random := read_full_random Z ord g e hw py names inj all hb gb va vt vp
  have ez := preserves_zfc_l ord Z g
  have hs := (two_step_fiber_l ord zf g step gb va s').mpr ⟨x,q,s,xc,gq,xq,vs⟩
  have dense := ((checked_law Z ez e inj all hw py).2 _ random.2.1.1).1
  obtain_dep ⟨m,U,hm,cu,ne,_,sep,U',ex,dom⟩ :=
    old_majority Z hw py small idx ez e inj all random hs (CantorMass.full hw P)
      (fun y h => dense.2 y (((random.1 _).mp hs).1.1 y h))
  obtain_dep ⟨i,_,ui⟩ := cm.1 _ cu
  obtain_dep ⟨a,slot,pr⟩ := stage_slot Z hw py enum onto stage ui ne
  obtain_dep ⟨r,v,ar,vr,hv,exp⟩ := slot_value Z ord top names step g va vp gb e ch inj all ev.1 slot
  have eq := ez.1.eq_of_same_members v U' (fun y => (exp y).trans (ex y).symm)
  subst v
  obtain_dep ⟨t',ts,tu⟩ := box_overlap ez random hs hv dom
  obtain_dep ⟨d,_,_,_,_,_,dx,da⟩ := two_step_common_l ord zf g step big va vt xc slot.1
    xq ar gq gb vs vr ts.1 ts.2.2 tu
  exact ⟨m,U,i,d,hm,cu,ne,sep,ui,op.2.1 _ _ xc dx hx,pr.1.2.1 _ _ slot.1 da pr.2.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
