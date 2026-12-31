import Formalizations.UniversalNull.SeparatedEvent
import Formalizations.UniversalNull.BoxPartition

/-! The finite partition of a separated clopen by disjoint key cells has at least one member meeting the original event. -/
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
theoremₛ separated_row (hp : M.mem p I) :
    ∃ Q U i d, CellRow_d pairs w P Ω Q ∧ TrackBox_d M w P Ω₀ Q U ∧
      ent U i Ψ ∧ Meet_d pairs D V i p d ∧ d ≠ z := by
  obtain_dep ⟨m,X,v,x,hm,cx,ne,sep,xv,xp,xv'⟩ :=
    separated_event Z hw py enum onto stage part small idx hp
  obtain_dep ⟨H',fh,cl,_,un,_,grid⟩ := box_partition Z hw py small idx cx ne hm sep
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,ba,_,_,cm,_⟩ := stage
  have hd := ((part.1 _).mp hp).1
  have hv := (cm.2 _ _ xv).2.1
  obtain_dep ⟨n,neg⟩ := ba.imp _ _ hd ba.bot_mem
  apply Classical.byContradiction
  intro no
  have vn : ent v n V := by
    apply (cm.2 _ _ xv).2.2.2.2 H' fh cl (fun _ h => (un _).mp h) n neg.1
    intro U hu i ui
    obtain_dep ⟨_,_,Q,row,box⟩ := grid _ hu
    have hi := (cm.2 _ _ ui).2.1
    obtain_dep ⟨d,meet⟩ := ba.meet _ _ hi hd
    exact (neg.adjoint_l pairs ba.order hi meet).mpr
      ((show d = z from Classical.byContradiction fun nz => no ⟨Q,U,i,d,row,box,ui,meet,nz⟩).symm ▸
        ba.order.refl _ ba.bot_mem)
  obtain_dep ⟨d,meet⟩ := ba.meet _ _ hv hd
  have zero := ba.order.antisymm _ _ meet.1 ba.bot_mem ((neg.2 _ hv).mp vn _ meet) (ba.bot_le _ meet.1)
  exact reg.2.1 x (zero ▸ (ropen_meet_values_l zf reg.1 reg.2.2 ba.toBoolean_d hv hd meet x).mpr ⟨xv',xp⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
