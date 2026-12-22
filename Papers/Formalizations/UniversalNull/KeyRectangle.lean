import Formalizations.UniversalNull.QuietAbove
import Formalizations.UniversalNull.SourceTransfer

/-! Contradict simultaneous target avoidance with a retained source majority. -/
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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable (small : fin L) (hN : M.mem N w) (lay : Layout_d M P a₀ N L)
local_alias "plus" => M.IsOrdinalAddition pairs

variable (Λ : kpair_convention_l.Interpretation M) in
/-- The automorphism of conditions acts in the pullback direction.
The second factor is fixed. -/
set_predicate OverKey_d / overKey_m (w P B R b A T C X i Γ Δ q₀ q₁ s₀) in M using Λ :=
  ⟪∀ σ γ, entry_sat_l(σ,γ,Γ) → ∃ ρ, keyInvariant_sat_l(w,P,B,R,b,A,T,C,X,i,σ,ρ) ∧
    entry_sat_l(s₀,s₀,ρ) ∧ ∀ q' j', entry_sat_l(q₀,q',γ) → entry_sat_l(q',j',Δ) →
      entry_sat_l(j',q₁,ρ)⟫

include hw py onto bs stage part bs₀ old pos path leg res grid small hN lay in
/-- The single-input density argument, including the extra fixed factor. -/
theoremₛ retained_rectangle (hm : M.mem m w) (kept : Retained_d pairs w P i U d m L)
    (hp : M.mem X I)
    (hits : TailHits_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ L O o e Γ q₀ u)
    (ux : ent u x Δ₄) (sv : ent s₀ v Φ) (meet : Meet_d pairs D V x v d₁) (nz : d₁ ≠ z)
    (motion : OverKey_d pairs w P B R b A T C X i Γ Δ q₀ q₁ s₀)
    (strong : Robust_d pairs w P B R b X U d r)
    (low : ∀ p, M.mem p B → ent p q₁ R → ent p s₀ R → ent p r R) :
    HasRectangle_d M I J Δ₄ Φ X := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨l,Q,σ,γ,q',j',p,hl,fq,send,sg,qq,qj,hp',pj,ps,miss⟩ :=
    quiet_above Z hw py enum onto bs stage part bs₀ old pos path leg res grid small hN lay
      hp no hits ux sv meet nz
  obtain_dep ⟨ρ,inv,ss,move⟩ := motion _ _ sg
  obtain_dep ⟨y,py'⟩ := inv.1.total p hp'
  have hy := (inv.1.domain _ _ py').2
  have yr := low y hy ((inv.1.order _ _ _ _ py' (move _ _ qq qj)).mp pj)
    ((inv.1.order _ _ _ _ py' ss).mp ps)
  have hx := ((part.1 _).mp hp).1
  obtain_dep ⟨c,hc,t',I',ct,ci,maj⟩ := retained_majority Z hw py enum onto stage kept hx strong hy yr
  exact transfer_miss Z hw py enum onto stage hx inv send fq hl miss py'
    hm hc ct ci maj

include hw py onto bs stage part bs₀ old pos path leg res grid small hN lay in
/-- The single-input density argument, including the extra fixed factor. -/
theoremₛ key_rectangle (hn : M.mem n w) (ha : M.mem a P)
    (cyl : Tube_d M P n a U) (nj : M.MemberSubset n j) (hj : M.mem j w)
    (hk : M.mem i K₀) (sel : Selected_d M P K₀ j Y)
    (key : ∀ i' x, ent i' x Y ↔ i' = i ∧ M.mem x U)
    (hs : M.mem s w) (ds : M.mem d s) (add : plus m j s) (jm : M.mem j m)
    (src : Sources_d M K₀ j m Y L) (remn : Remainder_d pairs w P K₀ j m Y L)
    (hp : M.mem X I)
    (hits : TailHits_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ L O o e Γ q₀ u)
    (ux : ent u x Δ₄) (sv : ent s₀ v Φ) (meet : Meet_d pairs D V x v d₁) (nz : d₁ ≠ z)
    (motion : OverKey_d pairs w P B R b A T C X i Γ Δ q₀ q₁ s₀)
    (strong : Robust_d pairs w P B R b X U d r)
    (low : ∀ p, M.mem p B → ent p q₁ R → ent p s₀ R → ent p r R) :
    HasRectangle_d M I J Δ₄ Φ X :=
  retained_rectangle Z hw py enum onto bs stage part bs₀ old pos path leg res grid small hN lay
    (ZF.ordinalAddition_mem_omega zf pairs hw hj hs add)
    (source_partition Z hw py hn ha cyl nj hj hk sel key hs ds add jm src remn)
    hp hits ux sv meet nz motion strong low

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
