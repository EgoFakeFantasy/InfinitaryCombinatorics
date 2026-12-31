import Formalizations.UniversalNull.QuietTrack
import Formalizations.UniversalNull.GridCopies

/-! One bound in the model's own omega works for every coordinate in its finite test grid. -/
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

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate GridBound_d / gridBound_m (w P B R b X D V z Φ Ψ I L O e n d) in M using Λ :=
  ⟪∀ c ∈ L, ∃ h G, channel_sat_l(w,O,e,c,h) ∧ trackMap_sat_l(w,P,h,D,V,z,Φ,Ψ,G) ∧
    quietOn_sat_l(w,P,B,R,b,X,V,Φ,Ψ,I,G,n,d)⟫

set_predicate BelowBound_d / belowBound_m (w P B R b X D V z Φ Ψ I L O e y) in M using Λ :=
  ⟪∃ n ∈ w, ∃ d ∈ I, entry_sat_l(d,y,V) ∧ GridBound_d(w,P,B,R,b,X,D,V,z,Φ,Ψ,I,L,O,e,n,d)⟫
end

include stage part in
theoremₛ quiet_down (first : QuietOn_d M w P B R b X V Φ Ψ I G n d) (nl : M.MemberSubset n l)
    (hd : M.mem d I) (ht : M.mem t₁ I) (td : ent t₁ d V) :
    QuietOn_d M w P B R b X V Φ Ψ I G l t₁ := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := stage
  intro m hm lm a ha U p i j v cell maj pi uj jv r hr rt
  exact first _ hm (fun i hi => lm i (nl i hi)) _ ha _ _ _ _ _ cell maj pi uj jv _ hr
    (ba.order.trans _ _ _ ((part.1 _).mp hr).1 ((part.1 _).mp ht).1 ((part.1 _).mp hd).1 rt td)

include hw py onto bs stage part in
theoremₛ grid_bound (small : fin L) (copies : GridCopies_d pairs w P L O e D V z Φ Ψ X Y N)
    (hy : M.mem y I) (avoid : ∀ i, M.mem i N → ∀ s, M.mem s I → ent s y V → ¬ ent s i V) :
    BelowBound_d pairs w P B R b X D V z Φ Ψ I L O e y := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  have mem x (hx : M.mem x I) := ((part.1 x).mp hx).1
  obtainₛ U,pow := ⟪𝒫(L)⟫
  obtainₛ H',spec := ⟪K ∈ U | belowBound_sat_l(w,P,B,R,b,X,D,V,z,Φ,Ψ,I,K,O,e,y)⟫ using pairs
  apply finite_requirements Z hw small pow spec
  · intro K empty
    obtain_dep ⟨m,_,hm⟩ := hw.1.1
    exact ⟨m,hm,y,hy,ba.order.refl _ (mem _ hy),fun i hi => (empty i hi).elim⟩
  rintro K a L' _ ha ⟨n,hn,d,hd,dy,ready⟩ ins
  obtain_dep ⟨i,_,ai⟩ := copies.1.2.2 _ ha
  obtain_dep ⟨_,h,G,ch,track,xi⟩ := (copies.2.1 _ _).mp ai
  obtain_dep ⟨m,v,hm,hv,vd,quiet⟩ := quiet_track Z hw py enum onto bs stage part track xi hd
    (fun s hs sd => avoid i ((copies.2.2 i).mpr ⟨a,ai⟩) s hs
      (ba.order.trans _ _ _ (mem _ hs) (mem _ hd) (mem _ hy) sd dy))
  obtain_dep ⟨l,hl,nl,ml⟩ := join_nat Z hw hn hm
  refine ⟨l,hl,v,hv,ba.order.trans _ _ _ (mem _ hv) (mem _ hd) (mem _ hy) vd dy,?_⟩
  intro x hx
  rcases (ins x).mp hx with hK|rfl
  · obtain_dep ⟨h',G',ch',track',prev⟩ := ready x hK
    exact ⟨h',G',ch',track',quiet_down Z stage part prev nl hd hv vd⟩
  exact ⟨h,G,ch,track,quiet_down Z stage part quiet ml hv hv (ba.order.refl _ (mem _ hv))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
