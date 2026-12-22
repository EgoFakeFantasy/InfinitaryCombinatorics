import Formalizations.UniversalNull.FineRow
import Formalizations.UniversalNull.TablePositivity

/-! Choose the base condition and the reduced region before the old sampler chooses a table. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support

include hw in
theoremₛ restore_row (hn : M.mem n w) (dn : M.mem d n)
    (split : TwoParts_d M L U W) (tiny : Tiny_d pairs w n W)
    (row : FineRow_d pairs w P U n E O) : FineRow_d pairs w P L d E O := by
  obtain_dep ⟨he,ne,cells,sub,T,small,cover⟩ := row
  obtainₛ A,un := ⟪T ∪ W⟫
  refine ⟨he,ne,cells,?_,A,pair_cost Z hw hn dn small tiny (fun x => (un x).mp),?_⟩
  · intro i B ib
    obtain ⟨bu,low⟩ := sub i B ib
    exact ⟨fun x hx => (split.1 x).mpr (.inl (bu x hx)),
      soften Z low ((hw.isOrdinal kp).mem hn |>.transitive d dn) (fun _ h => h)⟩
  intro x hx out
  rcases (split.1 _).mp hx with xu | xw
  · exact cover x xu (fun h => out ((un x).mpr (.inl h)))
  exact (out ((un x).mpr (.inr xw))).elim

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate RowFloor_d / rowFloor_m (w P z B R D V Φ Ψ T) in M using Λ₀ :=
  ⟪∀ X ∈ D, ¬ Formula.satisfies_extensionalEq_iff_eq(X,z) →
    ∀ L, CantorMass.clopen_sat_l(w,P,L) → (∃ x, x ∈ L) → ∀ d ∈ w,
    ∃ p ∈ B, ∃ U, CantorMass.clopen_sat_l(w,P,U) ∧ (∃ x, x ∈ U) ∧ ∃ n ∈ w,
    ∀ E O, fineRow_sat_l(w,P,U,n,E,O) → fineRow_sat_l(w,P,L,d,E,O) ∧
    ∀ F A g r χ y W, tableChart_sat_l(w,P,F,O,A,g) → entry_sat_l(A,r,Ψ) →
      inputChange_sat_l(P,D,V,z,Φ,Ψ,g,r,χ) → entry_sat_l(X,y,χ) →
      rpr_sat_l(B,R,B,p,W) → markFloor_sat_l(w,T,y,W)⟫

include hw py onto stage part table in
theoremₛ row_floor : RowFloor_d pairs w P z B R D V Φ Ψ X₁ := by
  intro X hx nz L cl ne d hd
  obtain_dep ⟨n,hn,dn,big⟩ := room_to_shrink Z hw py cl ne hd
  obtain_dep ⟨a,H,u,m,cap,hu,cut,mz⟩ := fine_tube Z hw py enum onto stage part hx nz hn
  obtain_dep ⟨U,W,split,cu,_,nu,tiny,off⟩ := shrink_away Z hw py cl hn big a
  obtain_dep ⟨p,hp,low,_⟩ := uniform_floors Z hw py enum onto stage part table _ cut.1 mz
  refine ⟨p,hp,U,cu,nu,n,hn,?_⟩
  intro E O row
  refine ⟨restore_row Z hw hn dn split tiny row,?_⟩
  intro Γ A g r χ y N chart ar change xy pn
  obtain_dep ⟨miss,σ,_,i,G,h,l,_,prefix'⟩ := chart
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  have ud := (cm.2 _ _ hu).2.1
  have ur : ent u r V := by
    apply clopen_cut Z hw py enum onto stage part hu hu ar _ (meet_of_le_l pairs ba.order ud ud
      (ba.order.refl _ ud))
    intro x h _
    obtain ⟨xp,ax⟩ := (cap x).mp h
    refine (miss x).mpr ⟨xp,?_⟩
    rintro ⟨c,Y,cy,yy⟩
    exact off x ((row.2.2.2.1 c Y cy).1 _ yy) ax
  obtain ⟨mu,mx⟩ := meet_bounds_d pairs ba.order cut
  exact low _ _ _ _ _ _ _ _ _ _ _ _ prefix' ar change mx
    (ba.order.trans _ _ _ cut.1 ud (cm.2 _ _ ar).2.1 mu ur) xy pn

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
