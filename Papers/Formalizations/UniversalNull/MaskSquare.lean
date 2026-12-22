import Formalizations.UniversalNull.ColumnMaskSection
import Formalizations.UniversalNull.ProjectedDigits
import Formalizations.UniversalNull.ColumnSquare

/-! The entire ground measure algebra, including non-clopen masks, is transported by the input map. -/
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
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open BooleanZF Samples Samples.Average Samples.Disintegration Birth Prefix Support
variable {χ₀ χ δ₀ L₀ L₁ j₀ j₁ m₀ J₀ I₀ I₁ J₁ Q₀ : M.Domain}
    {h₀ h₁ : M.Domain}
    (pq : Projection_d pairs B R B₀ R₀ q) (sec : Section_d pairs B R B₀ R₀ q Δ)
    (ground : Full_d pairs w P N O) (orig : Regular_d M N O I J z)
    (book : ClosedBook_d M w P Λ)

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate MaskColumn_d / maskColumn_m (w P N I Λ B R b t C S D h) in M using Λ₀ :=
  ⟪∃ k l G, check_sat_l(b,w,k) ∧ check_sat_l(b,Λ,l) ∧
    coreTable_sat_l(w,P,N,I,B,R,b,k,t,l,C,G) ∧ Formula.satisfies_isFunctionFromTo_iff(h,I,D) ∧
    ∀ a Y, entry_sat_l(a,Y,h) ↔ a ∈ I ∧ eventClosure_sat_l(C,S,G,a,Y)⟫

include stage old hw py onto path pq sec ground orig book in
theoremₛ mask_square
    (left : MaskColumn_d pairs w P N I Λ B₀ R₀ b₀ t₀ C₀ S₀ K₀ h₀)
    (right : MaskColumn_d pairs w P N I Λ B R b t C S D h₁) (ai : M.mem a I) :
    ∃ X Y, ent a X h₀ ∧ ent a Y h₁ ∧ ent X Y h := by
  obtain_dep ⟨u₀,v₀,G₀,ck₀,cl₀,tab₀,ff₀,map₀⟩ := left
  obtain_dep ⟨u,v,G,ck,cl,tab,ff,map⟩ := right
  have hom := path.1
  obtain_dep ⟨X,hX,ax⟩ := ff₀.2.2 _ ai
  obtain_dep ⟨y,hy,ay⟩ := ff.2.2 _ ai
  obtain_dep ⟨x,hx,xx⟩ := hom.function.2.2 _ hX
  refine ⟨X,y,ax,ay,?_⟩
  suffices eq : x = y from eq ▸ xx
  have st := old
  obtain_dep ⟨ord₀,hb₀,top₀,_,_,names₀,_,step₀,big₀,_,_,_,_,_,_,reg₀,_⟩ := st
  have st := stage
  obtain_dep ⟨ord,hb,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,alg,_⟩ := st
  have oz := Z.1.eq_of_same_members o z (fun i => iff_of_false (reg₀.2.1 i) (reg.2.1 i))
  subst o
  apply equal_by_sections Z ord step big reg alg hw py names enum onto hx hy
  intro Ω gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have hp := (gen.proper _ gp).1
  have gb := gen.upward _ _ gp hb (top _ hp)
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have nat := (checked_law Z (preserves_zfc_l ord Z gen) ι inj all hw py).1
  have random := Prefix.read_full_random Z ord gen ι hw py names inj all hb gb va vt vp
  let Ω₀ := projected M B₀ R₀ q Ω
  have gs : Generic_d M B₀ R₀ B₀ Ω₀ := project_generic Z ord₀ pq gen
  obtain_dep ⟨r,gr⟩ := gs.inhabited
  have hr := (gs.proper _ gr).1
  have gb₀ := gs.upward _ _ gr hb₀ (top₀ _ hr)
  obtain_dep ⟨e,ce,ei,ef,j,ji,jf,comm,_⟩ := section_extension Z ord₀ ord pq hb₀ top₀ gen sec gb ι chk
  obtain_dep ⟨A₀',va₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names₀.1
  obtain_dep ⟨T₀',vt₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names₀.2.1
  obtain_dep ⟨P₀',vp₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names₀.2.2.1
  have nat₀ := (checked_law Z (preserves_zfc_l ord₀ Z gs) e ei ef hw py).1
  have rand₀ := Prefix.read_full_random Z ord₀ gs e hw py names₀ ei ef hb₀ gb₀ va₀ vt₀ vp₀
  obtain_dep ⟨r₀,first,low⟩ := image_section Z ord₀ step₀ big₀ reg₀ gs va₀ vt₀ gb₀ e ei ef ce
    hw py book vp₀ ground orig ck₀ cl₀ tab₀ ff₀ map₀ rand₀ nat₀ ax
  obtain_dep ⟨r₁,last,high⟩ := image_section Z ord step big reg gen va vt gb ι inj all chk hw py book vp
    ground orig ck cl tab ff map random nat ay
  refine column_mask_section Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random hom
    ?_ ?_ old ord₀ gs va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ j ji jf comm ground book xx first low last high
  · intro U y u uy yu
    obtain_dep ⟨v,uv,yv⟩ := path.2.2 _ _ uy
    exact hom.function.1.2 _ _ _ yv yu ▸ uv
  intro i y u iy yu s
  obtain_dep ⟨v,l,iv,vl,yl⟩ := path.2.1 _ _ iy
  rw [hom.function.1.2 _ _ _ yu yl,column_hits Z gen va vt gb stage vl]
  change _ ↔ _ ∧ projected M B₀ R₀ q Ω i
  rw [← section_pull Z ord₀ sec gen]
  exact and_congr Iff.rfl ⟨fun h => ⟨v,iv,h⟩,fun ⟨v',iv',h⟩ =>
    (sec.1.1.2 _ _ _ iv' iv) ▸ h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
