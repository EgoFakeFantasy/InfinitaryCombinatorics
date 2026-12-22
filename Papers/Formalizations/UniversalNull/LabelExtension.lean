import Formalizations.UniversalNull.PositivePresentation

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

/- The new labels avoid the entire old set. Russell separation suffices,
    even without a rank calculation for ordered pairs. -/
include Z in
theoremₛ fresh_tag (K : M.Domain) : ∃ t, ∀ x Y, KPair_d M x t Y → ¬M.mem x K := by
  obtainₛ U,un := ⟪⋃K⟫
  obtainₛ V,uv := ⟪⋃U⟫
  obtainₛ t,cut := ⟪u ∈ V | ¬ u ∈ u⟫
  refine ⟨t,?_⟩
  rintro x Y ⟨s,r,_,pr,px⟩ hx
  have tv := (uv t).mpr ⟨r,(un r).mpr ⟨_,hx,(px r).mpr (.inr rfl)⟩,(pr t).mpr (.inl rfl)⟩
  have nt : ¬M.mem t t := fun h => ((cut t).mp h).2 h
  exact nt ((cut t).mpr ⟨tv,nt⟩)

theoremₛ extend_labels (inj : M.IsSetInjectionFromTo pairs f K D) :
    ∃ A g, M.MemberSubset K A ∧ M.IsSetBijectionFromTo pairs g A D ∧
      ∀ x Y, ent x Y f → ent x Y g := by
  obtain_dep ⟨t,fresh⟩ := fresh_tag Z K
  obtainₛ T,one := ⟪{t,t}⟫
  obtainₛ U,prod' := ⟪T × D⟫ using pairs
  obtainₛ L,un := ⟪K ∪ U⟫
  obtainₛ h,fh,rule := ⟪Y ∈ D ↦ x ∈ L | entry_sat_l(x,Y,f) ∨
    ((¬ ∃ p, entry_sat_l(p,Y,f)) ∧ kpair_sat_l(x,t,Y))⟫ using pairs
  case total =>
    intro Y _
    by_cases yes : ∃ p, ent p Y f
    · obtain_dep ⟨p,py⟩ := yes
      exact ⟨p,.inl py⟩
    obtain_dep ⟨x,px⟩ := (pairs).total t Y
    exact ⟨x,.inr ⟨yes,px⟩⟩
  case unique =>
    rintro Y _ x y (xy|⟨nx,xx⟩) (yy|⟨ny,yx⟩)
    · exact inj.2 x y Y xy yy
    · exact (ny ⟨x,xy⟩).elim
    · exact (nx ⟨y,yy⟩).elim
    exact kpair_unique_l M Z.1 xx yx
  case bound =>
    rintro Y x hy (xy|⟨_,px⟩)
    · exact (un _).mpr (.inl (inj.1.input_mem_of_pairMember xy))
    exact (un _).mpr (.inr ((prod' x).mpr ⟨t,(one _).mpr (.inl rfl),Y,hy,px⟩))
  have hi : M.IsSetInjective pairs h := by
    intro X Y x hx hy
    rcases ((rule X x).mp hx).2 with xx|⟨_,kx⟩ <;>
      rcases ((rule Y x).mp hy).2 with xy|⟨_,ky⟩
    · exact inj.1.1.2 x X Y xx xy
    · exact (fresh _ _ ky (inj.1.input_mem_of_pairMember xx)).elim
    · exact (fresh _ _ kx (inj.1.input_mem_of_pairMember xy)).elim
    exact (kpair_injective_l M kx ky).2
  obtainₛ A,ra := ⟪ranₛ(h)⟫
  obtainₛ g,fg,read := ⟪x ∈ A ↦ Y ∈ D | entry_sat_l(Y,x,h)⟫ using pairs
  case total => exact fun x => (ra x).mp
  case unique => exact fun x _ X Y => hi X Y x
  case bound => exact fun _ _ _ hx => fh.input_mem_of_pairMember hx
  have old x Y (xy : ent x Y f) : ent Y x h :=
    (rule _ _).mpr ⟨inj.1.output_mem_of_pairMember xy,.inl xy⟩
  have sub : M.MemberSubset K A := by
    intro x hx
    obtain_dep ⟨Y,_,xy⟩ := inj.1.2.2 x hx
    exact (ra x).mpr ⟨Y,old x Y xy⟩
  refine ⟨A,g,sub,⟨⟨fg,?_⟩,?_⟩,fun x Y xy =>
    (read _ _).mpr ⟨sub x (inj.1.input_mem_of_pairMember xy),old x Y xy⟩⟩
  · exact fun x y Y xx yy => fh.1.2 Y x y ((read _ _).mp xx).2 ((read _ _).mp yy).2
  intro Y hy
  obtain_dep ⟨x,_,yx⟩ := fh.2.2 Y hy
  have ha := (ra _).mpr ⟨Y,yx⟩
  exact ⟨x,ha,(read _ _).mpr ⟨ha,yx⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
