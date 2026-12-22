import Formalizations.UniversalNull.TailComparison

/-! Finite cancellation for a binary partition, used at a common
deciding level. No comparison of external cardinalities occurs. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

variable (M : Structure.{u}) in
set_predicate TwoParts_d / twoParts_m (X A B) in M :=
  ⟪(∀ x, x ∈ X ↔ x ∈ A ∨ x ∈ B) ∧ ∀ x ∈ A, x ∉ B⟫

theoremₛ join_injections (sx : TwoParts_d M X A B) (sy : TwoParts_d M Y C D)
    (ff : M.IsSetInjectionFromTo pairs f A C) (fg : M.IsSetInjectionFromTo pairs g B D) :
    ∃ h, M.IsSetInjectionFromTo pairs h X Y ∧ ∀ x y, ent x y h → ent x y f ∨ ent x y g := by
  obtainₛ h,fh,read := ⟪x ∈ X ↦ y ∈ Y | entry_sat_l(x,y,f) ∨ entry_sat_l(x,y,g)⟫ using pairs
  case total =>
    intro x hx
    rcases (sx.1 x).mp hx with a|b
    · obtain_dep ⟨y,_,xy⟩ := ff.1.2.2 x a
      exact ⟨y,.inl xy⟩
    obtain_dep ⟨y,_,xy⟩ := fg.1.2.2 x b
    exact ⟨y,.inr xy⟩
  case unique =>
    rintro x _ y z (a|b) (c|d)
    · exact ff.1.1.2 x y z a c
    · exact (sx.2 x (ff.1.input_mem_of_pairMember a) (fg.1.input_mem_of_pairMember d)).elim
    · exact (sx.2 x (ff.1.input_mem_of_pairMember c) (fg.1.input_mem_of_pairMember b)).elim
    exact fg.1.1.2 x y z b d
  case bound =>
    rintro x y _ (a|b)
    · exact (sy.1 y).mpr (.inl (ff.1.output_mem_of_pairMember a))
    exact (sy.1 y).mpr (.inr (fg.1.output_mem_of_pairMember b))
  refine ⟨h,⟨fh,?_⟩,fun x y xy => ((read x y).mp xy).2⟩
  intro x y z xz yz
  rcases ((read x z).mp xz).2 with a|b <;> rcases ((read y z).mp yz).2 with c|d
  · exact ff.2 x y z a c
  · exact (sy.2 z (ff.1.output_mem_of_pairMember a) (fg.1.output_mem_of_pairMember d)).elim
  · exact (sy.2 z (ff.1.output_mem_of_pairMember c) (fg.1.output_mem_of_pairMember b)).elim
  exact fg.2 x y z b d

include hw in
theoremₛ sum_alternative (fx : fin X) (sx : TwoParts_d M X A B) (sy : TwoParts_d M Y C D)
    (le : card X Y) : card A C ∨ card B D := by
  rcases CantorMass.total Z A C with yes|⟨f,ff⟩
  · exact .inl yes
  rcases CantorMass.total Z B D with yes|⟨g,fg⟩
  · exact .inr yes
  obtain_dep ⟨h,fh,law⟩ := join_injections Z sy sx ff fg
  obtainₛ W,ran := ⟪ranₛ(h)⟫
  have sub : M.MemberSubset W X := by
    intro x hx
    obtain_dep ⟨y,yx⟩ := (ran x).mp hx
    exact fh.1.output_mem_of_pairMember yx
  have small : card Y W := by
    refine ⟨h,⟨fh.1.1,fh.1.2.1,?_⟩,fh.2⟩
    intro y hy
    obtain_dep ⟨x,_,yx⟩ := fh.1.2.2 y hy
    exact ⟨x,(ran x).mpr ⟨y,yx⟩,yx⟩
  have all := exhaust Z hw fx sub (CantorMass.trans Z le small)
  have bij : M.Equinumerous pairs C A := by
    refine ⟨f,ff,?_⟩
    intro x hx
    obtain_dep ⟨y,yx⟩ := (ran x).mp (all x ((sx.1 x).mpr (.inl hx)))
    have edge := (law y x yx).resolve_right (fun e => sx.2 x hx (fg.1.output_mem_of_pairMember e))
    exact ⟨y,ff.1.input_mem_of_pairMember edge,edge⟩
  obtain_dep ⟨j,hj⟩ := bij.symm zf pairs
  exact .inl ⟨j,hj.1⟩

include hw in
theoremₛ fits_add (sx : TwoParts_d M X A B) (sy : TwoParts_d M Y C D)
    (first : Fits_d pairs w A C) (second : Fits_d pairs w B D) : Fits_d pairs w X Y := by
  obtain_dep ⟨n,hn,f,ff,tf⟩ := first
  obtain_dep ⟨m,hm,g,fg,tg⟩ := second
  obtain_dep ⟨h,fh,law⟩ := join_injections Z sx sy ff fg
  obtain_dep ⟨l,hl,nl,ml⟩ := join_nat Z hw hn hm
  exact ⟨l,hl,h,fh,fun x y xy i hi => (law x y xy).elim
    (fun a => tf x y a i (fun e => hi (nl i e))) (fun a => tg x y a i (fun e => hi (ml i e)))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
