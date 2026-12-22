import Formalizations.UniversalNull.Ground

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

variable (M : Structure.{u}) in
set_predicate Enumerates_d / enumerates_m (f Y h I X) bound in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ X ∧ ∃ i ∈ I, ∃ v, entry_sat_l(x,v,h) ∧ entry_sat_l(i,v,f)⟫

theoremₛ enumerate_subset (sub : M.MemberSubset Y X) (small : card Y I)
    (inj : M.IsSetInjectionFromTo pairs h W c) (inside : M.MemberSubset X W)
    (mark : M.mem X W) :
    ∃ f, fn f I c ∧ Enumerates_d M f Y h I X := by
  obtain_dep ⟨g,gg⟩ := small
  obtain_dep ⟨b,hb,xb⟩ := inj.1.2.2 X mark
  obtainₛ f,ff,read := ⟪i ∈ I ↦ v ∈ c |
    (∃ x, entry_sat_l(x,i,g) ∧ entry_sat_l(x,v,h)) ∨
    ((¬ ∃ x, entry_sat_l(x,i,g)) ∧ v = b)⟫ using pairs
  case total =>
    intro i _
    by_cases p : ∃ x, ent x i g
    · obtain_dep ⟨x,xi⟩ := p
      obtain_dep ⟨v,_,xv⟩ := inj.1.2.2 x (inside x (sub x (gg.1.input_mem_of_pairMember xi)))
      exact ⟨v,.inl ⟨x,xi,xv⟩⟩
    exact ⟨b,.inr ⟨p,rfl⟩⟩
  case unique =>
    rintro i _ v u (⟨x,xi,xv⟩ | ⟨nx,vb⟩) (⟨y,yi,yu⟩ | ⟨ny,ub⟩)
    · exact inj.1.1.2 y v u (gg.2 x y i xi yi ▸ xv) yu
    · exact (ny ⟨x,xi⟩).elim
    · exact (nx ⟨y,yi⟩).elim
    exact vb.trans ub.symm
  case bound =>
    rintro i v _ (⟨x,_,xv⟩ | ⟨_,vb⟩)
    · exact inj.1.output_mem_of_pairMember xv
    exact vb.symm ▸ hb
  refine ⟨f,ff,?_⟩
  intro x
  constructor
  · intro hx
    obtain_dep ⟨i,hi,xi⟩ := gg.1.2.2 x hx
    obtain_dep ⟨v,_,xv⟩ := inj.1.2.2 x (inside x (sub x hx))
    exact ⟨sub x hx,i,hi,v,xv,(read i v).mpr ⟨hi,.inl ⟨x,xi,xv⟩⟩⟩
  rintro ⟨hx,i,_,v,xv,iv⟩
  rcases ((read i v).mp iv).2 with ⟨y,yi,yv⟩ | ⟨_,vb⟩
  · exact inj.2 y x v yv xv ▸ gg.1.input_mem_of_pairMember yi
  exact (KP.mem_irrefl_d kp X (inj.2 x X b (vb ▸ xv) xb ▸ hx)).elim

/-- Uniform cardinal bound on the small subsets, including the empty
one. The set X itself is the unused value outside X. -/
theoremₛ small_subsets (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w c)
    (level : Ground.Level_d pairs k c) (si : card I k) (sx : card X c)
    (spec : ∀ Y, M.mem Y A → M.MemberSubset Y X ∧ card Y I) : card A c := by
  obtainₛ U,one := ⟪{X}⟫
  obtainₛ W,join := ⟪X ∪ U⟫
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  have su : card U w := by
    obtainₛ g,gg,read := ⟪x ∈ U ↦ i ∈ w | i = o⟫ using pairs
    exact ⟨g,gg,fun x y _ hx hy => ((one x).mp ((read x _).mp hx).1).trans
      ((one y).mp ((read y _).mp hy).1).symm⟩
  obtain_dep ⟨h,ih⟩ := ZF.infinite_union_two_l pairs zf hw inf sx (CantorMass.trans Z su inf.2) join
  obtainₛ F,space := ⟪I ⟶ c⟫ using pairs
  let η := (((Definable.nilEnv X).push X).push I).push h
  let φ : BinarySchema 3 := {code := closedₛ[enumerates_m_freeClosed] enumerates_m}
  have read Y f : φ.denote η Y f ↔ Enumerates_d M f Y h I X :=
    readₛ enumerates_sat_l M Z.1 ((η.push Y).push f)
  obtain_dep ⟨g,gg,get⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := A) (Y := F) (by
    intro Y hy
    obtain_dep ⟨sub,bound⟩ := spec Y hy
    obtain_dep ⟨f,ff,dec⟩ := enumerate_subset Z sub bound ih
      (fun x hx => (join x).mpr (.inl hx)) ((join X).mpr (.inr ((one X).mpr rfl)))
    exact ⟨f,(space f).mpr ff,(read Y f).mpr dec⟩)
  refine CantorMass.trans Z ⟨g,gg,?_⟩ (level.2.2 I F si space)
  intro X₀ X₁ f a b
  exact Z.1.eq_of_same_members _ _ fun x =>
    (((read X₀ f).mp (get X₀ f a)) x).trans (((read X₁ f).mp (get X₁ f b)) x).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
