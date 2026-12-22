import Formalizations.UniversalNull.FullRandom
import Formalizations.UniversalNull.CompleteImage
import Presentation

/-! Canonical presentation of full random forcing. The second-stage
carrier and relation are recomputed in the extension. Requiring the
order to be a relation on the carrier removes all extraneous entries. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Factor_d / factor_m (V D P) in M using K₀ :=
  ⟪∃ w, Formula.satisfies_isOmega_iff(w) ∧ full_sat_l(w,P,D,V) ∧
    ∀ v ∈ V, ∃ x ∈ D, ∃ y ∈ D, kpair_sat_l(v,x,y)⟫

def factor : UnarySchema 2 := {
  code := closedₛ factor_m (.bound 2) (.bound 1) .newest }

theoremₛ read_factor (η : Env M 3) : Formula.satisfies η factor.code.erase ↔
    Factor_d pairs (η.bound 2) (η.bound 1) (η.bound 0) :=
  factor_sat_l pairs Z.1 η (.bound 2) (.bound 1) .newest

theoremₛ factor_exists (hw : M.IsOmega w) (py : pow P w) :
    ∃ V D, Factor_d pairs V D P := by
  obtain_dep ⟨D,R,h⟩ := full_order Z hw py
  obtainₛ V,graph,ord := ⟪X,Y ∈ D | X ⊆ Y⟫ using pairs
  have pos : PositiveFamily_d pairs w P D V := by
    refine ⟨py,h.2.1.2.1,h.2.1.2.2.1,?_,h.2.1.2.2.2.2⟩
    exact fun X hx Y hy => (ord X Y).trans ⟨fun p => p.2.2,fun p => ⟨hx,hy,p⟩⟩
  obtain ⟨pre,top⟩ := positive_preorder Z pos
  refine ⟨V,D,w,hw,⟨h.1,pos,⟨pre.1,pre.2,fun X _ bad =>
    (KP.mem_irrefl_d kp D ((ord X D).mp bad).2.1).elim⟩,positive_ccc Z hw pos,top.2⟩,?_⟩
  intro v hv
  obtain_dep ⟨x,y,vxy⟩ := graph.1 v hv
  obtain ⟨hx,hy,_⟩ := (ord x y).mp ⟨v,vxy,hv⟩
  exact ⟨x,hx,y,hy,vxy⟩

theoremₛ factor_unique (first : Factor_d pairs V D P) (second : Factor_d pairs R B X) :
    V = R ∧ D = B ∧ P = X := by
  obtain_dep ⟨w,hw,h,graph⟩ := first
  obtain_dep ⟨u,hu,t,graph'⟩ := second
  have eq := Z.1.eq_of_same_members w u (fun x => ⟨hw.2 u hu.1 x,hu.2 w hw.1 x⟩)
  subst u
  have eq := Z.1.eq_of_same_members P X (fun x => (h.2.1.1 x).trans (t.2.1.1 x).symm)
  subst X
  have eq := Z.1.eq_of_same_members D B (fun x => (h.1 x).trans (t.1 x).symm)
  subst B
  refine ⟨Z.1.eq_of_same_members V R ?_,rfl,rfl⟩
  intro v
  constructor
  · intro hv
    obtain_dep ⟨x,hx,y,hy,p⟩ := graph v hv
    obtain_dep ⟨s,q,hs⟩ := (t.2.1.2.2.2.1 x hx y hy).mpr
      ((h.2.1.2.2.2.1 x hx y hy).mp ⟨v,p,hv⟩)
    exact (pairs).unique q p ▸ hs
  intro hv
  obtain_dep ⟨x,hx,y,hy,p⟩ := graph' v hv
  obtain_dep ⟨s,q,hs⟩ := (h.2.1.2.2.2.1 x hx y hy).mpr
    ((t.2.1.2.2.2.1 x hx y hy).mp ⟨v,p,hv⟩)
  exact (pairs).unique q p ▸ hs

theoremₛ presentation : Definable.Presentation.{u} factor := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro N z η
    obtain_dep ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l z)
    obtain_dep ⟨P,py⟩ := ZF.exists_powerSet (ZFC.models_zf_l z) w
    obtain_dep ⟨V,D,spec⟩ := factor_exists z hw py
    exact ⟨V,D,P,(read_factor z _).mpr spec⟩
  · intro N z η ρ first second
    exact factor_unique z ((read_factor z η).mp first) ((read_factor z ρ).mp second)
  intro N z η sat
  obtain_dep ⟨w,hw,h,_⟩ := (read_factor z η).mp sat
  obtain ⟨pre,top⟩ := positive_preorder z h.2.1
  exact ⟨pre,top,w,hw,ccc_proper_l h.2.2.1 z hw h.2.2.2.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
