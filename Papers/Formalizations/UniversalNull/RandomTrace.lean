import Formalizations.UniversalNull.RandomStep
import Formalizations.UniversalNull.PrefixEvent
import Formalizations.UniversalNull.CompactValue
import RandomFinite

/-! Extend a clopen subset of a dense set of reals to all reals by
its tree. The extension is unique and respects finite unions computed
in the larger model. -/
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

section
variable (M : Structure.{u})
set_predicate DenseReals_d / denseReals_m (w P Q) in M :=
  ⟪Q ⊆ P ∧ ∀ x ∈ P, ∀ n ∈ w, ∃ y ∈ Q, CantorMass.agree_sat_l(n,x,y)⟫

set_predicate Expand_d / expand_m (w P X Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ P ∧ inTree_sat_l(w,X,x)⟫
end

include Z in
theoremₛ expand (w P X : M.Domain) : ∃ Y, Expand_d M w P X Y := by
  obtainₛ Y,cut := ⟪x ∈ P | inTree_sat_l(w,X,x)⟫
  exact ⟨Y,cut⟩

include Z in
theoremₛ expand_at (hw : M.IsOmega w) (dense : DenseReals_d M w P Q)
    (ext : Expand_d M w P X Y)
    (hn : M.mem n w) (dec : Decided_d M Q X n) (hx : M.mem x P) :
    M.mem x Y ↔ ∃ y, M.mem y X ∧ CantorMass.Agree_d M n x y := by
  refine ⟨fun h => ((ext x).mp h).2 n hn,?_⟩
  rintro ⟨y,hy,xy⟩
  refine (ext x).mpr ⟨hx,?_⟩
  intro i hi
  obtain_dep ⟨l,hl,nl,il⟩ := join_nat Z hw hn hi
  obtain_dep ⟨v,hv,xv⟩ := dense.2 x hx l hl
  exact ⟨v,dec y hy v hv (link (flip xy) (trim nl xv)),trim il xv⟩

include Z in
theoremₛ expand_clopen (hw : M.IsOmega w) (dense : DenseReals_d M w P Q)
    (cl : Clopen_d M w Q X) (ext : Expand_d M w P X Y) :
    Clopen_d M w P Y ∧ ∀ x, M.mem x Q → (M.mem x Y ↔ M.mem x X) := by
  obtain_dep ⟨n,hn,dec⟩ := cl.2
  refine ⟨⟨fun _ h => ((ext _).mp h).1,n,hn,?_⟩,?_⟩
  · intro x hx y hy xy
    obtain_dep ⟨v,hv,xv⟩ := ((ext x).mp hx).2 n hn
    exact (expand_at Z hw dense ext hn dec hy).mpr ⟨v,hv,link (flip xy) xv⟩
  intro x hx
  refine (expand_at Z hw dense ext hn dec (dense.1 x hx)).trans ⟨?_,fun h => ⟨x,h,agree_self n x⟩⟩
  rintro ⟨y,hy,xy⟩
  exact dec y hy x hx (flip xy)

include Z in
theoremₛ expand_unique (hw : M.IsOmega w) (dense : DenseReals_d M w P Q)
    (cl : Clopen_d M w P Y) (trace : ∀ x, M.mem x X ↔ M.mem x Q ∧ M.mem x Y) :
    Expand_d M w P X Y := by
  obtain_dep ⟨n,hn,dec⟩ := cl.2
  intro x
  constructor
  · intro hx
    refine ⟨cl.1 x hx,?_⟩
    intro i hi
    obtain_dep ⟨l,hl,nl,il⟩ := join_nat Z hw hn hi
    obtain_dep ⟨y,hy,xy⟩ := dense.2 x (cl.1 x hx) l hl
    exact ⟨y,(trace y).mpr ⟨hy,dec x hx y (dense.1 y hy) (trim nl xy)⟩,trim il xy⟩
  rintro ⟨hx,tree⟩
  obtain_dep ⟨y,hy,xy⟩ := tree n hn
  exact dec y ((trace y).mp hy).2 x hx (flip xy)

theoremₛ expand_null (hw : M.IsOmega w) (py : pow P w) (dense : DenseReals_d M w P Q)
    (cl : Clopen_d M w Q X) (ext : Expand_d M w P X Y) :
    ¬ Null_d pairs w P Y ↔ ∃ x, M.mem x X := by
  obtain ⟨cy,trace⟩ := expand_clopen Z hw dense cl ext
  constructor
  · intro pos
    obtain_dep ⟨n,hn,_⟩ := cl.2
    have member : ∃ x, M.mem x Y := by
      apply Classical.byContradiction
      intro none
      exact pos (CantorMass.singleton Z hw py ((py w).mpr (fun _ h => h))
        (fun x h => (none ⟨x,h⟩).elim))
    obtain_dep ⟨x,hx⟩ := member
    obtain_dep ⟨y,hy,_⟩ := ((ext x).mp hx).2 n hn
    exact ⟨y,hy⟩
  rintro ⟨x,hx⟩
  exact Prefix.event_positive Z hw py cy ⟨x,(trace x (cl.1 x hx)).mpr hx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
