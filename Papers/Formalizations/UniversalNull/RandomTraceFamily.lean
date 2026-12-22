import Formalizations.UniversalNull.RandomTrace

/-! Every finite cover by clopen traces in a dense subspace covers
the corresponding full-space events. The family and its common decision
level may themselves be new. -/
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

include Z in
theoremₛ expand_union (hw : M.IsOmega w) (dense : DenseReals_d M w P Q)
    (fin : Finite_d pairs w I) (cl : ∀ A, M.mem A I → Clopen_d M w Q A)
    (un : M.IsUnionOf X I) (ext : Expand_d M w P X Y) :
    ∀ x, M.mem x Y ↔ M.mem x P ∧ ∃ A, M.mem A I ∧ InTree_d M w A x := by
  obtain_dep ⟨n,hn,dec⟩ := decide_family Z hw fin cl
  intro x
  constructor
  · intro xy
    obtain ⟨xp,tree⟩ := (ext x).mp xy
    obtain_dep ⟨y,hy,xy⟩ := tree n hn
    obtain_dep ⟨A,ha,ya⟩ := (un y).mp hy
    obtain_dep ⟨B,ab⟩ := expand Z w P A
    exact ⟨xp,A,ha,((ab x).mp ((expand_at Z hw dense ab hn (dec A ha) xp).mpr ⟨y,ya,xy⟩)).2⟩
  rintro ⟨xp,A,ha,tree⟩
  refine (ext x).mpr ⟨xp,?_⟩
  intro m hm
  obtain_dep ⟨y,hy,xy⟩ := tree m hm
  exact ⟨y,(un y).mpr ⟨A,ha,hy⟩,xy⟩

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate TraceLaw_d / traceLaw_m (w Q) in M using K₀ :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ ∀ P, Formula.satisfies_isPowerSet_iff(P,w) →
    denseReals_sat_l(w,P,Q) ∧
    ∀ X, CantorMass.clopen_sat_l(w,Q,X) →
      ∃ Y, expand_sat_l(w,P,X,Y) ∧ CantorMass.clopen_sat_l(w,P,Y) ∧
        (∀ x ∈ Q, x ∈ Y ↔ x ∈ X) ∧ (¬ CantorMass.null_sat_l(w,P,Y) ↔ ∃ x, x ∈ X) ∧
        (∀ U, CantorMass.clopen_sat_l(w,P,U) → (∀ x, x ∈ X ↔ x ∈ Q ∧ x ∈ U) →
          Formula.satisfies_extensionalEq_iff_eq(U,Y)) ∧
        ∀ I, finite_sat_l(w,I) → (∀ A ∈ I, CantorMass.clopen_sat_l(w,Q,A)) →
          Formula.satisfies_isUnion_iff(X,I) → ∀ x, x ∈ Y ↔ x ∈ P ∧ ∃ A ∈ I, inTree_sat_l(w,A,x)⟫
end

theoremₛ trace_law (hw : M.IsOmega w)
    (dense : ∀ P, pow P w → DenseReals_d M w P Q) : TraceLaw_d pairs w Q := by
  refine ⟨hw,?_⟩
  intro P py
  have d := dense P py
  refine ⟨d,?_⟩
  intro X cl
  obtain_dep ⟨Y,ext⟩ := expand Z w P X
  obtain ⟨cy,trace⟩ := expand_clopen Z hw d cl ext
  refine ⟨Y,ext,cy,trace,expand_null Z hw py d cl ext,?_,
    fun _ fin cl un => expand_union Z hw d fin cl un ext⟩
  intro U cu eq
  have eu := expand_unique Z hw d cu eq
  exact Z.1.eq_of_same_members U Y (fun x => (eu x).trans (ext x).symm)

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
include Z Z' inj all

theoremₛ checked_law (hw : M.IsOmega w) (py : pow P w) :
    TraceLaw_d (pairing Z') (ι w) (ι P) := by
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  apply trace_law Z' nat
  intro X px
  constructor
  · intro y hy
    obtain_dep ⟨x,hx,rfl⟩ := (all P y).mp hy
    apply (px (ι x)).mpr
    intro i hi
    obtain_dep ⟨j,hj,rfl⟩ := (all x i).mp hi
    exact (image_member_l ι inj all).mpr ((py x).mp hx j hj)
  intro x _ n hn
  obtain_dep ⟨m,hm,rfl⟩ := (all w n).mp hn
  obtain_dep ⟨a,_,am,_,_,pa⟩ := decompose Z' (ι m) x
  obtainₛ W,pw := ⟪𝒫(m)⟫
  have power := RandomCode.finite_power Z Z' ι inj all hw nat ⟨m,hm,CantorMass.refl Z m⟩ pw
  obtain_dep ⟨y,hy,rfl⟩ := (all W a).mp ((power a).mpr am)
  have yp := (py y).mpr (fun j h => (hw.isOrdinal kp).transitive m hm j ((pw y).mp hy j h))
  exact ⟨ι y,(image_member_l ι inj all).mpr yp,flip (patch_on pa)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
