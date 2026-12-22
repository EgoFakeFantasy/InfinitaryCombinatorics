import Formalizations.UniversalNull.HalfDensity
import Formalizations.UniversalNull.DiagonalRealization

/-! Transfer the half test across a nonsingular homeomorphism whenever
its inverse preserves bounded changes on the region being compared. -/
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
variable (twin : Twin_d pairs w P f g) (small : SmallPre_d pairs w P f)
    (cu : Clopen_d M w P U) (pre : Pre_d M P f U W)

variable (M : Structure.{u}) in
set_predicate TailMap_d / tailMap_m (w U g) in M :=
  ⟪∀ n ∈ w, ∃ m ∈ w, ∀ x ∈ U, ∀ y ∈ U, tailEq_sat_l(n,x,y) →
    ∀ a b, entry_sat_l(x,a,g) → entry_sat_l(y,b,g) → tailEq_sat_l(m,a,b)⟫

include twin cu in
theoremₛ pull_fits (subX : M.MemberSubset X U) (subY : M.MemberSubset Y U)
    (locality : TailMap_d M w U g) (fit : Fits_d pairs w X Y)
    (ax : Pre_d M P f X A) (by' : Pre_d M P f Y B) : Fits_d pairs w A B := by
  obtain_dep ⟨n,hn,h,fh,tail⟩ := fit
  obtain_dep ⟨m,hm,law⟩ := locality n hn
  obtainₛ r,fr,read := ⟪a ∈ A ↦ b ∈ B | ∃ x y,
    entry_sat_l(a,x,f) ∧ entry_sat_l(x,y,h) ∧ entry_sat_l(b,y,f)⟫ using pairs
  case total =>
    intro a ha
    obtain_dep ⟨_,x,hx,ax'⟩ := (ax a).mp ha
    obtain_dep ⟨y,hy,xy⟩ := fh.1.2.2 x hx
    obtain_dep ⟨b,_,yb⟩ := twin.2.1.2.2 y (cu.1 y (subY y hy))
    exact ⟨b,x,y,ax',xy,(twin.2.2.1 b y).mpr yb⟩
  case unique =>
    rintro a _ b c ⟨x,y,ax',xy,by₁⟩ ⟨u,v,au,uv,cv⟩
    have eq := twin.1.1.2 a x u ax' au
    subst u
    have eq := fh.1.1.2 x y v xy uv
    subst v
    exact twin.2.1.1.2 y b c ((twin.2.2.1 b y).mp by₁) ((twin.2.2.1 c y).mp cv)
  case bound =>
    rintro a b _ ⟨x,y,_,xy,by₁⟩
    exact (read_pre Z twin.1 by' by₁).mpr (fh.1.output_mem_of_pairMember xy)
  refine ⟨m,hm,r,⟨fr,?_⟩,?_⟩
  · intro a b c ac bc
    obtain_dep ⟨_,x,y,ax',xy,cy⟩ := (read a c).mp ac
    obtain_dep ⟨_,u,v,bu,uv,cv⟩ := (read b c).mp bc
    have eq := twin.1.1.2 c y v cy cv
    subst v
    have eq := fh.2 x u y xy uv
    subst u
    exact twin.2.1.1.2 x a b ((twin.2.2.1 a x).mp ax') ((twin.2.2.1 b x).mp bu)
  intro a b ab
  obtain_dep ⟨_,x,y,ax',xy,by₁⟩ := (read a b).mp ab
  exact law x (subX x (fh.1.input_mem_of_pairMember xy)) y (subY y (fh.1.output_mem_of_pairMember xy))
    (tail x y xy) a b ((twin.2.2.1 a x).mp ax') ((twin.2.2.1 b y).mp by₁)

include twin small cu pre in
theoremₛ pull_half (locality : TailMap_d M w U g) (st : Pre_d M P f s t)
    (low : AtMostHalf_d pairs w P U s) : AtMostHalf_d pairs w P W t := by
  intro i hi
  obtain_dep ⟨j,hj,control⟩ := pre_error Z twin small hi
  obtain_dep ⟨V,X,Y,ev,cx,cy,part,fit,cover⟩ := low j hj
  obtain_dep ⟨D,vd⟩ := pre_exists Z P f V
  obtain_dep ⟨A,xa⟩ := pre_exists Z P f X
  obtain_dep ⟨B,yb⟩ := pre_exists Z P f Y
  have ca := pre_clopen Z twin.1 twin.2.2.2.1 cx xa
  have cb := pre_clopen Z twin.1 twin.2.2.2.1 cy yb
  refine ⟨D,A,B,control V D ev vd,ca,cb,⟨?_,?_⟩,pull_fits Z twin cu
    (fun x h => (part.1 x).mpr (.inl h)) (fun x h => (part.1 x).mpr (.inr h)) locality fit xa yb,?_⟩
  · intro a
    by_cases ha : M.mem a P
    · obtain_dep ⟨x,_,ax⟩ := twin.1.2.2 a ha
      rw [read_pre Z twin.1 pre ax,read_pre Z twin.1 xa ax,read_pre Z twin.1 yb ax]
      exact part.1 x
    exact iff_of_false (fun h => ha ((pre a).mp h).1) (fun h => ha (h.elim (ca.1 a) (cb.1 a)))
  · intro a ha hb
    obtain_dep ⟨x,_,ax⟩ := twin.1.2.2 a (ca.1 a ha)
    exact part.2 x ((read_pre Z twin.1 xa ax).mp ha) ((read_pre Z twin.1 yb ax).mp hb)
  intro a ha aw no
  obtain_dep ⟨_,x,hx,ax⟩ := (st a).mp ha
  exact (read_pre Z twin.1 xa ax).mpr (cover x hx ((read_pre Z twin.1 pre ax).mp aw)
    (fun h => no ((read_pre Z twin.1 vd ax).mpr h)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
