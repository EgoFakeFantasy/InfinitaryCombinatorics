import Formalizations.UniversalNull.DeterminedBits

/-! Relative clopen mass comparison by injections changing only a
bounded initial segment. This formulation is preserved under conjugation
by a uniform prefix replacement on an input rectangle. -/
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
set_predicate TailEq_d / tailEq_m (n x y) in M :=
  ⟪∀ i, i ∉ n → (i ∈ x ↔ i ∈ y)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Fits_d / fits_m (w X Y) in M using I₀ :=
  ⟪∃ n ∈ w, ∃ f, Formula.satisfies_isInjectionFromTo_iff(f,X,Y) ∧
    ∀ x y, entry_sat_l(x,y,f) → tailEq_sat_l(n,x,y)⟫

theoremₛ fits_words (wa : Words_d M m X A) (wb : Words_d M m Y B)
    (nm : M.MemberSubset n m)
    (ff : M.IsSetInjectionFromTo pairs f X Y)
    (tail : ∀ x y, ent x y f → TailEq_d M n x y) : card A B := by
  obtainₛ g,fg,read := ⟪x ∈ A ↦ y ∈ B | entry_sat_l(x,y,f)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,_,xy⟩ := ff.1.2.2 x ((wa x).mp hx).1
    exact ⟨y,xy⟩
  case unique => exact fun x _ y z => ff.1.1.2 x y z
  case bound =>
    intro x y hx xy
    refine (wb y).mpr ⟨ff.1.output_mem_of_pairMember xy,?_⟩
    intro i hi
    exact Classical.byCases (nm i) (fun off => ((wa x).mp hx).2 i ((tail x y xy i off).mpr hi))
  exact ⟨g,fg,fun x y v xv yv => ff.2 x y v ((read x v).mp xv).2 ((read y v).mp yv).2⟩

include hw py in
theoremₛ fits_of_words (hn : M.mem n w) (cx : Clopen_d M w P X) (cy : Clopen_d M w P Y)
    (dx : Decided_d M P X n) (dy : Decided_d M P Y n)
    (wa : Words_d M n X A) (wb : Words_d M n Y B) (le : card A B) : Fits_d pairs w X Y := by
  obtain_dep ⟨f,ff⟩ := le
  have nw := (hw.isOrdinal kp).transitive.memberSubset hn
  obtainₛ g,fg,read := ⟪x ∈ X ↦ y ∈ Y | ∃ u v, entry_sat_l(u,v,f) ∧
    CantorMass.agree_sat_l(n,u,x) ∧ CantorMass.patch_sat_l(n,v,x,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨u,_,un,_,_,p⟩ := decompose Z n x
    have ux := patch_on p
    have up := (py u).mpr (fun i h => nw i (un i h))
    obtain_dep ⟨v,_,uv⟩ := ff.1.2.2 u ((wa u).mpr ⟨dx x hx u up (flip ux),un⟩)
    obtain_dep ⟨y,put⟩ := patch Z n v x
    exact ⟨y,u,v,uv,ux,put⟩
  case unique =>
    rintro x _ y z ⟨u,v,uv,ux,p⟩ ⟨i,j,ij,ix,q⟩
    have eq := same_on Z (link ux (flip ix)) ((wa u).mp (ff.1.input_mem_of_pairMember uv)).2
      ((wa i).mp (ff.1.input_mem_of_pairMember ij)).2
    subst i
    exact patch_unique Z p ((ff.1.1.2 u j v ij uv) ▸ q)
  case bound =>
    rintro x y hx ⟨u,v,uv,_,p⟩
    have hv := ((wb v).mp (ff.1.output_mem_of_pairMember uv)).1
    exact dy v hv y ((py y).mpr (patch_sub p ((py v).mp (cy.1 v hv)) ((py x).mp (cx.1 x hx)))) (patch_on p)
  refine ⟨n,hn,g,⟨fg,?_⟩,?_⟩
  · intro x y z xz yz
    obtain_dep ⟨_,u,v,uv,ux,p⟩ := (read x z).mp xz
    obtain_dep ⟨_,i,j,ij,iy,q⟩ := (read y z).mp yz
    have vn := ((wb v).mp (ff.1.output_mem_of_pairMember uv)).2
    have eq := same_on Z (link (patch_on p) (flip (patch_on q))) vn
      ((wb j).mp (ff.1.output_mem_of_pairMember ij)).2
    subst j
    have eq := ff.2 u i v uv ij
    subst i
    exact recover Z p q vn (link (flip ux) iy)
  intro x y xy
  obtain_dep ⟨_,u,v,uv,_,p⟩ := (read x y).mp xy
  exact fun _ off => patch_off p ((wb v).mp (ff.1.output_mem_of_pairMember uv)).2 off

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
