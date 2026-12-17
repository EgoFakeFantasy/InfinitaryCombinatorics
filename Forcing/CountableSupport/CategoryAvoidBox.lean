import CategoryEstimate

/-! Diagonal escape from a meager superset of boxes. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

/-- If f escapes the estimate for R, the box of f contains a real
meeting all the rows of R. Each new nonzero digit at stage i is
paid for by one value f(n) with n beyond the threshold for that stage. -/
theoremₛ avoid_in_box (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ff : M.IsSetFunctionFromTo pairs f w w) (fg : M.IsSetFunctionFromTo pairs g w w)
    (cost : Estimate_d M w S R g) (no : ¬ LeStar M w f g) :
    ∃ x, M.mem x N ∧ Inside_d M f x ∧ Meets_d M w S R x := by
  obtainₛ X,mem := ⟪s ∈ S | inside_sat_l(f,s)⟫
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨s,fs⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset o w from fun i hi => (empty i hi).elim)
  have init : M.mem s X := (mem s).mpr ⟨(space.1 s).mpr ⟨o,ho,fs.1⟩,
    fun i _ ia => (empty i (fs.1.input_mem_of_pairMember ia)).elim⟩
  obtain_dep ⟨x,fx,meet,digits⟩ := fusion Z hw space.1 (fun t ht => ((mem t).mp ht).1) init (R := R) (by
    intro i hi t ht
    obtain ⟨ts,inside⟩ := (mem t).mp ht
    obtain_dep ⟨k,hk,above⟩ := cost t ts i hi
    obtain_dep ⟨n,hn,kn,a,y,na,ny,ya⟩ := escape Z hw ff fg no hk
    obtain_dep ⟨b,by',r,hr,tr,ir,digit,budget⟩ := above n hn kn y ny
    refine ⟨r,(mem r).mpr ⟨hr,?_⟩,tr,digit,r,hr,ir,fun _ h => h⟩
    intro j z jz
    rcases budget j z jz with old | zero | ⟨le,zb⟩
    · exact inside j z old
    · exact .inl zero
    have trans := ((hw.isOrdinal kp).mem (ff.output_mem_of_pairMember na)).transitive
    exact .inr ⟨n,a,le,na,trans b (trans y ya b by') z zb⟩)
  refine ⟨x,(space.2 x).mpr fx,?_,meet⟩
  intro i a ia
  obtain_dep ⟨r,hr,ar⟩ := digits i a ia
  exact ((mem r).mp hr).2 i a ar

/-- Containment of a whole box in the meager set forces domination.
The same estimate works for all contained boxes. -/
theoremₛ bound_boxes (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (small : Meager_d M w S Y) :
    ∃ g, M.mem g N ∧ ∀ f, M.mem f N → ∀ X, Box_d M N f X → M.MemberSubset X Y → LeStar M w f g := by
  obtain_dep ⟨R,dense,miss⟩ := small
  obtain_dep ⟨g,hg,cost⟩ := estimate Z hw space dense
  refine ⟨g,hg,fun f hf X box sub => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨x,hx,inside,meet⟩ := avoid_in_box Z hw space
    ((space.2 f).mp hf) ((space.2 g).mp hg) cost no
  exact miss x (sub x ((box x).mpr ⟨hx,inside⟩)) meet

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
