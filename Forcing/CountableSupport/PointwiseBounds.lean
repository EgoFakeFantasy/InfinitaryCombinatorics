import CheckedIteration
import CountableBounds

/-! Strict pointwise cofinality of checked ground functions. We will use the whole ground function space, so arbitrary initial coordinates must also be covered. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

variable (M : Structure.{u}) in
set_predicate Lt_d / lt_m (f g) in M :=
  ⟪∀ i x y, entry_sat_l(i,x,f) → entry_sat_l(i,y,g) → x ∈ y⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Cofinal_d / cofinal_m (ω W) in M using I :=
  ⟪(∀ g ∈ W, Formula.satisfies_isFunctionFromTo_iff(g,ω,ω)) ∧
    ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,ω,ω) → ∃ g ∈ W, lt_sat_l(f,g)⟫

noncomputable def cofinalFormula : Formula 1 2 := cofinal_m (.bound 1) .newest

theorem closed : cofinalFormula.FreeClosed := cofinal_m_freeClosed _ _ rfl rfl

def Property (N : Structure.{u}) (z : N.Models ZFC) := Cofinal_d (pairing z)

theorem read (N : Structure.{u}) (z : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η cofinalFormula ↔ Property N z (η.bound 1) (η.bound 0) :=
  cofinal_sat_l (pairing z) z.1 η (.bound 1) .newest

theoremₛ full (hw : M.IsOmega ω) (space : M.IsFunctionSpace pairs W ω ω) :
    Cofinal_d pairs ω W := by
  refine ⟨fun _ => (space _).mp,?_⟩
  intro f hf
  obtainₛ g,fn,law := ⟪i ∈ ω ↦ y ∈ ω | ∃ x, entry_sat_l(i,x,f) ∧
    Formula.satisfies_isSuccessor_iff(y,x)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := hf.2.2 i hi
    obtain_dep ⟨y,xy,_⟩ := hw.1.2 x hx
    exact ⟨y,x,ix,xy⟩
  case unique =>
    rintro i _ a b ⟨x,ix,xa⟩ ⟨y,iy,yb⟩
    have eq := hf.1.2 i x y ix iy
    subst y
    exact xa.eq Z.1 yb
  case bound =>
    rintro i y _ ⟨x,ix,xy⟩
    obtain_dep ⟨a,xa,ha⟩ := hw.1.2 x (hf.output_mem_of_pairMember ix)
    exact xa.eq Z.1 xy ▸ ha
  refine ⟨g,(space g).mpr fn,?_⟩
  intro i x y ix iy
  obtain_dep ⟨_,a,ia,ay⟩ := (law i y).mp iy
  exact hf.1.2 i a x ia ix ▸ ay.predecessor_mem

theoremₛ lt_trans (hw : M.IsOmega ω) (hf : M.IsSetFunctionFromTo pairs f ω ω)
    (hg : M.IsSetFunctionFromTo pairs g ω ω) (hh : M.IsSetFunctionFromTo pairs h ω ω)
    (fg : Lt_d M f g) (gh : Lt_d M g h) : Lt_d M f h := by
  intro i x z ix iz
  obtain_dep ⟨y,_,iy⟩ := hg.2.2 i (hf.input_mem_of_pairMember ix)
  exact ((hw.isOrdinal kp).mem (hh.output_mem_of_pairMember iz)).transitive y
    (gh i y z iy iz) x (fg i x y ix iy)

theoremₛ lt_image {N : Structure.{u}} (z : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hf : M.IsSetFunctionFromTo pairs f ω ω) (hg : M.IsSetFunctionFromTo pairs g ω ω) :
    Lt_d N (e f) (e g) ↔ Lt_d M f g := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  constructor
  · exact fun lt i x y ix iy => (image_member_l e inj all).mp
      (lt _ _ _ ((edge _ _ _).mp ix) ((edge _ _ _).mp iy))
  have ff : N.IsSetFunctionFromTo (pairing z) (e f) (e ω) (e ω) := image_function_l e inj all hf
  have fg : N.IsSetFunctionFromTo (pairing z) (e g) (e ω) (e ω) := image_function_l e inj all hg
  intro lt i x y ix iy
  obtain ⟨a,_,rfl⟩ := (all ω i).mp (ff.input_mem_of_pairMember ix)
  obtain ⟨b,_,rfl⟩ := (all ω x).mp (ff.output_mem_of_pairMember ix)
  obtain ⟨c,_,rfl⟩ := (all ω y).mp (fg.output_mem_of_pairMember iy)
  exact (image_member_l e inj all).mpr (lt a b c ((edge _ _ _).mpr ix) ((edge _ _ _).mpr iy))

variable (M : Structure.{u}) in
set_predicate Window_d / window_m (F i y) in M :=
  ⟪∀ j g x, (j ∈ i ∨ j = i) → entry_sat_l(j,g,F) → entry_sat_l(i,x,g) → x ∈ y⟫

/-- One old function bounds the ith values of the first i+1 choices.
The equal-index case matters at the transition to a new prefix. -/
theoremₛ diagonal (hw : M.IsOmega ω) (cof : Cofinal_d pairs ω W)
    {F A} (seq : M.IsSetFunctionFromTo pairs F ω A)
    (good : ∀ j g, Entry_d M j g F → M.IsSetFunctionFromTo pairs g ω ω) :
    ∃ h, M.mem h W ∧ ∀ i y, Entry_d M i y h → Window_d M F i y := by
  let η := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := { code := closedₛ window_m (.bound 2) (.bound 1) .newest }
  have law i y : φ.denote η i y ↔ Window_d M F i y :=
    readₛ window_sat_l M Z.1 ((η.push i).push y) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,choice⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := ω) (by
    intro i hi
    obtainₛ E,ev,read := ⟪j ∈ ω ↦ x ∈ ω | ∃ g, entry_sat_l(j,g,F) ∧ entry_sat_l(i,x,g)⟫ using pairs
    case total =>
      intro j hj
      obtain_dep ⟨g,_,jg⟩ := seq.2.2 j hj
      obtain_dep ⟨x,_,ix⟩ := (good j g jg).2.2 i hi
      exact ⟨x,g,jg,ix⟩
    case unique =>
      rintro j _ x y ⟨f,jf,ix⟩ ⟨g,jg,iy⟩
      have eq := seq.1.2 j f g jf jg
      subst g
      exact (good j f jf).1.2 i x y ix iy
    case bound => exact fun j x _ ⟨g,jg,ix⟩ => (good j g jg).output_mem_of_pairMember ix
    obtain_dep ⟨y,hy,bound⟩ := ZF.omega_prefix_bound_l zf hw ev hi
    refine ⟨y,hy,(law i y).mpr ?_⟩
    intro j g x le jg ix
    exact bound j x (le.imp_right (Z.1.eq_of_same_members j i)) ((read j x).mpr ⟨seq.input_mem_of_pairMember jg,g,jg,ix⟩))
  obtain_dep ⟨h,hh,lt⟩ := cof.2 f fn
  refine ⟨h,hh,?_⟩
  intro i y iy j g x le jg ix
  have hy := (cof.1 h hh).output_mem_of_pairMember iy
  obtain_dep ⟨z,_,iz⟩ := fn.2.2 i ((cof.1 h hh).input_mem_of_pairMember iy)
  exact ((hw.isOrdinal kp).mem hy).transitive z (lt i z y iz iy) x
    ((law i z).mp (choice i z iz) j g x le jg ix)

end Bounding
end InfinitaryCombinatorics.CountableSupport
