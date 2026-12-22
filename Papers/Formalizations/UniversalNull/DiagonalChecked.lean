import Formalizations.UniversalNull.DiagonalOldClopen

/-! Lift the ground modulus of absolute continuity, testing every clopen
and every precision in the receiving model. -/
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

variable {Q f' g' : M.Domain}
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
  (hw : M.IsOmega w) (nat : N₀.IsOmega (ι w))
include Z Z' inj all hw nat

omit hw nat in
theoremₛ check_uniform (unif : Uniform_d M w f) :
    Uniform_d N₀ (ι w) (ι f) := by
  intro i hi
  obtain_dep ⟨n,hn,rfl⟩ := (all w i).mp hi
  obtain_dep ⟨m,hm,mod⟩ := unif n hn
  refine ⟨ι m,(image_member_l ι inj all).mpr hm,?_⟩
  intro x y u v xy uv xu
  obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all xy
  obtain_dep ⟨c,d,cd,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all uv
  exact (old_agree ι inj all).mpr (mod a b c d ab cd ((old_agree ι inj all).mp xu))

omit hw nat in
theoremₛ check_twin (a : Twin_d pairs w P f g) :
    Twin_d (pairing Z') (ι w) (ι P) (ι f) (ι g) := by
  refine ⟨image_function_l ι inj all a.1,image_function_l ι inj all a.2.1,?_,
    check_uniform Z Z' ι inj all a.2.2.2.1,check_uniform Z Z' ι inj all a.2.2.2.2⟩
  have edge := image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨u,v,uv,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all xy
    exact (edge v u g).mp ((a.2.2.1 u v).mp uv)
  intro yx
  obtain_dep ⟨v,u,vu,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all yx
  exact (edge u v f).mp ((a.2.2.1 u v).mpr vu)

theoremₛ checked_small (py : pow P w) (fn : M.IsSetFunctionFromTo pairs f P P)
    (sf : SmallPre_d pairs w P f) {P' f' : N₀.Domain} (py' : N₀.IsPowerSetOf P' (ι w))
    (fn' : N₀.IsSetFunctionFromTo (pairing Z') f' P' P') (ext : Extends_d N₀ (ι w) P' (ι f) f') :
    SmallPre_d (pairing Z') (ι w) P' f' := by
  intro i hi
  obtain_dep ⟨k,hk,rfl⟩ := (all w i).mp hi
  obtain_dep ⟨l,hl,law⟩ := sf k hk
  refine ⟨ι l,(image_member_l ι inj all).mpr hl,?_⟩
  intro X' Y' cl' pre' small
  obtain_dep ⟨X,cl,tx⟩ := old_clopen Z Z' ι inj all hw nat py py' cl'
  obtain_dep ⟨Y,pre⟩ := pre_exists Z P f X
  have sy : M.MemberSubset Y P := fun y h => ((pre y).mp h).1
  have ty : ∀ y, M.mem y P → (N₀.mem (ι y) Y' ↔ M.mem y Y) := by
    intro y hy
    obtain_dep ⟨x,hx,yx⟩ := fn.2.2 y hy
    have yp := (py' (ι y)).mpr ((subset_iff ι inj all).mpr ((py y).mp hy))
    have xp := (py' (ι x)).mpr ((subset_iff ι inj all).mpr ((py x).mp hx))
    have e := (image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1 y x f).mp yx
    have e' := (ext (ι y) (ι x)).mpr ⟨yp,xp,fun _ _ _ _ =>
      ⟨ι y,ι x,e,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩
    exact (read_pre Z' fn' pre' e').trans ((tx x hx).trans (read_pre Z fn pre yx).symm)
  exact (check_tiny Z Z' ι inj all hw nat py sy ty hk).mpr (law X Y cl pre
    ((check_tiny Z Z' ι inj all hw nat py cl.1 tx hl).mp small))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
