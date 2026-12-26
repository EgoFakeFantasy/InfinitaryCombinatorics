import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerWindow
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerRows

/-! # The two possible adjacent operations over a bounded relation

The ordinary lower hull reflects the existence of an injection into χ.
At grade zero the same role is played by the numbering component.
通常等级用单射的存在性反射，零级下方用弱图的编号分量。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable {ν' η θ σ γ α τ ρ : M.Domain}
variable (site : PowerSite k w χ β s i A X)
include C site

theoremₛ PowerSite.grade_down (ord : Ra_ordered_d A X L)
    (grade : Ra_grade_d k w A X L n G H) (cl : Ra_tclosed_d X G U)
    (su : M.MemberSubset s U) (yb : M.mem y β) (yu : M.mem y U) :
    M.MemberSubset y U := by
  haveₛ⟨a,oa,lx⟩ := ord.level
  haveₛ⟨g,og,ox⟩ := ord.order
  haveₛ⟨c,R,sx⟩ := spred_exists_l I Z ⟨y,cl.1 _ yu⟩ (site.trans C _ (site.ax C))
  have low : M.MemberSubset χ U := fun _ h => su _ (site.low C _ h)
  have sw := cl.skolem_l Z site.omega oa lx og ox sx grade
    (fun _ h => low _ (site.limit.1.transitive _ site.wc _ h))
  haveₛ⟨_,_,sub⟩ := smdl_substructure_l I Z sx.1 cl.1 ⟨y,yu⟩
  have elem := sw.elementary_l Z site.omega oa lx og ox sx (fun _ _ => Iff.rfl) yu sub
  haveₛ⟨N,B,h,j,_,_,ln,_,iso,emb,bij,inv,_⟩ :=
    ra_sigma1_hull_collapse_l Z site.omega oa lx sx sub elem
  have tn := ja_value_trans_l K₀ ln
  have cc := (inv χ χ).mpr (iso.fixed_l Z tn su site.ordinal.transitive χ site.succ.predecessor_mem)
  haveₛ⟨x,_,xy⟩ := bij.2 y yu
  haveₛ⟨f,fx,inj⟩ := site.num y yb
  haveₛ⟨g',f',gf,inj'⟩ := image_number Z emb tn (site.trans C) cc xy fx
    ((co_inj0_iff_l k).mp inj)
  exact numbered_down C cl.2.1 low (bij.1.1.output_mem_of_pairMember gf) inj'

theoremₛ PowerSite.grades (cover : GradedCover k w X A s β)
    (cf : M.IsCofinality I ν β) (wn : M.mem w ν) :
    ∃ G F, M.IsSetFunctionFromTo I G X X ∧ M.IsSetFunctionFromTo I F X X ∧
      (∀ U, Ra_tclosed_d X G U → M.MemberSubset s U →
        ∀ y, M.mem y β → M.mem y U → M.MemberSubset y U) ∧
      PlainFill (M := M) X F s β ∧ ¬ PlainFill (M := M) X G s β ∧
      ((∃ L, ThinPair k w χ β A X A L G F) ∨
        ∃ L n m H, AdjacentGrades k w A χ X A L n m G H F) := by
  haveₛ⟨g,L,n,og,ord,G,H,grade,fill⟩ := cover
  have ordered : Ra_ordered_d A X L := ⟨site.level,g,og,ord⟩
  obtainₛ D,read := ⟪m ∈ w | CoversAt(w,X,A,L,s,β,m)⟫
  haveₛ⟨m,md,least⟩ := KP.mem_minimal_exists_d k
    ⟨n,(read _).mpr ⟨grade.unfold_l.1,G,H,grade,fill⟩⟩
  haveₛ⟨mw,F,S,high,hit⟩ := (read _).mp md
  rcases high.unfold_l.2.2 with zero | ⟨r,rm,R,B,succ,low,_⟩
  · haveₛ⟨T,step⟩ := ja_step_exists_l K₀ A X
    haveₛ⟨L',G',F',pair,_,_⟩ := thin_pair Z site.omega site.level (site.traced C)
      step site.regular.1.1 site.bx site.cb site.num
    have eq := ordered.congr_l Z pair.order fun _ _ => Iff.rfl
    subst L'
    obtain rfl := zero.2.unique_l Z (pair.flag (Z := Z))
    exact ⟨G',F,fn0_function_l k pair.weak.function,high.functions_l.1,
      fun _ cl su _ => pair.weak.down C cl (fun _ h => su _ (site.low C _ h)),hit,
      pair.weak.not_fill C site.omega cf wn ordered site.limit site.cb site.bx
        site.regular site.num site.succ,.inl ⟨L,pair⟩⟩
  refine ⟨R,F,low.functions_l.1,high.functions_l.1,
    fun _ cl su _ => site.grade_down C ordered low cl su,hit,?_,
    .inr ⟨L,r,m,B,site.level,site.bx _ site.cb,site.traced C,ordered,low,succ,S,high⟩⟩
  exact fun h => least r ((read _).mpr ⟨low.unfold_l.1,R,B,low,h⟩) rm

end InfinitaryCombinatorics.DoddJensen.Guessing
