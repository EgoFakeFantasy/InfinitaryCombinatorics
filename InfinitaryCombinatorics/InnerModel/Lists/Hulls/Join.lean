import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ProgramCase

/-! # One more operation in the joint graph

The product of two output graphs remembers both values. Closure under
the product yields closure under its factors. The same closed-set
comparison therefore controls all later restrictions.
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

include C in
theoremₛ zip_stronger (f : Fn0_d X X F) (g : Fn0_d X X G) (zip : Ra_zip_d X F G H) :
    Stronger (M := M) X H F ∧ Stronger (M := M) X H G := by
  have both U (cl : Ra_tclosed_d X H U) x (xu : M.mem x U) :
      ∃ a b, Rd_entry_d x a F ∧ Rd_entry_d x b G ∧ M.mem a U ∧ M.mem b U := by
    haveₛ⟨p,_,xp⟩ := zip.1.2.1 x (cl.1 _ xu)
    haveₛ⟨a,_,b,_,xa,xb,tag⟩ := zip.2 x p xp
    exact ⟨a,b,xa,xb,cl.2.1.unpair_l k (cl.2.2 x xu p xp) tag⟩
  constructor
  · intro U cl
    refine ⟨cl.1,cl.2.1,?_⟩
    intro x xu y xy
    haveₛ⟨a,_,xa,_,au,_⟩ := both U cl x xu
    exact (fn0_function_l k f).1.2 x a y xa xy ▸ au
  · intro U cl
    refine ⟨cl.1,cl.2.1,?_⟩
    intro x xu y xy
    haveₛ⟨_,b,_,xb,_,bu⟩ := both U cl x xu
    exact (fn0_function_l k g).1.2 x b y xb xy ▸ bu

variable (env : ProgramCase k w χ μ β s P X Y) (dst : Ra_measured_m k w μ P X Y O)
include env dst

theoremₛ OnClosed.zip (good : Guard (M := M) P μ s X Y dst.G β R)
    (f : Fn0_d X X F) (g : Fn0_d X X G) (zip : Ra_zip_d X F G H)
    (left : OnClosed (M := M) P μ s X R F) (right : OnClosed (M := M) P μ s X R G) :
    OnClosed (M := M) P μ s X R H := by
  intro U N W j cl a
  haveₛ⟨_,_,src,col⟩ := a.source C env.site dst (good.2.2.1 U cl)
  haveₛ⟨F',fw,f',lf⟩ := left U N W j cl a
  haveₛ⟨G',gw,g',lg⟩ := right U N W j cl a
  haveₛ⟨H',hw,srcZip⟩ := (src.tables_l Z).zip_l k fw gw f' g'
  refine ⟨H',hw,srcZip.1,?_⟩
  intro V vu cv
  obtain ⟨one,two⟩ := zip_stronger C f g zip
  haveₛ⟨_,_,_,_,sn,sx,m⟩ := col.emb
  exact (m.s0_l I).zip_link_l Z sn sx (src.base_l Z).trans (dst.base_l Z).trans
    (src.base_l Z).closed (dst.base_l Z).closed f' g' srcZip.1 f g zip.1
    (lf V vu (one V cv)) (lg V vu (two V cv))
    (fun _ _ _ _ => srcZip.value_l k f' g') (fun _ _ _ _ => zip.value_l k f g)

theoremₛ Guard.extend (good : Guard (M := M) P μ s X Y dst.G β R)
    (fy : M.mem F Y) (fn : Fn0_d X X F) (part : OnClosed (M := M) P μ s X R F) :
    ∃ S, Guard (M := M) P μ s X Y dst.G β S ∧ Stronger (M := M) X S R ∧
      Stronger (M := M) X S F ∧ Tracks (M := M) P μ s X S F := by
  haveₛ⟨S,sy,join⟩ := (dst.tables_l Z).zip_l k good.1 fy good.2.1 fn
  obtain ⟨a,b⟩ := zip_stronger C good.2.1 fn join
  have both := OnClosed.zip C env dst good good.2.1 fn join good.2.2.2.1.onClosed part
  exact ⟨S,⟨sy,join.1,a.trans good.2.2.1,both.upgrade a (fun _ h => h),
    good.no_cover C env dst sy join.1 both⟩,a,b,part.upgrade a b⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
