import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ProgramRegular

/-! # A bounded copy for a specified parameter and domain

If every club hull on one fixed parameter reached the target, the
empty-input compression would already give a plain cover. At a proper
cut the old numbering of that cut bounds the copy strictly below X.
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

variable (env : ProgramCase k w χ μ β s P X Y) (dst : Ra_measured_m k w μ P X Y O)
include env dst

theoremₛ Guard.bounded (good : Guard (M := M) P μ s X Y dst.G β R)
    (px : M.mem p X) (vb : M.mem v β) :
    ∃ U ξ, Ra_tclosed_d X R U ∧ M.MemberSubset s U ∧ M.mem p U ∧ M.mem v U ∧
      M.mem β U ∧ M.mem μ U ∧ (∃ D, Oc_club_d μ D ∧ M.MemberSubset D U) ∧ M.mem ξ β ∧
      ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U := by
  have frame := good.frame C env dst good.1 good.2.1
  have site := env.site
  have bx := frame.trans _ env.top _ site.bm
  haveₛ⟨t,tx,pv⟩ := frame.closed.pair_l k px (frame.trans _ bx _ vb)
  haveₛ⟨l,lx,bm⟩ := frame.closed.pair_l k bx env.top
  haveₛ⟨q,qx,tag⟩ := frame.closed.pair_l k tx lx
  haveₛ⟨e,empty,_⟩ := site.omega.1.1
  haveₛ⟨ν,cf,wn⟩ := env.cofinality
  haveₛ⟨d,X₀,U₀,V,ux,it,bd⟩ := env.run
  apply Classical.byContradiction
  intro no
  apply good.2.2.2.2
  apply frame.zero C site env.below cf wn ux it dst.step bd empty
  refine ⟨q,qx,?_⟩
  intro x xb D cd H h
  apply Classical.byContradiction
  intro out
  have orig := h
  haveₛ⟨_,_,low⟩ := orig
  haveₛ⟨ξ,ib,U,⟨_,hi,lo⟩,seg⟩ := h.row Z site.cut.1.1 (frame.down H h.closed low.1)
    (fun sub => out (sub x xb))
  have cl := lo.2.2.2.1
  obtain ⟨tu,lu⟩ := cl.2.1.unpair_l k (lo.2.2.1 _ hi.2.1) tag
  obtain ⟨pu,vu⟩ := cl.2.1.unpair_l k tu pv
  obtain ⟨bu,mu⟩ := cl.2.1.unpair_l k lu bm
  exact no ⟨U,ξ,cl,lo.1,pu,vu,bu,mu,⟨D,cd,lo.2.1⟩,ib,seg⟩

theoremₛ Guard.draw_below (good : Guard (M := M) P μ s X Y dst.G β R)
    (px : M.mem p X) (vb : M.mem v β) :
    ∃ U N W j B b, Ra_tclosed_d X R U ∧ Drawing (M := M) P μ s U N W j ∧
      ClubCollapse k P μ X dst.V U N B b j ∧ M.MemberSubset W X ∧ M.mem p U ∧
      M.mem v N ∧ ∀ z, M.mem z v → Rd_entry_d z z j := by
  have site := env.site
  haveₛ⟨U,ξ,cl,su,pu,vu,bu,mu,⟨D,cd,du⟩,ib,seg⟩ := good.bounded C env dst px vb
  haveₛ⟨N,B,b,j,col⟩ := site.draw C dst (good.2.2.1 U cl) su mu cd du
  have ci := (seg _).mpr ⟨site.cb,su _ site.cs⟩
  haveₛ⟨_,_,_,rows,all⟩ := site.charts
  haveₛ⟨_,⟨f,_,if'⟩,g,gx,ig⟩ := all ξ ib ci
  have inj := rows.2.2.1 ξ f if'
  obtain ⟨fn,back⟩ := rows.2.2.2 ξ g ig χ ci
  have sur : M.IsSetSurjectiveOnto I g χ ξ := by
    intro i ii
    haveₛ⟨x,xc,ix⟩ := inj.1.2.2 i ii
    exact ⟨x,xc,back f if' i x ix⟩
  have ob := site.cut.1.1
  have cc := col.fixed s site.ordinal.transitive su _ site.cs
  have ib' := col.segment β ξ (ob.mem ib).transitive bu seg
  have lev : Ja_value_d P dst.a X := ja_value_congr_l K₀ dst.old dst.layer
    fun z zx => (ra_cut_iff_l.mp dst.cut z).trans (and_iff_right zx)
  have ba := col.below Z (dst.base_l Z).trans site.cut site.cb cc ib' dst.old lev gx fn sur
  haveₛ⟨W,step⟩ := ja_step_exists_l K₀ P N
  have sub : M.MemberSubset W X := fun _ h =>
    (ja_value_equation_l K₀ lev _).mpr ⟨b,ba,N,col.level,W,step,h⟩
  have down := env.down C dst good.2.2.1 cl su vb vu
  have tv := (ob.mem vb).transitive
  have vv := col.segment v v tv vu (fun z => ⟨fun zv => ⟨zv,down z zv⟩,And.left⟩)
  have draw : Drawing (M := M) P μ s U N W j :=
    ⟨su,mu,⟨D,cd,du⟩,ja_value_trans_l K₀ col.level,step,col.copy (Z := Z)⟩
  exact ⟨U,N,W,j,B,b,cl,draw,col,sub,pu,col.onto.1.1.input_mem_of_pairMember vv,
    col.fixed v tv down⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
