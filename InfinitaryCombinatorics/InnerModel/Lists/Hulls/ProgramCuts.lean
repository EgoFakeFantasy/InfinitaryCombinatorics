import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Drawing

/-! # Reading cuts with a partial upper comparison

The lower graph commutes on the whole range. The upper graph may
commute only on closed subhulls. Both source graphs are stored in
the first successor of the collapsed level.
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

variable (site : WindowSite k w χ μ β s P X)
  (frame : WindowFrame k s μ β X T G F)
  (low : Tracks (M := M) P μ s X G G) (high : OnClosed (M := M) P μ s X G F)
  (col : ClubCollapse k P μ X A U N B b j)
include site frame low high col

theoremₛ ClubCollapse.read_program (cd : Oc_club_d μ D)
    (u : WindowHull (M := M) X G F s D p l U)
    (ol : M.IsOrdinal l) (lm : M.MemberSubset l μ) (ox : M.IsOrdinal ξ)
    (xu : M.MemberSubset ξ U) (trace : ClubTrace (M := M) X G F s μ p ξ l Y)
    (step : Ja_step_d P N W) :
    ∃ R H q, M.mem R W ∧ M.mem H W ∧ WindowData k N R H s μ q l ∧
      ClubTrace (M := M) N R H s μ q ξ l Y := by
  haveₛ⟨V,hi,lo⟩ := u
  have tn := ja_value_trans_l K₀ col.level
  have mn := col.onto.1.1.input_mem_of_pairMember col.top
  have mu := col.onto.1.1.output_mem_of_pairMember col.top
  have src : Drawing (M := M) P μ s U N W j :=
    ⟨lo.1,mu,⟨D,cd,lo.2.1⟩,tn,step,col.copy (Z := Z)⟩
  haveₛ⟨R,rw,rn,comm⟩ := low U N W j lo.2.2.2.1 src
  haveₛ⟨H,hw,hn,link⟩ := high U N W j lo.2.2.2.1 src
  have pu := lo.2.2.1 _ hi.2.1
  haveₛ⟨q,qn,qp⟩ := col.onto.2 p pu
  have map : WindowMap k N R H s q X G F p l j := by
    refine ⟨col.emb.bounded_l k tn frame.trans,comm,?_,col.fixed s site.ordinal.transitive lo.1,
      col.fixed l ol.transitive (fun _ h => lo.2.2.1 _ (hi.1 _ h)),qp⟩
    intro W t
    have sub := high_mono t hi (fun _ h => h) hi.2.1
    exact link W (fun _ h => lo.2.2.1 _ (sub _ h)) t.2.2.2.1
  have source : WindowData k N R H s μ q l :=
    ⟨(ja_value_closed_l K₀ col.ordinal col.level).1,fn0_function_l k rn,fn0_function_l k hn,
      fun _ h => tn _ mn _ (site.sm _ h),tn _ mn,qn,fun _ h => tn _ mn _ (lm _ h)⟩
  haveₛ⟨E,ce,fixed⟩ := col.club
  exact ⟨R,H,q,rw,hw,source,(map.clubTrace Z site.omega (site.wm C) site.regular source
    (frame.data C site lm (lo.2.2.2.1.1 _ pu)) ol ce fixed (col.fixed ξ ox.transitive xu)).mpr trace⟩

theoremₛ ClubCollapse.register_program (cd : Oc_club_d μ D)
    (u : WindowHull (M := M) X G F s D p l U) (bu : M.mem β U)
    (ol : M.IsOrdinal l) (lc : M.mem l χ) (ox : M.IsOrdinal ξ)
    (seg : ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U)
    (row : Accepts I χ μ P s ξ O) (trace : ClubTrace (M := M) X G F s μ p ξ l Y) :
    M.mem Y O := by
  haveₛ⟨t,T',ot,lt,⟨f,ft,fn,onto⟩,accept⟩ := row
  haveₛ⟨V,hi,lo⟩ := u
  have cc := col.fixed s site.ordinal.transitive lo.1 _ site.cs
  have xb := col.segment β ξ ox.transitive bu seg
  have bt := col.below Z frame.trans site.cut site.cb cc xb ot lt ft fn onto
  have lm : M.MemberSubset l μ := fun _ h => site.sm _
    (site.ordinal.transitive _ site.cs _ ((site.ordinal.mem site.cs).transitive _ lc _ h))
  haveₛ⟨W,step⟩ := ja_step_exists_l K₀ P N
  haveₛ⟨R,H,q,rw,hw,data,read⟩ := col.read_program C site frame low high cd ⟨V,hi,lo⟩
    ol lm ox (fun _ h => ((seg _).mp h).2) trace step
  have inc : M.MemberSubset W T' := fun x h =>
    (ja_value_equation_l K₀ lt x).mpr ⟨b,bt,N,col.level,W,step,h⟩
  have nt := ja_value_mem_l K₀ bt col.level lt
  have tr := ja_value_trans_l K₀ lt
  haveₛ⟨z,zt,pack⟩ := pack_window Z (ja_value_closed_l K₀ ot lt).1 nt (inc _ rw)
    (inc _ hw) (tr _ nt _ data.param)
  exact accept Y (fun y hy => ((trace y).mp hy).1) l lc z zt
    ⟨N,R,H,q,pack,data.closed,data.seeds,data.param,fn0_of_function_l k data.low,
      fn0_of_function_l k data.high,read⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
