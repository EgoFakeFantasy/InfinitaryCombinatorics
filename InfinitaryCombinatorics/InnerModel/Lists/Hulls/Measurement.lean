import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Composition

/-! # Measuring new fibres and returning ordinals

The lower hull contains a club of fixed points. Test the fibre there,
using the full comparison of the input graph. The upper hull may be
small and need not contain any club. Closure there is used only for
the selected answer.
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

theoremₛ ProgramCase.quantifier (nf : Rd_entry_d n F O) (ng : Rd_entry_d n G O)
    (target : Ra_qgraph_d μ P X F G)
    (input : Adjoinable (M := M) P μ s X Y dst.G β F) :
    Adjoinable (M := M) P μ s X Y dst.G β G := by
  apply input.unary C env dst ng
  intro R good l U N W j cl a
  have site := env.site
  haveₛ⟨_,_,src,col⟩ := a.source C site dst (good.2.2.1 U cl)
  haveₛ⟨F',fw,f',comm⟩ := l U N W j cl a
  haveₛ⟨G',gw,source⟩ := (src.tables_l Z).quant_graph_l k (ja_step_spec_l K₀ src.step).1.2
    src.tall src.endpoint ((src.tables_l Z).graph_l k fw f')
  haveₛ⟨_,_,_,_,sn,sx,map⟩ := col.emb
  haveₛ⟨E,ce,fixed⟩ := col.club
  have eu : M.MemberSubset E U := fun _ h => col.onto.1.1.output_mem_of_pairMember (fixed _ h)
  have e := map.s0_l I
  have tn := (src.base_l Z).trans
  have tx := (dst.base_l Z).trans
  have ran y (yu : M.mem y U) := (col.onto.2 y yu).imp fun _ t => t.2
  have f := dst.bound_l Z nf
  refine ⟨G',gw,source.1,?_⟩
  intro V vu closed x y u v xy yV xu yv
  have yu := vu _ yV
  have vU := vu _ (closed.2.2 y yV v yv)
  have agree := e.quant_iff_l Z sn sx tn tx (src.base_l Z).closed cl.2.1 f' f comm.link_l
    site.omega (site.wm C) site.regular site.filter ce fixed eu xy yu
  apply e.answer_link_l Z sn sx tn tx cl.2.1 ran (source.1.bound_l xu).2 vU
    (D := fun z => z = x ∧ Ra_quant_d μ P N F' x) (E := fun z => z = y ∧ Ra_quant_d μ P X F y)
    (source.2 x u xu) (target.2 y v yv)
    (fun _ _ _ _ a b => a.1.trans b.1.symm) (fun _ _ _ _ a b => a.1.trans b.1.symm)
  · rintro z _ zy ⟨rfl,h⟩
    exact ⟨e.inject.2 _ _ _ zy xy,agree.mpr h⟩
  · rintro _ _ ⟨rfl,h⟩
    exact ⟨_,e.inject.1.output_mem_of_pairMember xy,rfl,agree.mp h⟩

theoremₛ ProgramCase.returning (nf : Rd_entry_d n F O) (ng : Rd_entry_d n G O)
    (target : Ra_rgraph_d μ P X F G)
    (input : Adjoinable (M := M) P μ s X Y dst.G β F) :
    Adjoinable (M := M) P μ s X Y dst.G β G := by
  apply input.unary C env dst ng
  intro R good l U N W j cl a
  have site := env.site
  haveₛ⟨_,_,src,col⟩ := a.source C site dst (good.2.2.1 U cl)
  haveₛ⟨F',fw,f',comm⟩ := l U N W j cl a
  haveₛ⟨G',gw,source⟩ := (src.tables_l Z).return_graph_l k (ja_step_spec_l K₀ src.step).1.2
    src.tall src.endpoint ((src.tables_l Z).graph_l k fw f') src.meet f'
  haveₛ⟨_,_,_,_,sn,sx,map⟩ := col.emb
  haveₛ⟨E,ce,fixed⟩ := col.club
  have eu : M.MemberSubset E U := fun _ h => col.onto.1.1.output_mem_of_pairMember (fixed _ h)
  have e := map.s0_l I
  have tn := (src.base_l Z).trans
  have tx := (dst.base_l Z).trans
  have ran y (yu : M.mem y U) := (col.onto.2 y yu).imp fun _ t => t.2
  have f := dst.bound_l Z nf
  refine ⟨G',gw,source.1,?_⟩
  intro V vu closed x y u v xy yV xu yv
  have yu := vu _ yV
  have vU := vu _ (closed.2.2 y yV v yv)
  have agree {z r} (zr : Rd_entry_d z r j) :=
    e.return_iff_l Z sn sx tn tx (src.base_l Z).closed cl.2.1 f' f comm.link_l
      site.omega (site.wm C) site.regular site.filter ce fixed eu col.top xy yu zr
  apply e.answer_link_l Z sn sx tn tx cl.2.1 ran (source.1.bound_l xu).2 vU
    (D := Ra_return_d μ P N F' x) (E := Ra_return_d μ P X F y)
    (source.2 x u xu) (target.2 y v yv)
    (fun _ _ _ _ => Ra_return_d.unique_l k src.meet f')
    (fun _ _ _ _ => Ra_return_d.unique_l k dst.meet f)
    (fun _ _ zr => (agree zr).mpr)
  intro z zn ret
  haveₛ⟨r,rx,zr⟩ := e.inject.1.2.2 z zn
  exact ⟨r,rx,(agree zr).mp ret⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
