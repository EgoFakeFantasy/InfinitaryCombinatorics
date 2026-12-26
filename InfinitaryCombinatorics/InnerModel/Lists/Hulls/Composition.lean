import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Adjoining

/-! # Composition, pairing and least choice

Only the argument tests of least choice require a full comparison. A
winner in the target is pulled back on the closed part of the range
where the answer is actually used.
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

theoremₛ ProgramCase.pairing (nf : Rd_entry_d n F O) (ng : Rd_entry_d n G O)
    (nh : Rd_entry_d n H O) (zip : Ra_zip_d X F G H)
    (left : Adjoinable (M := M) P μ s X Y dst.G β F)
    (right : Adjoinable (M := M) P μ s X Y dst.G β G) :
    Adjoinable (M := M) P μ s X Y dst.G β H :=
  left.binary C env dst nh right fun _ a l r => OnClosed.zip C env dst a
    (dst.bound_l Z nf) (dst.bound_l Z ng) zip l.onClosed r.onClosed

theoremₛ ProgramCase.compose (nf : Rd_entry_d n F O) (ng : Rd_entry_d n G O)
    (nh : Rd_entry_d n H O) (comp : Cp0_d X X X F G H)
    (left : Adjoinable (M := M) P μ s X Y dst.G β F)
    (right : Adjoinable (M := M) P μ s X Y dst.G β G) :
    Adjoinable (M := M) P μ s X Y dst.G β H := by
  apply left.binary C env dst nh right
  intro R good l r U N W j cl a
  haveₛ⟨_,_,src,col⟩ := a.source C env.site dst (good.2.2.1 U cl)
  haveₛ⟨F',fw,f',lf⟩ := l U N W j cl a
  haveₛ⟨G',gw,g',lg⟩ := r U N W j cl a
  haveₛ⟨H',hw,source⟩ := (src.tables_l Z).comp_l k fw gw f' g'
  have keep y (yu : M.mem y U) z (yz : Rd_entry_d y z F) : M.mem z U := by
    haveₛ⟨x,xn,xy⟩ := col.onto.2 y yu
    haveₛ⟨b,_,xb⟩ := f'.2.1 x xn
    exact col.onto.1.1.output_mem_of_pairMember (lf x y b z xy xb yz)
  have f := dst.bound_l Z nf
  have g := dst.bound_l Z ng
  have link : Ra_link_d j U H' H :=
    Ra_link_d.comp_l Z f' g' source.1 f g comp.1 lf.link_l lg.link_l keep
      (fun _ _ _ e => (source.value_l f' g' e).mpr) (fun _ _ _ e => (comp.value_l f g e).mpr)
  exact ⟨H',hw,source.1,fun _ sub _ x y u v xy yv => link x y u v xy (sub _ yv)⟩

theoremₛ ProgramCase.minimum (nf : Rd_entry_d n F O) (ng : Rd_entry_d m G O)
    (target : Ra_mgraph_d X dst.L F G)
    (input : Adjoinable (M := M) P μ s X Y dst.G β F) :
    Adjoinable (M := M) P μ s X Y dst.G β G := by
  apply input.unary C env dst ng
  intro R good l U N W j cl a
  haveₛ⟨_,_,src,col⟩ := a.source C env.site dst (good.2.2.1 U cl)
  haveₛ⟨F',fw,f',comm⟩ := l U N W j cl a
  have sw := src.order_l Z
  haveₛ⟨G',gw,source⟩ := (src.tables_l Z).min_graph_l k
    ⟨sw,ja_transitive_enclosure_l Z src.outer sw⟩ (src.well_l Z) ((src.tables_l Z).graph_l k fw f')
  haveₛ⟨_,_,_,_,sn,sx,map⟩ := col.emb
  have e := map.s0_l I
  refine ⟨G',gw,source.1,?_⟩
  intro V vu closed
  exact e.min_link_l Z sn sx (src.base_l Z).trans (dst.base_l Z).trans
    (src.base_l Z).closed closed.2.1 (fun y yv => (col.onto.2 y (vu y yv)).imp fun _ t => t.2)
    (src.well_l Z) (dst.well_l Z) (fun _ _ _ _ xu yv =>
      e.order_l Z src.old src.layer dst.old dst.layer src.rank src.order dst.rank dst.order sn sx xu yv)
    f' (dst.bound_l Z nf) comm source target closed.2.2

end InfinitaryCombinatorics.DoddJensen.Guessing
