import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Join

/-! # Successive extension by the inputs of a program

For two inputs the second extension starts at the result of the first.
The first comparison still works on every hull of the new graph.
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

theoremₛ ProgramCase.start (miss : ¬ PlainFill (M := M) X dst.G s β) :
    Guard (M := M) P μ s X Y dst.G β dst.G :=
  ⟨(dst.base.mem_l Z dst.omega dst.old dst.layer dst.model dst.step dst.cut
    dst.rank dst.order).1,fn0_of_function_l k dst.base.functions_l.1,
    (fun _ h => h),(env.site.base_tracks C dst).1,miss⟩

theoremₛ ProgramCase.constant (nf : Rd_entry_d n F O)
    (read : ∀ R, Guard (M := M) P μ s X Y dst.G β R → OnClosed (M := M) P μ s X R F) :
    Adjoinable (M := M) P μ s X Y dst.G β F :=
  fun R a => a.extend C env dst (dst.mem_l Z nf) (dst.bound_l Z nf) (read R a)

theoremₛ Adjoinable.unary (ng : Rd_entry_d n G O)
    (input : Adjoinable (M := M) P μ s X Y dst.G β F)
    (read : ∀ R, Guard (M := M) P μ s X Y dst.G β R →
      Tracks (M := M) P μ s X R F → OnClosed (M := M) P μ s X R G) :
    Adjoinable (M := M) P μ s X Y dst.G β G := by
  intro R a
  haveₛ⟨S,b,sr,_,sf⟩ := input R a
  haveₛ⟨T,c,ts,tg,h⟩ := b.extend C env dst (dst.mem_l Z ng) (dst.bound_l Z ng) (read S b sf)
  exact ⟨T,c,ts.trans sr,tg,h⟩

theoremₛ Adjoinable.binary (nh : Rd_entry_d n H O)
    (left : Adjoinable (M := M) P μ s X Y dst.G β F)
    (right : Adjoinable (M := M) P μ s X Y dst.G β G)
    (read : ∀ R, Guard (M := M) P μ s X Y dst.G β R →
      Tracks (M := M) P μ s X R F → Tracks (M := M) P μ s X R G → OnClosed (M := M) P μ s X R H) :
    Adjoinable (M := M) P μ s X Y dst.G β H := by
  intro R a
  haveₛ⟨S,b,sr,_,sf⟩ := left R a
  haveₛ⟨T,c,ts,_,tg⟩ := right S b
  haveₛ⟨L,d,lt,lh,h⟩ := c.extend C env dst (dst.mem_l Z nh) (dst.bound_l Z nh)
    (read T c (sf.weaken ts) tg)
  exact ⟨L,d,lt.trans (ts.trans sr),lh,h⟩

theoremₛ ProgramCase.evaluator (nf : Rd_entry_d n dst.H O) :
    Adjoinable (M := M) P μ s X Y dst.G β dst.H :=
  env.constant C dst nf fun _ a => ((env.site.base_tracks C dst).2.weaken a.2.2.1).onClosed

theoremₛ ProgramCase.identity (nf : Rd_entry_d n F O) (target : Ra_id_graph_d X F) :
    Adjoinable (M := M) P μ s X Y dst.G β F := by
  apply env.constant C dst nf
  intro R guard U N W j cl a
  haveₛ⟨_,_,src,_⟩ := a.source C env.site dst (guard.2.2.1 U cl)
  haveₛ⟨f,fw,id⟩ := (src.tables_l Z).id_graph_l k
  exact ⟨f,fw,id.1,fun _ _ _ => Ra_link_d.id_l Z id target⟩

theoremₛ ProgramCase.coordinate {left : Bool} (nf : Rd_entry_d n F O)
    (target : Ra_coord_graph_d left X F) :
    Adjoinable (M := M) P μ s X Y dst.G β F := by
  apply env.constant C dst nf
  intro R guard U N W j cl a
  haveₛ⟨_,_,src,col⟩ := a.source C env.site dst (guard.2.2.1 U cl)
  haveₛ⟨f,fw,coord⟩ := (src.tables_l Z).coord_l k left
  haveₛ⟨_,_,_,_,sn,sx,m⟩ := col.emb
  exact ⟨f,fw,coord.1,fun _ _ _ => (m.s0_l I).coord_link_l Z sn sx
    (src.base_l Z).trans (dst.base_l Z).trans coord target⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
