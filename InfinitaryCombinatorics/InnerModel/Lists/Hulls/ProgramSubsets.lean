import InfinitaryCombinatorics.InnerModel.Lists.Hulls.BoundedCopy

/-! # Bounded subsets already belong to the predecessor

The reflected graph need not be recognized as the same program by the
small model. It is enough that it lies in the next level of the copy,
where its positive section can be read by bounded separation.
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

open scoped YesMetaZFC.Tactic.Slim

include C in
theoremₛ positive_section (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (vx : M.mem v X) (nx : M.mem N X) (fx : M.mem F X) (px : M.mem p X)
    (read : ∀ i, M.mem i x ↔ M.mem i v ∧ Ra_pos_d N F p i) : M.mem x X := by
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ set! (i n f q) ⟪⌜ra_pos_m⌝ₚ(n, f, q, i)⟫
    delta0 := deltaₛ ra_pos_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases N (Fin.cases F (fun _ => p)),fun _ => N⟩
  have sat i : φ.denote ρ i ↔ Ra_pos_d N F p i := readₛ ra_pos_sat_l Z.1 ..
  haveₛ⟨D,dx,spec⟩ := ja_separation_l Z oa lx vx φ ρ (Fin.cases nx (Fin.cases fx (fun _ => px)))
  exact Z.1.eq_of_same_members D x (fun i =>
    (spec i).trans ((and_congr Iff.rfl (sat i)).trans (read i).symm)) ▸ dx

variable (env : ProgramCase k w χ μ β s P X Y) (dst : Ra_measured_m k w μ P X Y O)
include env dst

theoremₛ ProgramCase.bounded_subset (miss : ¬ PlainFill (M := M) X dst.G s β)
    (vb : M.mem v β) (xy : M.mem x Y) (sub : M.MemberSubset x v) : M.mem x X := by
  have base := dst.base_l Z
  haveₛ⟨n,F,nf,p,px,read⟩ := dst.eliminate_l Z (fun _ h => ((env.site.filter _).mp h).1) xy
  haveₛ⟨R,good,_,track⟩ := env.control C dst miss nf
  haveₛ⟨U,N,W,j,B,b,cl,draw,col,wx,pu,vn,fixed⟩ := good.draw_below C env dst px vb
  haveₛ⟨G,gw,fn,comm⟩ := track U N W j cl draw
  haveₛ⟨q,qn,qp⟩ := col.onto.2 p pu
  have nx := wx _ (ja_step_spec_l K₀ draw.2.2.2.2.1).2.2
  have tx := base.trans _ nx
  haveₛ⟨_,_,_,_,sn,sx,m⟩ := col.emb
  have tn := ja_value_trans_l K₀ col.level
  have cn := (ja_value_closed_l K₀ col.ordinal col.level).1
  apply positive_section C dst.old dst.layer (tx _ vn) nx (wx _ gw) (tx _ qn)
  intro i
  have same (iv : M.mem i v) : Ra_pos_d N G q i ↔ M.mem i x :=
    ((m.s0_l I).pos_l k sn sx tn base.trans cn (fn0_function_l k fn)
      (fn0_function_l k (dst.bound_l Z nf)) comm qp (fixed _ iv)).trans
        (read i (tx _ (tn _ vn _ iv)))
  exact ⟨fun h => ⟨sub i h,(same (sub i h)).mpr h⟩, fun h => (same h.1).mp h.2⟩

theoremₛ ProgramCase.early (miss : ¬ PlainFill (M := M) X dst.G s β)
    (early : EarlySubsets I A β X) : EarlySubsets I A β Y :=
  fun _ vb _ xy sub => early _ vb _ (env.bounded_subset C dst miss vb xy sub) sub

end InfinitaryCombinatorics.DoddJensen.Guessing
