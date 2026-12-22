import Formalizations.UniversalNull.EventClosure

/-! A failure of reduction would give a dense set of labels whose
values all miss a given positive event. The density hypothesis rules
this out, without a separativity assumption on the label order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z

variable (dst : Cond_order_d M C S C) (reg : Regular_d M C S B V z)
    (occ : Occurrences_d M T R C S H)
    (ff : fn F T B)
    (read : ∀ p U, ent p U F ↔ M.mem p T ∧ EventClosure_d M C S H p U)
include Z dst reg occ ff read

theoremₛ occurrence_reduction (hy : M.mem Y B) (ne : Y ≠ z) :
    ∃ p, M.mem p T ∧ p ≠ T ∧ Red_d M R B V z F Y p := by
  obtainₛ E,cut := ⟪q ∈ T | ∃ W, entry_sat_l(q,W,F) ∧ ¬ cmp_sat_l(B,V,z,Y,W)⟫
  apply Classical.byContradiction
  intro no
  have dense : DenseLabels_d M T R E := by
    intro p hp
    apply Classical.byContradiction
    intro none
    refine no ⟨p,hp,properC hp,?_⟩
    intro q W qw qp
    apply Classical.byContradiction
    intro miss
    have hq := ff.input_mem_of_pairMember qw
    exact none ⟨q,hq,(cut q).mpr ⟨hq,W,qw,miss⟩,qp⟩
  obtain_dep ⟨x,xy⟩ := nonempty_open Z reg ne
  have op := (reg.1 Y).mp hy
  have hx := (op.1 x xy).1
  obtain_dep ⟨d,hd,dx,q,_,qe,qd⟩ := occ.2.2.2 E dense x hx
  obtain_dep ⟨_,W,qw,miss⟩ := (cut q).mp qe
  exact miss ((overlap_iff Z reg hy (ff.output_mem_of_pairMember qw)).mpr
    ⟨d,op.2.1 x d hx ⟨hd,properC hd,dx⟩ xy,
      occurrence_mem dst ((read q W).mp qw).2 hd qd⟩)

theoremₛ occurrence_regular : Reg_map_d M T R T B V z F := by
  refine ⟨?_,?_,?_,?_,fun _ hy ne _ _ _ _ => occurrence_reduction Z dst reg occ ff read hy ne⟩
  · intro p hp _
    obtain_dep ⟨U,_,pu⟩ := ff.2.2 p hp
    exact ⟨U,pu⟩
  · intro p U pu
    obtain ⟨hp,cl⟩ := (read p U).mp pu
    obtain_dep ⟨x,hx,px⟩ := occ.1 p hp
    exact ⟨hp,properC hp,ff.output_mem_of_pairMember pu,
      fun eq => reg.2.1 x (eq ▸ occurrence_mem dst cl hx px)⟩
  · intro p q U W pu qw pq
    obtain ⟨hp,cl⟩ := (read p U).mp pu
    obtain ⟨hq,cl'⟩ := (read q W).mp qw
    refine (reg.2.2 U W).mpr ⟨ff.output_mem_of_pairMember pu,ff.output_mem_of_pairMember qw,?_⟩
    intro x xu
    obtain ⟨hx,dense⟩ := (cl x).mp xu
    refine (cl' x).mpr ⟨hx,?_⟩
    intro y yx
    obtain_dep ⟨d,dy,v,hv,pv,dv⟩ := dense y yx
    exact ⟨d,dy,v,hv,occ.2.1 p hp q hq pq v hv pv,dv⟩
  intro p q U W pu qw meet
  obtain_dep ⟨x,xu,xw⟩ := (overlap_iff Z reg (ff.output_mem_of_pairMember pu)
    (ff.output_mem_of_pairMember qw)).mp meet
  obtain ⟨hp,cl⟩ := (read p U).mp pu
  obtain ⟨hq,cl'⟩ := (read q W).mp qw
  obtain ⟨hx,first⟩ := (cl x).mp xu
  obtain_dep ⟨a,ax,u,hu,pa,au⟩ := first x (below_refl_l dst hx (properC hx))
  obtain_dep ⟨d,da,v,hv,qv,dv⟩ := ((cl' x).mp xw).2 a ax
  exact occ.2.2.1 p hp q hq u hu v hv pa qv ⟨d,
    ⟨da.1,da.2.1,dst.trans d a u da.1 ax.1 hu da.2.2 au⟩,dv⟩

omit reg in
theoremₛ occurrence_top (src : Cond_order_d M T R T) (hb : M.mem b T) (top : ∀ p, M.mem p T → ent p b R) :
    ∀ Y, ent b Y F ↔ Y = C := by
  have full : ent b C F := by
    refine (read b C).mpr ⟨hb,?_⟩
    intro x
    refine ⟨fun hx => ⟨hx,?_⟩,And.left⟩
    intro y yx
    obtain_dep ⟨v,hv,vy,p,hp,_,pv⟩ := occ.2.2.2 T
      (fun a h => ⟨a,h,h,src.refl a h⟩) y yx.1
    exact ⟨v,⟨hv,properC hv,vy⟩,v,hv,occ.2.1 p hp b hb (top p hp) v hv pv,dst.refl v hv⟩
  exact fun Y => ⟨fun by' => ff.1.2 b Y C by' full,fun eq => eq.symm ▸ full⟩

omit occ reg in
theoremₛ pull_occurrence {Ω : M.Domain → Prop} (gen : Generic_d M C S C Ω)
    (p : M.Domain) :
    Pull_generic_d M F (fun Y => ∃ x, Ω x ∧ M.mem x Y) p ↔
      M.mem p T ∧ ∃ x, Ω x ∧ ent p x H := by
  constructor
  · rintro ⟨Y,py,hit⟩
    obtain ⟨hp,cl⟩ := (read p Y).mp py
    exact ⟨hp,(occurrence_hit Z dst cl gen).mp hit⟩
  rintro ⟨hp,hit⟩
  obtain_dep ⟨U,_,pu⟩ := ff.2.2 p hp
  exact ⟨U,pu,(occurrence_hit Z dst ((read p U).mp pu).2 gen).mpr hit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
