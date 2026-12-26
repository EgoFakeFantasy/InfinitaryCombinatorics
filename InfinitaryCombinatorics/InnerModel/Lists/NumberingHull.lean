import InfinitaryCombinatorics.InnerModel.Lists.TerminalComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # Condensing a numbering without enlarging the generating ordinal

The parameter is the pair of the endpoint and its actual numbering.
All ordinals below the endpoint occur in the range of the uncollapse.
Transitivity then fixes them, in both orientations of the numbering.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w μ X U b χ f B Y j g : M.Domain}

theoremₛ Numbers.graph {Q : M.Domain} (num : Numbers I χ b f)
    (sub : M.MemberSubset χ b) (sq : M.IsCartesianProduct I Q b b) : M.MemberSubset f Q := by
  have bound {a c} (fn : M.IsSetFunctionFromTo I f a c)
      (ab : M.MemberSubset a b) (cb : M.MemberSubset c b) : M.MemberSubset f Q := by
    intro p pf
    obtain_dep ⟨x,y,tag⟩ := fn.1.1 p pf
    have xy : Rd_entry_d x y f := ⟨p,tag,pf⟩
    exact (sq p).mpr ⟨x,ab _ (fn.input_mem_of_pairMember xy),y,cb _ (fn.output_mem_of_pairMember xy),tag⟩
  exact num.elim (fun h => bound h.1 (fun _ t => t) sub)
    (fun h => bound h.1 sub (fun _ t => t))

/-- Reflection of the relevant fibre only uses bounded formulas. -/
theoremₛ Numbers.fixed (num : Numbers I χ b f)
    (map : Ra_delta_map_d k Y X j) (ty : M.TransitiveSet Y) (tr : M.TransitiveSet b)
    (Bb : Rd_entry_d B b j) (gf : Rd_entry_d g f j)
    (low : ∀ x, M.mem x χ → Rd_entry_d x x j) :
    Rd_entry_d b b j ∧ ∀ x, M.mem x b → Rd_entry_d x x j := by
  have mem {r t u v} (ru : Rd_entry_d r u j) (tv : Rd_entry_d t v j) :
      M.mem r t ↔ M.mem u v := by
    transferₛ via map.delta using [ru,tv] reading Formula.satisfies_mem_iff
  have value {r t u v} (ru : Rd_entry_d r u j) (tv : Rd_entry_d t v j) :
      Rd_entry_d r t g ↔ Rd_entry_d u v f := by
    transferₛ via map.delta using [ru,tv,gf,rd_entry0_delta_l] reading rd_entry0_sat_l
  have cover x (xb : M.mem x b) : ∃ z, Rd_entry_d z x j := by
    have lift z (zb : M.mem z B) := map.inject.1.2.2 z
      (ty B (map.inject.1.input_mem_of_pairMember Bb) z zb)
    rcases num with inj | ⟨fn,onto⟩
    · obtain_dep ⟨y,yc,xy⟩ := inj.1.2.2 x xb
      have yy := low y yc
      obtain_dep ⟨z,zb,zy⟩ := (input_iff Z map Bb yy gf).mpr ⟨x,xb,xy⟩
      obtain_dep ⟨u,_,zu⟩ := lift z zb
      exact ⟨z,inj.2 u x y ((value zu yy).mp zy) xy ▸ zu⟩
    obtain_dep ⟨y,yc,yx⟩ := onto x xb
    have yy := low y yc
    obtain_dep ⟨z,zb,yz⟩ := (value_iff Z map Bb yy gf).mpr ⟨x,xb,yx⟩
    obtain_dep ⟨u,_,zu⟩ := lift z zb
    exact ⟨z,fn.1.2 y u x ((value yy zu).mp yz) yx ▸ zu⟩
  obtain ⟨_,fix⟩ := mem_embedding_fixed_l Z ty map.inject
    (fun _ _ _ _ ru tv => mem ru tv) tr cover
  have eq : B = b := by
    refine Z.1.eq_of_same_members _ _ fun x => ⟨fun xb => ?_,fun xb => (mem (fix x xb) Bb).mpr xb⟩
    obtain_dep ⟨u,_,xu⟩ := map.inject.1.2.2 x (ty B (map.inject.1.input_mem_of_pairMember Bb) x xb)
    have ub := (mem xu Bb).mp xb
    exact (map.inject.2 x u u xu (fix u ub)).symm ▸ ub
  exact ⟨eq ▸ Bb,fix⟩

include Z in
/-- A small ordinal cannot itself be measure one. -/
theoremₛ ordinal_not_large {d : M.Domain} (st : Dj_stage_d μ X U) (dm : M.mem d μ) :
    ¬ M.mem d U := by
  intro du
  obtain_dep ⟨A,au,tail⟩ := st.tails d dm
  obtain_dep ⟨P,pu,pd,pa⟩ := st.ultra.base.meet d A du au
  obtain_dep ⟨z,zp⟩ := st.ultra.proper P pu
  exact KP.mem_irrefl_d k d ((st.ordinal.mem dm).transitive z (pd z zp) d (tail z (pa z zp)))

/-- A measure index is determined by the predicate. -/
theoremₛ index_image {d V A : M.Domain}
    (stage : Dj_stage_d d Y V) (st : Dj_stage_d μ X U) (cut : Ra_cut_d U X A)
    (emb : Spred_s1_emb_d I Y V X A j) : Rd_entry_d d μ j := by
  haveₛ⟨_,_,ly⟩ := stage.level
  haveₛ⟨_,_,lx⟩ := st.level
  have map := emb.bounded_l k (ja_value_trans_l K₀ ly) (ja_value_trans_l K₀ lx)
  haveₛ⟨_,_,_,_,sy,sx,u⟩ := emb
  have s := u.s0_l I
  obtain_dep ⟨t,_,dt⟩ := s.inject.1.2.2 d stage.index
  have ot' : M.IsOrdinal t := by
    transferₛ from stage.ordinal via map.delta using [dt] reading KP.ord0_sat_l
  have tu := (cut.1 t ((s.pred_l k sy sx dt).mp stage.ultra.base.top)).2
  have et : t = μ := by
    rcases KP.ordinal_trichotomy_l k ot' st.ordinal with eq | lt | gt
    · exact eq
    · exact (ordinal_not_large Z st lt tu).elim
    · exact (KP.mem_irrefl_d k μ (st.ultra.base.bounds t tu μ gt)).elim
  exact et ▸ dt

/-- Put an extra bounded subset into the same hull as a numbering.
The map takes the root to the actual index of the target measure. -/
theoremₛ Numbers.mouse_with {x : M.Domain} (num : Numbers I χ b f) (hw : M.IsOmega w)
    (it : Dj_iterable_d k μ X U) (cb : M.mem χ b) (bm : M.mem b μ) (fx : M.mem f X)
    (xx : M.mem x X) (xb : M.MemberSubset x b) :
    ∃ d Y V ρ p A j, Dj_mouse1_d k w d Y V ∧ M.mem b d ∧ M.mem f Y ∧ M.mem x Y ∧
      M.SuccessorOf ρ χ ∧ Dj_gen1_d k w d Y V ρ p ∧ Ra_cut_d U X A ∧
      Spred_s1_emb_d I Y V X A j ∧ Rd_entry_d d μ j := by
  have st := it.stage_l Z
  have cm := st.ordinal.transitive b bm χ cb
  have ob := st.ordinal.mem bm
  obtain_dep ⟨_,oa,lx⟩ := st.level
  have tx := ja_value_trans_l K₀ lx
  obtain_dep ⟨q,pair⟩ := I.total b f
  have bx := tx μ st.index b bm
  have qx := (ja_value_closed_l K₀ oa lx).1 .opair b f b bx fx bx q (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨z,pack⟩ := I.total q x
  have zx := (ja_value_closed_l K₀ oa lx).1 .opair q x q qx xx qx z (rd_opair_value_l Z.1 pack)
  obtain_dep ⟨d,Y,V,j,c,A,R,e,S,m,_,⟨ρ,p,suc,gen⟩,sx,sy,u,⟨v,vz⟩,fix⟩ :=
    it.name_core_l Z hw cm zx
  have stage := m.2.1.stage_l Z
  obtain_dep ⟨_,ot,ly⟩ := stage.level
  have ty := ja_value_trans_l K₀ ly
  have s := u.s0_l I
  obtain_dep ⟨r,y,rq,yx,_⟩ := s.kpair_preimage_l k sy.2 sx.2 ty tx vz pack
  obtain_dep ⟨B,g,Bb,gf,_⟩ := s.kpair_preimage_l k sy.2 sx.2 ty tx rq pair
  have map : Ra_delta_map_d k Y X j :=
    ⟨s.inject,fun {_ _} => s.base_l I k sy.2 sx.2 ty tx⟩
  obtain ⟨bb,low⟩ := num.fixed Z map ty ob.transitive Bb gf fun x xc => fix x (.inl xc)
  have bad (dm : M.mem d μ) (dd : Rd_entry_d d d j) : False :=
    ordinal_not_large Z st dm (sx.1.1 d ((s.pred_l k sy.2 sx.2 dd).mp stage.ultra.base.top)).2
  have bd : M.mem b d := by
    rcases KP.ordinal_trichotomy_l k ob stage.ordinal with eq | lt | gt
    · exact (bad (eq ▸ bm) (eq ▸ bb)).elim
    · exact lt
    · exact (bad (st.ordinal.transitive b bm d gt) (low d gt)).elim
  obtainₛ Q, sq := ⟪b ×ₖ b⟫
  have eq := s.low_relation_l Z sy.2 sx.2 ty tx low (ja_value_closed_l K₀ ot ly).1 sq gf
    (num.graph Z (ob.transitive χ cb) sq)
  have repair := s.low_subset_l Z sy.2 sx.2 ty tx low bb yx (.inr xb)
  have emb : Spred_s1_emb_d I Y V X A j := ⟨e,S,c,R,sy.2,sx.2,u⟩
  exact ⟨d,Y,V,ρ,p,A,j,m,bd,eq ▸ s.inject.1.input_mem_of_pairMember gf,
    repair ▸ s.inject.1.input_mem_of_pairMember yx,suc,gen,sx.1,emb,index_image Z stage st sx.1 emb⟩

/-- The generator is χ + 1, independently of the endpoint b.
The original graph belongs to the resulting mouse. -/
theoremₛ Numbers.mouse (num : Numbers I χ b f) (hw : M.IsOmega w)
    (it : Dj_iterable_d k μ X U) (cb : M.mem χ b) (bm : M.mem b μ) (fx : M.mem f X) :
    ∃ d Y V ρ p, Dj_mouse1_d k w d Y V ∧ M.mem b d ∧ M.mem f Y ∧
      M.SuccessorOf ρ χ ∧ Dj_gen1_d k w d Y V ρ p := by
  have st := it.stage_l Z
  obtain_dep ⟨_,_,lx⟩ := st.level
  have cx := ja_value_trans_l K₀ lx μ st.index χ (st.ordinal.transitive b bm χ cb)
  obtain_dep ⟨d,Y,V,ρ,p,_,_,m,bd,fy,_,suc,gen,_⟩ :=
    num.mouse_with Z hw it cb bm fx cx ((st.ordinal.mem bm).transitive χ cb)
  exact ⟨d,Y,V,ρ,p,m,bd,fy,suc,gen⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
