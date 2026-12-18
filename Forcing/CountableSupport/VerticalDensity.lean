import VerticalSystem

/-! The union of lower rows is dense at every column of the matrix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable (mat : Grid_d pairs w b δ X L) (crown : Cell_d M L S F G) (cover : Cover_d M S X Y)
include mat crown cover

/-- One lower row can simultaneously carry a refinement of the
prefix and the name required at this coordinate. -/
theoremₛ direct_step (hw : M.IsOmega w) (active : Active_d M δ b Y L)
    (hj : M.mem j δ) (succ : M.SuccessorOf j i) (ih : Direct_d M Y L F G i) :
    Direct_d M Y L F G j := by
  intro E I he hi x hx
  obtain ⟨hs,it⟩ := (mat.2.2.1 S F G).mp crown
  obtain_dep ⟨D,V,hd,hv⟩ := prefix_rows Z it.1 he succ.predecessor_mem
  have row := it.1.stages i D V hd hv
  have ij := (it.1.conditions.1.mem hj).transitive.memberSubset succ.predecessor_mem
  rcases branch Z hw (mat.2.1 S hs).1 it succ hd hv he hi with
      ⟨A,T,t,pick,named,next⟩ | ⟨_,rfl,rfl⟩
  · obtain_dep ⟨q,s,c,hq,key,qc,simple⟩ := decide_entry Z row named next hx
    obtain_dep ⟨r,⟨U,hu,lo⟩,rq⟩ := ih D V hd hv q hq
    obtain_dep ⟨W,hw',uw,chosen⟩ := cover_step cover hu pick
    obtain_dep ⟨H,K,cell⟩ := (mat.2.1 W (cover.2.1 W hw')).2
    have sys := ((mat.2.2.1 W H K).mp cell).2.1
    obtain_dep ⟨X,hx'⟩ := (sys.conditions.2.2 j).mp hj
    obtain_dep ⟨P,hp⟩ := (sys.relations.2.2 j).mp hj
    obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hx' succ.predecessor_mem
    have sub := mat.2.2.2 W S H K F G cell crown (cover.2.2.1 W hw') i
      ((sys.conditions.2.2 i).mpr ⟨B,hb⟩) B R D V hb hr hd hv
    have rb := occurs_at Z mat lo cell uw hb hr
    have rd := sub.1 r rb
    have law := (active W hw' H K cell i j hj succ B R X P A T t hb hr hx' hp chosen).2
    have cb : M.mem c B := by
      obtain_dep ⟨_,_,_,_,step,_⟩ := law
      exact (root_entry step key).2
    have rc := (sub.2.1 r rb c cb).mp (row.order.trans r q c rd hq (sub.1 c cb) rq qc)
    obtain_dep ⟨u,y,tag,code,_,yx⟩ := simple r rd rq
    exact ⟨y,⟨W,hw',H,K,X,P,cell,hx',hp,
      entry_row Z (sys.stages i B R hb hr) law key rb rc tag code⟩,yx⟩
  obtain_dep ⟨r,down,rx⟩ := ih _ _ hd hv x hx
  exact ⟨r,down_later Z mat hj ij down,rx⟩

theoremₛ direct_limit (hw : M.IsOmega w) (hj : M.mem j δ) (lim : M.IsLimitOrdinal j)
    (ih : ∀ i, M.mem i j → Direct_d M Y L F G i) : Direct_d M Y L F G j := by
  intro E I he hi x hx
  have it := ((mat.2.2.1 S F G).mp crown).2
  obtain_dep ⟨i,D,V,hij,hd,hv,xd⟩ := earlier Z hw it.1 it.2.1 lim he hi hx
  obtain_dep ⟨r,down,rx⟩ := ih i hij D V hd hv x xd
  have ij := lim.1.transitive.memberSubset hij
  have link := it.1.links i j D V E I hd hv he hi ij
  have rd := down_mem Z mat crown cover down hd hv
  exact ⟨r,down_later Z mat hj ij down,(link.order r x rd xd).mpr rx⟩

/-- All columns, without any chain condition. -/
theoremₛ direct (hw : M.IsOmega w) (active : Active_d M δ b Y L)
    (hg : M.mem γ δ) : Direct_d M Y L F G γ := by
  have sys := ((mat.2.2.1 S F G).mp crown).2.1
  let ρ := ((((Definable.nilEnv b).push Y).push L).push F).push G
  let φ : UnarySchema 4 := {
    code := closedₛ direct_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Direct_d M Y L F G i :=
    readₛ direct_sat_l M Z.1 (ρ.push i) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (rel γ).mp
  apply (sys.conditions.1.mem hg).inductionWithin (φ.denote ρ)
  · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d zf φ.neg ρ γ
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using sep i⟩
  intro i oi le ih
  have id' : M.mem i δ := le.elim (fun eq => eq.symm ▸ hg)
    (fun h => sys.conditions.1.transitive γ hg i h)
  apply (rel i).mpr
  rcases oi.classify Z.1 with nil | ⟨j,_,succ⟩ | lim
  · intro D V hd hv x hx
    have st := sys.stages i D V hd hv
    have eq : x = b := Z.1.eq_of_same_members x b fun y => iff_of_false (by
      intro hy
      obtain_dep ⟨j,v,key⟩ := (st.rows x hx).graph y hy
      exact nil j ((st.rows x hx).domain j v ⟨y,key,hy⟩)) (sys.empty y)
    subst x
    exact ⟨b,base_down Z mat cover id',st.top b hx⟩
  · exact direct_step Z mat crown cover hw active id' succ ((rel j).mp (ih j succ.predecessor_mem))
  exact direct_limit Z mat crown cover hw id' lim (fun j hj => (rel j).mp (ih j hj))

end Matrix
end InfinitaryCombinatorics.CountableSupport
