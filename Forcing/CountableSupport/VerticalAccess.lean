import VerticalName

/-! From a lower-name value to a decision on the common row. -/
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

section
variable (M : Structure.{u})

/-- A value is available on a lower row. The deciding condition
may still be an arbitrary condition in the top order. -/
set_predicate Access_d / access_m (Y L i b D V f n p) in M :=
  ⟪∃ U ∈ Y, ∃ H K B R s, Cell_d(L,U,H,K) ∧ entry_sat_l(i,B,H) ∧ entry_sat_l(i,R,K) ∧
    Value_d(b,D,V,f,n,p,B,s)⟫

set_predicate Takes_d / takes_m (Y L i b D V f N p) in M :=
  ⟪∀ n ∈ N, ∀ q, below_sat_l(D,V,D,q,p) →
    ∃ r, below_sat_l(D,V,D,r,q) ∧ Access_d(Y,L,i,b,D,V,f,n,r)⟫
end

variable (mat : Grid_d pairs w b δ X L) (crown : Cell_d M L S F G) (cover : Cover_d M S X Y)
include mat crown cover
variable (hd : ent i D F) (hv : ent i V G)
variable (directed : Direct_d M Y L F G i) (nf : Name_d M D f)
include hd hv directed nf

theoremₛ access_vote (h : Access_d M Y L i b D V f n p) (pq : Below_d M D V D q p)
    (hp : M.mem p D) : ∃ r, Below_d M D V D r q ∧ ∃ W, Vote_d M Y L i b D V f n r W := by
  obtain_dep ⟨U,hu,H,K,B,R,s,cell,hb,hr,ns,c,cc,force⟩ := h
  have sys := ((mat.2.2.1 S F G).mp crown).2.1
  have row := sys.stages i D V hd hv
  have hi := (sys.conditions.2.2 i).mpr ⟨D,hd⟩
  obtain_dep ⟨r,down,rq⟩ := directed D V hd hv q pq.1
  have rd := down_mem Z mat crown cover down hd hv
  obtain_dep ⟨T,ht,lo⟩ := down
  obtain_dep ⟨W,hw,uw,tw⟩ := cover.2.2.2.1 U hu T ht
  obtain_dep ⟨J,P,cell'⟩ := (mat.2.1 W (cover.2.1 W hw)).2
  have st := ((mat.2.2.1 W J P).mp cell').2.1
  obtain_dep ⟨E,he⟩ := (st.conditions.2.2 i).mp hi
  obtain_dep ⟨I,hi'⟩ := (st.relations.2.2 i).mp hi
  have be := (mat.2.2.2 _ _ _ _ _ _ cell cell' uw i hi B R E I hb hr he hi').1
  have bd := (mat.2.2.2 _ _ _ _ _ _ cell crown (cover.2.2.1 _ hu) i hi B R D V hb hr hd hv).1
  have nc := check_name_l M (check_range_l M zf) row.base cc
  have rp := row.order.trans r q p rd pq.1 hp rq pq.2.2
  have keep := (rel_force_regular_l row.order zf nf nc (incl_name bd ns)).1
    p r hp ⟨rd,nz Z rd,rp⟩ force
  exact ⟨r,⟨rd,nz Z rd,rq⟩,W,hw,J,P,E,I,s,cell',he,hi',
    occurs_at Z mat lo cell' tw he hi',incl_name be ns,c,cc,keep⟩

/-- An actual available value in the generic is read by the fixed
row of representatives. Predensity alone would only give
compatibility, so take the internal downward closure first. -/
theoremₛ vote_in_filter (gen : Generic_d M D V D Ω)
    (rep : Reps_d M Y L i b D V f n U) (gp : Ω p) (h : Access_d M Y L i b D V f n p) :
    ∃ q, Ω q ∧ Vote_d M Y L i b D V f n q U := by
  have row := ((mat.2.2.1 S F G).mp crown).2.1.stages i D V hd hv
  obtainₛ X,law := ⟪r ∈ D | ∃ q ∈ D, entry_sat_l(r,q,V) ∧ Vote_d(Y,L,i,b,D,V,f,n,q,U)⟫
  obtain_dep ⟨x,gx,hx⟩ := gen.meets p gp X (by
    intro q qp
    obtain_dep ⟨r,rq,hit⟩ := access_vote Z mat crown cover hd hv directed nf h qp (gen.proper p gp).1
    obtain_dep ⟨a,va,y,yr,ya⟩ := rep.2 r rq.1 hit
    have ad : M.mem a D := by
      obtain_dep ⟨hu,H,K,B,R,s,c,hb,hr,ha,_⟩ := va
      exact down_mem Z mat crown cover ⟨U,hu,H,K,B,R,c,hb,hr,ha⟩ hd hv
    exact ⟨y,⟨yr.1,yr.2.1,row.order.trans y r q yr.1 rq.1 qp.1 yr.2.2 rq.2.2⟩,
      (law y).mpr ⟨yr.1,a,ad,ya,va⟩⟩)
  obtain_dep ⟨_,q,hq,xq,vq⟩ := (law x).mp hx
  exact ⟨q,gen.upward x q gx hq xq,vq⟩

omit mat crown cover hd hv directed nf in
include Z in
theoremₛ access_in_filter (gen : Generic_d M D V D Ω)
    (gp : Ω p) (h : Takes_d M Y L i b D V f N p) (hn : M.mem n N) :
    ∃ q, Ω q ∧ Access_d M Y L i b D V f n q := by
  obtainₛ X,law := ⟪r ∈ D | Access_d(Y,L,i,b,D,V,f,n,r)⟫
  obtain_dep ⟨q,gq,hq⟩ := gen.meets p gp X (by
    intro r rp
    obtain_dep ⟨a,ar,ha⟩ := h n hn r rp
    exact ⟨a,ar,(law a).mpr ⟨ar.1,ha⟩⟩)
  exact ⟨q,gq,((law q).mp hq).2⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
