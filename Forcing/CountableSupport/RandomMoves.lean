import RandomStack

/-! Select legal moves inside an elementary hull for an arbitrary random point over it. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomGame
open CantorMass RowQuotient YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (M : Structure.{u}) in
/-- Every request at an eligible position has a reply in the hull
with unboundedly many eligible children there. -/
set_predicate Moves_d / moves_m (w D G S b N x) in M :=
  ⟪∀ p ∈ D, p ∈ N → outside_sat_l(b,x,p) →
    (∀ X ∈ N, entry_sat_l(p,X,S) → x ∉ X) ∧
    ∀ C ∈ N, entry_sat_l(p,C,G) → ∃ f ∈ C, f ∈ N ∧
      ∀ n ∈ w, ∃ i ∈ w, n ∈ i ∧ ∃ q ∈ N, entry_sat_l(i,q,f) ∧ outside_sat_l(b,x,q)⟫

/-- Forward counterpart of YesMetaZFC's `selem_entry_witness_l`.
Here the relation need not be functional away from the index set.
The two environments follow Proper/Elementary/Membership (Apache-2.0). -/
theoremₛ hull_out (hull : Hsub_d pairs w χ I N)
    (fn : M.mem f N) (hn : M.mem i N) (iq : ent i q f) :
    ∃ p, M.mem p N ∧ ent i p f := by
  obtain_dep ⟨hw,_,_,hh,_,_,J,_,K,model,sub,elem⟩ := hull
  have tr := ZF.h_transitive_l pairs zf hh
  let A := smdl_structure_l pairs (R := J) sub.source.2.1
  let B := smdl_structure_l pairs (R := K) sub.target.2.1
  let c : A.Domain := ⟨f,sub.subset f fn⟩
  let a : A.Domain := ⟨i,sub.subset i hn⟩
  let ρ : Env A 2 := (⟨fun _ => c,fun _ => c⟩ : Env A 1).push a
  let η : Env B 2 := (⟨fun _ => ⟨f,fn⟩,fun _ => ⟨f,fn⟩⟩ : Env B 1).push ⟨i,hn⟩
  let φ : UnarySchema 2 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have read (x : A.Domain) : φ.denote ρ x ↔ ent i x.val f := by
    simp only [schema_read,φ,entry_sat_l A (smem_ext_l pairs sub.source model.2 tr Z.1)]
    exact smem_entry_l pairs sub.source model.2 tr a x c
  have inI : M.mem q I := by
    obtain_dep ⟨t,tag,ht⟩ := iq
    obtain_dep ⟨v,hv,hq⟩ := (kpair_union_l M tag q).mpr (.inr rfl)
    exact tr v (tr t (tr f c.property t ht) v hv) q hq
  obtain_dep ⟨p,h⟩ := selem_witness_l pairs zf hw sub elem φ ρ η (Fin.cases rfl (fun _ => rfl))
    ⟨⟨q,inI⟩,(read _).mpr iq⟩
  exact ⟨p.val,p.property,(read _).mp h⟩

theoremₛ reply_in (hull : Hsub_d pairs w χ I N) (wn : M.mem w N)
    (fn : M.mem f N) (r : Reply_d M w D f) (escapes : Escapes_d M w b f x) :
    ∀ n, M.mem n w → ∃ i, M.mem i w ∧ M.mem n i ∧
      ∃ q, M.mem q N ∧ ent i q f ∧ Outside_d M b x q := by
  intro n hn
  obtain_dep ⟨i,hi,ni,q,Y,iq,qy,out⟩ := escapes n hn
  have h := hull_nat Z hull wn i hi
  obtain_dep ⟨p,pn,ip⟩ := hull_out Z hull fn h iq
  have eq := Z.1.eq_of_same_members p q (r.2.1 i hi p q ip iq)
  subst p
  exact ⟨i,hi,ni,q,pn,iq,Y,qy,out⟩

theoremₛ menu_in (st : Stack pairs w P D B G R F)
    (rect : prod W w G) (sel : Selects pairs W J (Answer_d pairs w P F))
    (hull : Hsub_d pairs w χ I N) (wn : M.mem w N) (jn : M.mem J N)
    (hk : M.mem k w) (kb : ent k b F) (sol : Solution_d pairs w P k D B G S b)
    (pn : M.mem p N) (cn : M.mem C N) (pc : ent p C G) (py : ent p Y b) :
    ∃ L V, M.mem L N ∧ M.mem V N ∧ Menu_d pairs w P b C Y L V := by
  obtain_dep ⟨u,code,hu⟩ := pc
  obtain_dep ⟨t,tag⟩ := pairs.total k u
  have tn := hull_pair Z hull (hull_nat Z hull wn k hk) (hull_pair Z hull pn cn code) tag
  obtain_dep ⟨h,hn,i,v,q,T,g,X,L,V,tag',code',ig,qx,lv,menu⟩ :=
    sel.lookup Z hull jn tn ((rect t).mpr ⟨k,hk,u,hu,tag⟩)
  obtain ⟨rfl,rfl⟩ := pairs.injective tag tag'
  obtain ⟨rfl,rfl⟩ := pairs.injective code code'
  have eq := st.1.2 k b g kb ig
  subst g
  have same := sol.1.1.1.2 p Y X py qx
  subst X
  obtain ⟨ln,vn⟩ := hull_coords Z hull hn lv
  exact ⟨L,V,ln,vn,menu⟩

theoremₛ moves (alg : Algebra_d pairs w P B)
    (board : Board_d M w D G) (st : Stack pairs w P D B G R F)
    (pos : ∀ u, M.mem u G → ∃ p C, M.mem p D ∧ KPair_d M u p C)
    (charges : ∀ k S p X, M.mem k w → ent k S R → ent p X S → M.MemberSubset X P) :
    OnHulls pairs w (fun N => ∀ x, Random_d pairs w P N x →
      ∀ k b S, M.mem k w → ent k b F → Solution_d pairs w P k D B G S b →
        ent k S R → Moves_d M w D G S b N x) := by
  obtainₛ W,rect := ⟪w × G⟫ using pairs
  obtain_dep ⟨J,sel⟩ := answers Z st pos rect
  obtain_dep ⟨K,law⟩ := respect Z w P
  obtain_dep ⟨t,code⟩ := pairs.total J F
  obtain_dep ⟨u,tag⟩ := pairs.total K t
  refine ⟨u,?_⟩
  intro χ I N hull wn un x rand k b S hk kb sol ks p hp pn out
  obtain ⟨kn,tn⟩ := hull_coords Z hull un tag
  obtain ⟨jn,fn⟩ := hull_coords Z hull tn code
  obtain_dep ⟨Y,pY,no⟩ := out
  constructor
  · intro X xn px hx
    have bn := hull_lookup Z hull st.1 fn (hull_nat Z hull wn k hk) kb
    have yn := hull_lookup Z hull sol.1.1.1 bn pn pY
    exact no (law χ I N hull wn kn x rand X Y xn yn (charges k S p X hk ks px)
      ((alg Y).mp (sol.1.1.output_mem_of_pairMember pY)).1 (sol.1.2 p X Y px pY) hx)
  intro C cn pc
  obtain_dep ⟨L,V,ln,vn,sub,count,small,hit⟩ :=
    menu_in Z st rect sel hull wn jn hk kb sol pn cn pc pY
  obtain_dep ⟨f,hf,esc⟩ := hit x rand.1 no (rand.2 V vn small)
  have nf := hull_countable Z hull wn ln count f hf
  exact ⟨f,sub f hf,nf,reply_in Z hull wn nf (((board p hp).2.1 C pc).2 f (sub f hf)) esc⟩

end RandomGame
end InfinitaryCombinatorics.CountableSupport
