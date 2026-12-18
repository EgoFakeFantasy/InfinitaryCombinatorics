import StemPieces
import FactorAt

/-! The successor step of the internal σ-centered iteration lemma. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable {φ ψ : BinarySchema 1} {η₀ : Env M 0}
local_alias "stems" => successor (Definable.nameSchema (Stem.formula φ ψ))

set_option maxHeartbeats 950000 in
/-- Density decides the last stem before refining the prefix. For
directedness refine the prefixes first, then use a joint name without
altering the resulting prefix. -/
theoremₛ next_pieces (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (spec : Definable.Ordered.{u} (Stem.formula φ ψ)) (free : Stem.FreeSide.{u} φ)
    (hw : M.IsOmega w) (words : Fseq_space_d pairs w w S)
    (labels : M.IsSetInjectionFromTo pairs E I P)
    (it : Row_iteration_d pairs false w b stems η₀ δ F K)
    (succ : M.SuccessorOf β α) (hb : ent α B F) (hr : ent α R K)
    (hd : ent β D F) (hv : ent β V K)
    (ih : Pieces_d pairs F K b S E B R) : Pieces_d pairs F K b S E D V := by
  have sys := it.1
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 β).mpr ⟨D,hd⟩)
  have link := sys.links α β B R D V hb hr hd hv (ord.transitive.memberSubset succ.predecessor_mem)
  have oa := ord.mem succ.predecessor_mem
  obtain_dep ⟨A,T,t,⟨W,C,H,pool,two,repr⟩,_,raw⟩ := decode_row_for Z hw spec it succ hb hr hd hv
  obtain_dep ⟨nt,_⟩ := (Definable.decode Z (Stem.formula φ ψ) η₀ B R b A T t).mp raw
  have row := sys.stages α B R hb hr
  have last := (sys.stages β D V hd hv).order
  have L := row_repr_order_l zf two row.rows repr last
  constructor
  · intro p hp
    obtain_dep ⟨j,hj,a,x,jx,app⟩ := (repr.conditions p).mp hp
    obtain ⟨xw,ab,mx⟩ := (two_step_mem_l two jx).mp hj
    have nx : Name_d M B x := ⟨W,xw,two.closed⟩
    obtain_dep ⟨d,da,s,hs,kx⟩ := decide_stem Z enum onto free hw words row raw ab.1 nx mx
    obtain_dep ⟨r,br,rd,early⟩ := ih.1 d da.1
    have le : Below_d M B R B r d := ⟨br,fun eq => KP.mem_irrefl_d kp B (eq ▸ br),rd⟩
    obtain_dep ⟨k,ky,kj⟩ := two_step_lift_l row.order zf two L nt hj jx
      (below_trans_l row.order ab.1 le da)
    obtain_dep ⟨u,up⟩ := row_append_exists_l M kp α t r x
    have uc : Row_code_d M α t k u := ⟨r,x,ky,up⟩
    exact ⟨u,(repr.conditions u).mpr ⟨k,kj.1,uc⟩,
      (repr.relation u p).mpr ⟨k,j,kj.1,hj,uc,⟨a,x,jx,app⟩,kj.2.2⟩,
      append_determined Z oa hb hr (row.rows r br) up early
        ⟨s,hs,known_mono Z row nx da.1 le kx⟩⟩
  intro c p hp mp q hq mq
  obtain_dep ⟨j,hj,a,x,jx,ap⟩ := (repr.conditions p).mp hp
  obtain_dep ⟨k,hk,d,y,ky,aq⟩ := (repr.conditions q).mp hq
  have ha := ((two_step_mem_l two jx).mp hj).2.1.1
  have dd := ((two_step_mem_l two ky).mp hk).2.1.1
  have ma := marked_cut Z oa (append_cut Z (row.rows a ha) ap) mp
  have md := marked_cut Z oa (append_cut Z (row.rows d dd) aq) mq
  obtain_dep ⟨r,br,early,ra,rd⟩ := ih.2 c a ha ma d dd md
  have nz : r ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ br)
  by_cases ex : x = t
  · obtain_dep ⟨u,hu,mu,uq,ur⟩ := lift_marked Z sys hb hr oa link nt two repr L hk ky aq mq
      ⟨br,nz,rd⟩ early
    refine ⟨u,hu,mu,?_,uq⟩
    rw [omitted Z ap ex]
    exact last.trans u r a hu (link.mem r br) (link.mem a ha) ur ((link.order r a br ha).mpr ra)
  by_cases ey : y = t
  · obtain_dep ⟨u,hu,mu,up,ur⟩ := lift_marked Z sys hb hr oa link nt two repr L hj jx ap mp
      ⟨br,nz,ra⟩ early
    refine ⟨u,hu,mu,up,?_⟩
    rw [omitted Z aq ey]
    exact last.trans u r d hu (link.mem r br) (link.mem d dd) ur ((link.order r d br dd).mpr rd)
  obtain_dep ⟨s,hs,kx,ax⟩ := last_mark Z sys hb hr ha ap ex mp
  obtain_dep ⟨s',_,kw,ay⟩ := last_mark Z sys hb hr dd aq ey mq
  have eq := answer_unique Z labels ax ay
  subst s'
  obtain_dep ⟨v,l,lv,hl,lj,lk,kv⟩ := joint_name Z enum onto free hw row raw two pool hj hk jx ky
    ⟨br,nz,ra⟩ ⟨br,nz,rd⟩ kx kw
  obtain_dep ⟨u,app⟩ := row_append_exists_l M kp α t r v
  have code : Row_code_d M α t l u := ⟨r,v,lv,app⟩
  exact ⟨u,(repr.conditions u).mpr ⟨l,hl,code⟩,
    append_marked Z oa hb hr (row.rows r br) app early (fun _ => ⟨s,hs,kv,ax⟩),
    (repr.relation u p).mpr ⟨l,j,hl,hj,code,⟨a,x,jx,ap⟩,lj⟩,
    (repr.relation u q).mpr ⟨l,k,hl,hk,code,⟨d,y,ky,aq⟩,lk⟩⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
