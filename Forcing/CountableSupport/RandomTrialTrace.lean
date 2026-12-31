import RandomRelay
import RandomMatching

/-! From a successful projected trial to an actual continuation in the lifted hull. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
/-- Every member of every trial of a lifted sequence is recovered
using the trace on D. The name of the sequence may depend on the
prefix generic. -/
def TrialTrace (w b B R D N : M.Domain) : Prop :=
  ∀ m, Mstr_d M B R B N m → ∀ Ω, Generic_d M B R B Ω → Ω m →
    let L := extension_l M zf B R B Ω
    ∀ (ez : L.Models ZFC) (e : M.Domain → L.Domain),
      (∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a)) →
      ∀ F, Ng_mem_d M B R B Ω N F → L.IsSetFunction (pairing ez) F →
        ∀ n p H l, M.mem n w → M.mem p D → Trial M e F n p H l → M.mem p N

theoremₛ trial_trace (hull : Hsub_d pairs w χ I N)
    (row : Row_stage_d M α B R b) (bn : M.mem B N) (rn : M.mem R N)
    (trace : Traced M N b D) (cw : Check_d M b w c) (cn : M.mem c N)
    (lift : Hlift_d M w δ F T b χ I N u v)
    (ad : M.mem α δ) (an : M.mem α N) (hb : ent α B F) (hr : ent α R T) :
    TrialTrace Z w b B R D N := by
  intro m master U gen gm L ez e chk G gn fn n p H l hn hp trial
  obtain ⟨all,inj⟩ := check_info Z row gen (gen.upward m b gm row.base (row.top m master.1)) e chk
  obtain_dep ⟨I',N',inner,ng⟩ := lifted_trace Z row gen master gm lift ad an hb hr e chk
  obtain_dep ⟨a,key,na⟩ := trial
  have wn := (ng _).mpr ⟨c,cn,chk w c cw⟩
  have nn := hull_nat ez inner wn _ ((image_member_l e inj all).mpr hn)
  have value := hull_lookup ez inner fn ((ng G).mpr gn) nn na
  have old := (tag_from ez inner value (image_tag e all key)).1
  exact traced_mem Z hull row bn rn trace gen master gm e chk all inj hp ((ng _).mp old)

local_alias "middle" => extension_l M zf C S C Ω

/-- Decisions, as opposed to mere compatibility, are needed when a
later condition in the final filter supplies a new marked value. -/
theoremₛ locks_digits (row : Row_stage_d M β C S b)
    (data : Context_d M d w C D V T p j i Y)
    (plan : Pledge_d (M := M) aPlan (Definable.nilEnv b) b C S c d K t)
    (gen : Generic_d M C S C Ω) (gc : Ω c)
    (ez : (middle).Models ZFC) (e : M.Domain → (middle).Domain)
    (chk : ∀ a u, Check_d M b a u → Qval_d M C S C Ω u (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ p, M.mem p a ∧ e p = y) (inj : Function.Injective e)
    {F : (middle).Domain} (vf : Qval_d M C S C Ω t F) (hw : M.IsOmega w)
    (hk : M.mem k w) (trial : Trial M e F k q T j) :
    ∀ u, M.mem u k → ∃ v, mark T u v q := by
  obtain_dep ⟨G,g,_,⟨fg,_,_,_,_,_,_,slots⟩,_⟩ := read_pledge Z row data plan gen gc ez e chk all vf
  obtain_dep ⟨a,tag,ka⟩ := trial
  obtain_dep ⟨r,_,other,_,_,_,fixed⟩ := slots _ _ ka
  have eq := (tag_eq other (image_tag e all tag)).1
  subst r
  intro u hu
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj all
  obtain_dep ⟨y,hy,uy⟩ := fg.2.2 _ (mem.mpr ((hw.isOrdinal kp).transitive k hk u hu))
  obtain ⟨v,hv,rfl⟩ := (all w y).mp hy
  obtain_dep ⟨a,b,ab,au,_⟩ := Bounding.mark_pull Z ez e inj all (fixed _ (mem.mpr hu) _ uy)
  exact ⟨b,inj au ▸ ab⟩

/-- Extract the continuation in a particular intermediate extension.
Every member is below the mixed upper bound r. Trial i itself is
below p and belongs to the dense request Y. -/
theoremₛ continue_at (hull : Hsub_d pairs w χ I N) (wn : M.mem w N)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (O : Cond_order_d M D V D)
    (hm : M.mem m B) (ms : M.IsRestrictionOf pairs m s α)
    (name : Name_d M B τ) (valid : Valid Z w b B R D V Q N m τ θ)
    (bank : Stock_d M w D V Q)
    (tr : Transport Z w b J N β C S D V Q U i Y f)
    (mapF : Reindexed Z w b B R N f m θ ψ)
    (trace : TrialTrace Z w b C S D N)
    (master : Mstr_d M C S C N s) (good : Succeeds Z w b C S P E J x w s ψ)
    (gen : Generic_d M C S C Ω) (gs : Ω s)
    (ez : (middle).Models ZFC) (e : M.Domain → (middle).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M C S C Ω c (e a))
    (vr : Qval_d M C S C Ω τ (e r)) (hr : M.mem r D)
    {X : (middle).Domain} (vx : Qval_d M C S C Ω θ X) :
    ∃ F, ListAt Z w C S D V Q N r Ω ez e F ∧ Relay Z e w D V Q E J x i Y U X F := by
  obtain ⟨all,inj⟩ := check_info Z next gen (gen.upward s b gs next.base (next.top s master.1)) e chk
  obtain_dep ⟨W,vw⟩ := name_value_l (R := S) (z := C) (U := Ω) (row_name_l first mapF.1)
  obtain_dep ⟨n,c,K,j,hn,gc,_,_,winner,safe⟩ := good Ω gen gs e chk W vw
  have gm := gen.upward s m gs (first.mem m hm) (first.below s m master.1 ms)
  obtain_dep ⟨p,H,l,T,t,d,trial,hp,pr,hq,hl,dec,hj,succ,ht,tn,mix,nt,data,plan⟩ :=
    matching Z hull wn row next first hm name valid tr mapF gen gm ez e chk vr vx vw hn winner
  obtain_dep ⟨F,vf⟩ := name_value_l (R := S) (z := C) (U := Ω) plan.1
  have fn : Ng_mem_d M C S C Ω N F := ⟨t,nt,vf⟩
  obtain_dep ⟨⟨A,seq⟩,a,ha,ay,ap,slots⟩ := realize_window Z hull.1 next data plan gen gc
    ez e chk all inj ((bank T).mp ht) dec safe vf
  refine ⟨F,⟨fn,⟨A,seq⟩,?_⟩,n,p,H,l,j,T,a,hn,hp,hq,hl,trial,hj,succ,ht,mix,ha.1,ay,ap,?_⟩
  · intro k hk
    obtain_dep ⟨q,qh,qa,_,tq,_⟩ := slots k hk
    have qn := trace s master Ω gen gs ez e chk F fn seq.1 k q T j hk qh.1 tq
    exact ⟨q,T,j,qh,qn,O.trans q p r qh.1 hp hr
      (O.trans q a p qh.1 ha.1 hp qa ap) pr,ht,tn,hj,tq⟩
  intro k hk
  obtain_dep ⟨q,qh,qa,eq,tq,safeQ⟩ := slots k hk
  exact ⟨q,qh.1,qa,eq,tq,safeQ,locks_digits Z next data plan gen gc ez e chk all inj vf hull.1 hk tq⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
