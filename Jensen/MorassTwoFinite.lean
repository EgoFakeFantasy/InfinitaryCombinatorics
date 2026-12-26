import MorassTwoMixed

/-! # One simultaneous request in the object language

The requested level is strict. The requested point and the target
of the requested arrow may be on the last row. There is no incidence
assumption connecting these three requests.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate HitLevel_d / morassTwoHitLevel_m (a f y) in M :=
  ⟪∃ x ∈ a, Level_d(f,x,y)⟫

set_predicate HitPoint_d / morassTwoHitPoint_m (D a f y v) in M :=
  ⟪∃ x u, Le_d(x,a) ∧ Label_d(D,x,u) ∧ Level_d(f,x,y) ∧ Point_d(f,x,u,v)⟫

set_predicate HitArrow_d / morassTwoHitArrow_m (D a f u v t) in M :=
  ⟪∃ x y e, Le_d(y,a) ∧ Leg_d(D,x,y,e) ∧ Level_d(f,x,u) ∧ Level_d(f,y,v) ∧ Image_d(f,x,y,e,t)⟫

set_predicate Packet_d / morassTwoPacket_m (r l u v x y t) in M :=
  ⟪∃ p q, kpair_sat_l(r,p,q) ∧ Rd_triple_d(p,l,u,v) ∧ Rd_triple_d(q,x,y,t)⟫

set_predicate Request_d / morassTwoRequest_m (D b r) in M :=
  ⟪∃ l u v x y t, Packet_d(r,l,u,v,x,y,t) ∧ l ∈ b ∧ Le_d(u,b) ∧ Label_d(D,u,v) ∧
    Le_d(y,b) ∧ Leg_d(D,x,y,t)⟫

set_predicate Hit_d / morassTwoHit_m (D a f r) in M :=
  ⟪∃ l u v x y t, Packet_d(r,l,u,v,x,y,t) ∧ HitLevel_d(a,f,l) ∧
    HitPoint_d(D,a,f,u,v) ∧ HitArrow_d(D,a,f,x,y,t)⟫

theoremₛ packet_ex (Z : M.Models ZF) (l u v x y t : M.Domain) :
    ∃ r, Packet_d r l u v x y t := by
  have triple (a b c : M.Domain) : ∃ p, Rd_triple_d p a b c := by
    obtain ⟨w,h⟩ := (pairs Z).total b c
    obtain ⟨p,m⟩ := (pairs Z).total a w
    exact ⟨p,w,h,m⟩
  obtain ⟨p,m⟩ := triple l u v
  obtain ⟨q,n⟩ := triple x y t
  obtain ⟨r,z⟩ := (pairs Z).total p q
  exact ⟨r,p,q,z,m,n⟩

theoremₛ Hit_d.read (h : Hit_d D a f r) (code : Packet_d r l u v x y t) :
    HitLevel_d a f l ∧ HitPoint_d D a f u v ∧ HitArrow_d D a f x y t := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,p,m,n⟩,hits⟩ := h
  obtain ⟨_,_,q,m',n'⟩ := code
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M p q
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l m m'
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l n n'
  exact hits

/-- The part of a factorization needed to transport a request. -/
structure Through (D a b c f p g : M.Domain) : Prop where
  ord : M.IsOrdinal a
  first : Embedding_d D a b p
  last : Embedding_d D b c g
  full : Embedding_d D a c f
  eq : Vertical_d D a p g f

namespace Through
variable (through : Through D a b c f p g)
include through

theoremₛ level (h : HitLevel_d a f l) : HitLevel_d b g l := by
  obtain ⟨x,l,q⟩ := h
  obtain ⟨y,_,e,t⟩ := through.eq.level through.first through.last through.full (.inr l) q
  exact ⟨y,through.first.lt l e,t⟩

theoremₛ point (h : HitPoint_d D a f u v) : HitPoint_d D b g u v := by
  obtain ⟨x,y,l,r,s,t⟩ := h
  obtain ⟨z,w,e,q⟩ := through.eq.level through.first through.last through.full l s
  obtain ⟨d,lab,_,h'⟩ := through.eq.point through.first through.last through.full l w e r t
  exact ⟨z,d,w,lab,q,h'⟩

theoremₛ arrow (h : HitArrow_d D a f x y t) : HitArrow_d D b g x y t := by
  obtain ⟨u,v,w,l,r,s,d,q⟩ := h
  obtain ⟨i,ia,e,hx⟩ := through.eq.level through.first through.last through.full (.inr (l.below through.ord r.1)) s
  obtain ⟨j,ja,k,hy⟩ := through.eq.level through.first through.last through.full l d
  obtain ⟨z,hz,_,v'⟩ := through.eq.image through.first through.last through.full l ia ja e k r q through.ord
  exact ⟨i,j,z,ja,hz,hx,hy,v'⟩

theoremₛ hit (h : Hit_d D a f r) : Hit_d D b g r := by
  obtain ⟨l,u,v,x,y,t,z,h₁,h₂,h₃⟩ := h
  exact ⟨l,u,v,x,y,t,z,through.level h₁,through.point h₂,through.arrow h₃⟩

end Through

structure LimitRow (Z : M.Models ZF) (D U H k c C : M.Domain) : Prop where
  stages : Stages_d D U H
  ord : M.IsOrdinal H
  mem : M.mem k H
  lim : M.IsLimitOrdinal k
  cell : Cell_d U k c C

namespace LimitRow
variable (rowData : LimitRow Z D U H k c C)
include rowData

theoremₛ lift (x : Cell_d U i a A) (y : Cell_d U j b B)
    (h : Leg_d U i k f) (s : Leg_d U i j p) (t : Leg_d U j k g)
    (m : Vertical_d D a p g f) : Through D a b c f p g := by
  have r := rowData.stages.row rowData.mem rowData.cell
  exact ⟨rowData.stages.ord (rowData.ord.transitive _ rowData.mem _ h.1) x,
    (rowData.stages.row (rowData.ord.transitive _ rowData.mem _ t.1) y).map x s,r.map y t,r.map x h,m⟩

theoremₛ request (h : Request_d D c r) :
    ∃ j b B g, Cell_d U j b B ∧ Leg_d U j k g ∧ Hit_d D b g r := by
  obtain ⟨l,u,v,x,y,t,z,hl,hu,hv,hy,ht⟩ := h
  have s := rowData.stages
  have row := (s.row rowData.mem rowData.cell).limit rowData.lim
  obtain ⟨i,_,a,A,f,ci,fi,h₁⟩ := row.2.1 l hl
  obtain ⟨j,_,b,B,g,x₁,u₁,cj,gj,h₂⟩ := row.2.2.1 u v hu hv
  obtain ⟨n,_,d,E,m,x₂,y₂,e₂,cn,mn,h₃⟩ := row.2.2.2 x y t hy ht
  obtain ⟨o,ok,_,_,p,e,w,po,ei,wj,v₁,v₂⟩ :=
    s.mixed Z rowData.ord rowData.mem rowData.lim ci cj fi gj
  obtain ⟨a',A',co⟩ := s.1.cell (rowData.ord.transitive _ rowData.mem _ ok)
  have h₁' := (rowData.lift ci co fi ei po v₁).level h₁
  have h₂' := (rowData.lift cj co gj wj po v₂).point ⟨x₁,u₁,h₂⟩
  obtain ⟨q,qk,_,_,g',r',t',gq,ro,tn,v₃,v₄⟩ :=
    s.mixed Z rowData.ord rowData.mem rowData.lim co cn po mn
  obtain ⟨b',B',cq⟩ := s.1.cell (rowData.ord.transitive _ rowData.mem _ qk)
  have W := rowData.lift co cq po ro gq v₃
  exact ⟨q,b',B',g',cq,gq,l,u,v,x,y,t,z,W.level h₁',W.point h₂',
    (rowData.lift cn cq mn tn gq v₄).arrow ⟨x₂,y₂,e₂,h₃⟩⟩

end LimitRow

/-! ## Induction in the model

The input list may have nonstandard length. The incoming embedding
and all three sorts of request share one final embedding.
-/

set_predicate Requests_d / morassTwoRequests_m (D c R n) in M :=
  ⟪∀ m ∈ n, ∃ r, rd_entry0_sat_l(m,r,R) ∧ Request_d(D,c,r) ∧
    ∀ s, rd_entry0_sat_l(m,s,R) → Same_d(s,r)⟫

set_predicate ReadsAll_d / morassTwoReadsAll_m (D b g R n) in M :=
  ⟪∀ m ∈ n, ∀ r, rd_entry0_sat_l(m,r,R) → Hit_d(D,b,g,r)⟫

set_predicate Refine_d / morassTwoRefine_m (D U k i a f R n) in M :=
  ⟪∃ j ∈ k, i ∈ j ∧ ∃ b B p g, Cell_d(U,j,b,B) ∧
    Leg_d(U,i,j,p) ∧ Leg_d(U,j,k,g) ∧ Vertical_d(D,a,p,g,f) ∧ ReadsAll_d(D,b,g,R,n)⟫

set_predicate Handles_d / morassTwoHandles_m (D U k c n) in M :=
  ⟪∀ i a A f R, Cell_d(U,i,a,A) → Leg_d(U,i,k,f) →
    Requests_d(D,c,R,n) → Refine_d(D,U,k,i,a,f,R,n)⟫

namespace LimitRow
variable (rowData : LimitRow Z D U H k c C)
include rowData

theoremₛ first (zero : ∀ x, ¬ M.mem x e) : Handles_d D U k c e := by
  intro i a A f R x h _
  obtain ⟨j,jk,ij,_,g,p,_,jg,ip,_,v,_⟩ := rowData.stages.mixed Z rowData.ord rowData.mem rowData.lim x x h h
  obtain ⟨b,B,y⟩ := rowData.stages.1.cell (rowData.ord.transitive _ rowData.mem _ jk)
  exact ⟨j,jk,ij,b,B,p,g,y,ip,jg,v,fun _ m => (zero _ m).elim⟩

theoremₛ next (step : M.SuccessorOf n m) (ih : Handles_d D U k c m) :
    Handles_d D U k c n := by
  intro i a A f R ci fi stream
  have s := rowData.stages
  have low : Requests_d D c R m := fun l h => stream l ((step l).mpr (.inl h))
  obtain ⟨j,jk,ij,b,B,p,g,cj,pj,gj,v,read⟩ := ih _ _ _ _ _ ci fi low
  obtain ⟨r,mr,req,unique⟩ := stream m step.predecessor_mem
  obtain ⟨o,d,E,w,co,wo,hit⟩ := rowData.request req
  obtain ⟨q,qk,jq,_,t,u,y,tq,uj,yo,e,h⟩ := s.mixed Z rowData.ord rowData.mem rowData.lim cj co gj wo
  have qH := rowData.ord.transitive _ rowData.mem _ qk
  obtain ⟨z,F,cq⟩ := s.1.cell qH
  obtain ⟨p',ip',pv⟩ := ((s.row qH cq).triple ij jq ci).1 _ _ pj uj
  have through := rowData.lift cj cq gj uj tq e
  have ri := s.row (rowData.ord.transitive _ rowData.mem _ jk) cj
  have oa := s.ord (rowData.ord.transitive _ rowData.mem _ fi.1) ci
  refine ⟨q,qk,ip'.1,z,F,p',t,cq,ip',tq,
    pv.assoc e v (ri.map ci pj) through.first ((s.row qH cq).map ci ip') oa,?_⟩
  intro l ln a' entry
  rcases pred_cases Z step ln with eq|lm
  · subst l
    obtain rfl := unique _ entry
    exact (rowData.lift co cq wo yo tq h).hit hit
  exact through.hit (read _ lm _ entry)

theoremₛ finite (hw : M.IsOmega ω) (nw : M.mem n ω) : Handles_d D U k c n := by
  obtainₛ X, read := ⟪i ∈ ω | Handles_d(D,U,k,c,i)⟫
  suffices ind : M.IsInductive X from ((read n).mp (hw.2 _ ind n nw)).2
  constructor
  · obtain ⟨x,empty,xw⟩ := hw.1.1
    exact ⟨x,empty,(read _).mpr ⟨xw,rowData.first empty⟩⟩
  intro i m
  obtain ⟨iw,g⟩ := (read i).mp m
  obtain ⟨j,s,jw⟩ := hw.1.2 i iw
  exact ⟨j,s,(read j).mpr ⟨jw,rowData.next s g⟩⟩

end LimitRow

set_predicate FiniteLaw_d / morassTwoFiniteLaw_m () in M :=
  ⟪∀ D U H ω, Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) →
    Formula.satisfies_isOmega_iff(ω) → ∀ k ∈ H, Formula.satisfies_isLimitOrdinal_iff(k) →
      ∀ c C, Cell_d(U,k,c,C) → ∀ n ∈ ω, Handles_d(D,U,k,c,n)⟫

def finiteLaw : Sentence := ⟨morassTwoFiniteLaw_m,morassTwoFiniteLaw_m_freeClosed⟩

theoremₛ finite_models (Z : M.Models ZF) : M.SatisfiesSentence finiteLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFiniteLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D U H ω o s hw k kH l c C ck n nw
  have L : LimitRow Z D U H k c C := ⟨s,o,kH,l,ck⟩
  exact L.finite hw nw

theoremₛ finite_derives : Derives ZF finiteLaw :=
  of_models .extensionality fun _ => finite_models

theoremₛ finite_in_L_derives : Derives ZF (inL finiteLaw) :=
  in_L _ fun _ h => finite_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
