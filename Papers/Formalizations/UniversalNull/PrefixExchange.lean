import Formalizations.UniversalNull.PrefixMatching
import Formalizations.UniversalNull.PrefixImage

/-! The simultaneous exchange is an involution, including at
points outside every listed cylinder. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

theoremₛ exchange_graph (hw : M.IsOmega w) (power : pow P w)
    (prod : M.IsCartesianProduct pairs X w P) (hN : M.mem N w)
    (mat : Matching_d M P N H) :
    ∃ f, M.IsSetBijectionFromTo pairs f X X ∧ (∀ r s, ent r s f → ent s r f) ∧
      ∀ k x l y, Point_d M f k x l y ↔ M.mem k w ∧ M.mem x P ∧ M.mem l w ∧ M.mem y P ∧
        Exchange_d pairs w P H k x l y := by
  have dom r k x (hr : M.mem r X) (rx : KPair_d M r k x) : M.mem k w ∧ M.mem x P := by
    obtain_dep ⟨l,hl,y,hy,ry⟩ := (prod r).mp hr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx ry
    exact ⟨hl,hy⟩
  obtainₛ f,fn,read := ⟪r ∈ X ↦ s ∈ X | s ∈ X ∧ exchangePair_sat_l(w,P,H,r,s)⟫ using pairs
  case total =>
    intro r hr
    obtain_dep ⟨k,hk,x,hx,rx⟩ := (prod r).mp hr
    obtain_dep ⟨l,hl,y,hy,xy⟩ := exchange_total Z hw power hN mat hk hx
    obtain_dep ⟨s,sy⟩ := (pairs).total l y
    exact ⟨s,(prod s).mpr ⟨l,hl,y,hy,sy⟩,k,x,l,y,rx,sy,xy⟩
  case unique =>
    rintro r hr s t ⟨hs,k,x,l,y,rx,sy,xy⟩ ⟨ht,k',x',m,v,rx',tv,xv⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx rx'
    obtain ⟨rfl,rfl⟩ := exchange_unique Z hw power hN mat (dom r k x hr rx).2
      (dom s l y hs sy).2 (dom t m v ht tv).2 xy xv
    exact (pairs).unique sy tv
  have sym r s (rs : ent r s f) : ent s r f := by
    obtain_dep ⟨hr,hs,k,x,l,y,rx,sy,xy⟩ := (read r s).mp rs
    exact (read s r).mpr ⟨hs,hr,l,y,k,x,sy,rx,exchange_symm Z mat xy⟩
  refine ⟨f,⟨⟨fn,fun r s t rt st => fn.1.2 t r s (sym r t rt) (sym s t st)⟩,?_⟩,sym,?_⟩
  · intro r hr
    obtain_dep ⟨s,hs,rs⟩ := fn.2.2 r hr
    exact ⟨s,hs,sym r s rs⟩
  intro k x l y
  constructor
  · rintro ⟨r,s,rx,sy,rs⟩
    obtain_dep ⟨hr,hs,k',x',l',y',rx',sy',xy⟩ := (read r s).mp rs
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx rx'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sy sy'
    exact ⟨(dom r k x hr rx).1,(dom r k x hr rx).2,(dom s l y hs sy).1,(dom s l y hs sy).2,xy⟩
  rintro ⟨hk,hx,hl,hy,xy⟩
  obtain_dep ⟨r,rx⟩ := (pairs).total k x
  obtain_dep ⟨s,sy⟩ := (pairs).total l y
  exact ⟨r,s,rx,sy,(read r s).mpr ⟨(prod r).mpr ⟨k,hk,x,hx,rx⟩,
    (prod s).mpr ⟨l,hl,y,hy,sy⟩,k,x,l,y,rx,sy,xy⟩⟩

theoremₛ exchange_pieces (hw : M.IsOmega w) (power : pow P w)
    (prod : M.IsCartesianProduct pairs X w P) (hN : M.mem N w)
    (mat : Matching_d M P N H) (fam : Family_d pairs w P X F) :
    ∃ f, M.mem f F ∧ (∀ r s, ent r s f → ent s r f) ∧
      ∀ k x l y, Point_d M f k x l y ↔ M.mem k w ∧ M.mem x P ∧ M.mem l w ∧ M.mem y P ∧
        Exchange_d pairs w P H k x l y := by
  obtain_dep ⟨f,bij,sym,read⟩ := exchange_graph Z hw power prod hN mat
  obtain_dep ⟨B,sB,hB⟩ := hw.1.2 N hN
  have ord := (hw.isOrdinal kp).mem hN
  have sub := ((hw.isOrdinal kp).mem hB).transitive.memberSubset sB.predecessor_mem
  refine ⟨f,(fam f).mpr ⟨B,hB,bij,?_⟩,sym,read⟩
  intro k x l y xy
  obtain ⟨hk,_,hl,_,rule⟩ := (read k x l y).mp xy
  rcases rule with ⟨c,d,cd,i,a,j,b,ct,dt,t,ht,tx,ty⟩ | ⟨idle,rfl,rfl⟩
  · obtain ⟨kn,hi⟩ := sizes mat cd ct
    obtain ⟨ln,hj⟩ := sizes mat (mat.1 c d cd).1 dt
    refine ⟨fun h => (h.elim (fun h => h (sub k kn)) (fun h => h (sub l ln))).elim,
      fun _ => ⟨i,sub i hi,j,sub j hj,⟨t,ht,⟨fun _ _ => Iff.rfl,tx.2⟩,
        ⟨fun _ _ => Iff.rfl,ty.2⟩⟩,?_⟩⟩
    rintro u hu v hv ⟨s,hs,su,sv⟩
    exact (read k u l v).mpr ⟨hk,hu,hl,hv,.inl ⟨c,d,cd,i,a,j,b,ct,dt,s,hs,
      ⟨link tx.1 su.1,su.2⟩,⟨link ty.1 sv.1,sv.2⟩⟩⟩
  obtain_dep ⟨t,ht,tx⟩ := strip Z hw power (show CantorMass.Agree_d M N x x from fun _ _ => Iff.rfl)
  refine ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨N,sB.predecessor_mem,N,sB.predecessor_mem,
    ⟨t,ht,tx,tx⟩,?_⟩⟩
  rintro u hu v hv ⟨s,_,su,sv⟩
  have eq := unique Z hw power hN hu hv su sv
  subst v
  refine (read k u k u).mpr ⟨hk,hu,hk,hu,.inr ⟨?_,rfl,rfl⟩⟩
  rintro c d cd ⟨i,a,ct,au⟩
  exact idle c d cd ⟨i,a,ct,link au (trim (ord.transitive.memberSubset (sizes mat cd ct).2)
    (flip su.1))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
