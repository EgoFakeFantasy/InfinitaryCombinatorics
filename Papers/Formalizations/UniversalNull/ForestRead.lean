import Formalizations.UniversalNull.DecisionRows
import Formalizations.UniversalNull.SampleChart
import Formalizations.UniversalNull.DiagonalChecked

/-! Define the reading on every branch in the forest extension. The
definition asks for a cylinder of old inputs with positive decisions.
The value at a new branch is determined by the very same level table. -/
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

section
variable (M : Structure.{u})

set_predicate Vote_d / vote_m (S H k x i) in M :=
  ⟪∃ p ∈ S, ∃ a, label_sat_l(p,k,x,a) ∧ entry_sat_l(i,a,H)⟫

set_predicate Readout_d / readout_m (w Q S H k x y) in M :=
  ⟪∀ i, i ∈ y ↔ i ∈ w ∧ ∃ m ∈ w, ∀ t ∈ Q,
    CantorMass.agree_sat_l(m,x,t) → Vote_d(S,H,k,t,i)⟫

set_predicate Reads_d / reads_m (w Q S H k f) in M :=
  ⟪∀ x y, entry_sat_l(x,y,f) → Readout_d(w,Q,S,H,k,x,y)⟫

set_predicate Stable_d / stable_m (T R H a i) in M :=
  ⟪∀ c ∈ T, entry_sat_l(c,a,R) → (entry_sat_l(i,c,H) ↔ entry_sat_l(i,a,H))⟫
end

theoremₛ make_reading (py : M.IsPowerSetOf P w) (Q S H k : M.Domain) :
    ∃ f, fn f P P ∧ Reads_d M w Q S H k f := by
  obtainₛ f,ff,read := ⟪x ∈ P ↦ y ∈ P | readout_sat_l(w,Q,S,H,k,x,y)⟫ using pairs
  case total =>
    intro x _
    obtainₛ y,cut := ⟪i ∈ w | ∃ m ∈ w, ∀ t ∈ Q, CantorMass.agree_sat_l(m,x,t) →
      vote_sat_l(S,H,k,t,i)⟫
    exact ⟨y,cut⟩
  case unique => exact fun _ _ _ _ a c => Z.1.eq_of_same_members _ _ fun i => (a i).trans (c i).symm
  case bound => exact fun _ y _ h => (py y).mpr fun i hi => ((h i).mp hi).1
  exact ⟨f,ff,fun x y xy => ((read x y).mp xy).2⟩

theoremₛ stable_answer (bits : RowQuotient.Bits M w T R H K) (ha : M.mem a T)
    (ans : RowQuotient.Answer_d M H K i a) : Stable_d M T R H a i := by
  intro c hc ca
  have down := bits.down a c ha hc ca i
  refine ⟨fun pos => ?_,down.1⟩
  exact ans.resolve_right fun neg => bits.disjoint c hc i pos (down.2 neg)

open RandomInput Guardrail.Prediction
variable {N : Structure.{u}} (Z' : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (all : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
variable {Ω : M.Domain → Prop} {S' P' f' x' y' u' v' : N.Domain}
    (gen : Generic_d M D V D Ω) (gs : ∀ v, N.mem v S' ↔ ∃ p, Ω p ∧ e p = v)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (sys : System_d pairs w P X T R b D V)
    (bits : RowQuotient.Bits M w T R H K)
    (hk : M.mem k w) (py' : N.IsPowerSetOf P' (e w))
local_alias "edge" => image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj all

include Z Z' inj all gs in
theoremₛ old_vote :
    Vote_d N S' (e H) (e k) (e x) (e i) ↔
      ∃ p, Ω p ∧ ∃ a, Label_d M p k x a ∧ ent i a H := by
  constructor
  · rintro ⟨p,hp,a,⟨j,key,ja⟩,ia⟩
    obtain_dep ⟨q,gq,rfl⟩ := (gs p).mp hp
    obtain_dep ⟨l,c,lc,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj all ja
    obtain_dep ⟨u,kx⟩ := (pairs).total k x
    have eq := inj (kpair_unique_l N Z'.1 key (image_kpair_l e all kx))
    subst l
    exact ⟨q,gq,c,⟨u,kx,lc⟩,(edge i c H).mpr ia⟩
  rintro ⟨p,gp,a,⟨j,key,ja⟩,ia⟩
  exact ⟨e p,(gs _).mpr ⟨p,gp,rfl⟩,e a,⟨e j,image_kpair_l e all key,
    (edge j a p).mp ja⟩,(edge i a H).mp ia⟩

include Z Z' inj all gen gs sys bits hk in
theoremₛ read_vote (gp : Ω p) (hx : M.mem x P) (pa : Label_d M p k x a)
    (stable : Stable_d M T R H a i) :
    Vote_d N S' (e H) (e k) (e x) (e i) ↔ ent i a H := by
  rw [old_vote Z Z' e inj all gs]
  refine ⟨?_,fun ia => ⟨p,gp,a,pa,ia⟩⟩
  rintro ⟨q,gq,c,qc,ic⟩
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  obtain_dep ⟨d,hd,rd⟩ := lookup Z sys.1 ((sys.2.1 r).mp (gen.proper r gr).1).1 hk hx
  have hc := label_mem Z ((sys.2.1 q).mp (gen.proper q gq).1).1 qc
  have da := ((sys.2.2 r p).mp rp).2.2 k hk x hx d a rd pa
  have dc := ((sys.2.2 r q).mp rq).2.2 k hk x hx d c rd qc
  exact (stable d hd da).mp ((bits.down c d hc hd dc i).1 ic)

include Z Z' inj all gen gs hw py sys bits hk py' in
theoremₛ read_level (gp : Ω p) (hm : M.mem m w) (level : Level_d M w P b p m)
    (read : Readout_d N (e w) (e P) S' (e H) (e k) x' y') (hx : N.mem x' P')
    (ht : M.mem t P) (xt : Agree_d N (e m) x' (e t))
    (ta : Label_d M p k t a) (hi : M.mem i w) (stable : Stable_d M T R H a i) :
    N.mem (e i) y' ↔ ent i a H := by
  have near u (hu : M.mem u P) (xu : Agree_d N (e m) x' (e u)) :
      Vote_d N S' (e H) (e k) (e u) (e i) ↔ ent i a H :=
    read_vote Z Z' e inj all gen gs sys bits hk gp hu
      (level.2 k hk t ht u hu ((old_agree e inj all).mp (link (flip xt) xu)) a ta) stable
  rw [read (e i)]
  constructor
  · rintro ⟨_,l,hl,hit⟩
    have law := checked_law Z Z' e inj all hw py
    obtain_dep ⟨s,hs,ls,ms⟩ := join_nat Z' law.1 hl ((mem).mpr hm)
    obtain_dep ⟨z,hz,xz⟩ := (law.2 P' py').1.2 x' hx s hs
    obtain_dep ⟨u,hu,rfl⟩ := (all P z).mp hz
    exact (near u hu (trim ms xz)).mp (hit _ hz (trim ls xz))
  intro pos
  refine ⟨(mem).mpr hi,e m,(mem).mpr hm,?_⟩
  intro z hz xz
  obtain_dep ⟨u,hu,rfl⟩ := (all P z).mp hz
  exact (near u hu xz).mpr pos

include Z Z' inj all gen gs hw py sys bits hk py' in
/-- Compare the spatial reading with the label generic of Branch.lean.
This works for an arbitrary branch in the larger structure. -/
theoremₛ read_trace (ord : Cond_order_d M T R T) (hb : M.mem b T)
    (read : Readout_d N (e w) (e P) S' (e H) (e k) x' y') (hx : N.mem x' P')
    (hi : M.mem i w) :
    N.mem (e i) y' ↔ ∃ a, trace M N e x' w P b T R k Ω a ∧ ent i a H := by
  constructor
  · intro iy
    obtain_dep ⟨n,s,hn⟩ := hw.1.2 i hi
    obtain_dep ⟨p,gp,dec⟩ := generic_decisions Z hw ord hb sys bits hk hn gen
    have hp := (gen.proper p gp).1
    obtain_dep ⟨ff,m,hm,lev⟩ := (sys.2.1 p).mp hp
    obtain_dep ⟨t,ht,tx⟩ := old_prefix Z Z' e inj all hw (checked_law Z Z' e inj all hw py).1 py x' hm
    obtain_dep ⟨a,ha,ta⟩ := lookup Z sys.1 ff hk ht
    have stable := stable_answer bits ha (dec t ht a ta i s.predecessor_mem)
    exact ⟨a,⟨ha,p,a,gp,⟨m,hm,lev,t,ht,tx,ta⟩,ord.refl a ha⟩,
      (read_level Z Z' e inj all gen gs hw py sys bits hk py' gp hm lev read hx ht
        (flip tx) ta hi stable).mp iy⟩
  rintro ⟨a,⟨ha,p,d,gp,⟨m,hm,lev,t,ht,tx,td⟩,da⟩,ia⟩
  have hd := label_mem Z ((sys.2.1 p).mp (gen.proper p gp).1).1 td
  have pos := (bits.down a d ha hd da i).1 ia
  exact (read_level Z Z' e inj all gen gs hw py sys bits hk py' gp hm lev read hx ht
    (flip tx) td hi (stable_answer bits hd (.inl pos))).mpr pos

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
