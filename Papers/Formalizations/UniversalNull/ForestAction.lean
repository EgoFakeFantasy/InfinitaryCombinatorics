import Formalizations.UniversalNull.Paste
import YesMetaZFC.Model.Forcing.Automorphism.RealSetName

/-! Weak homogeneity of the forest by genuine automorphisms on
the entire internally constructed order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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

section
variable (M : Structure.{u})
set_predicate MovesKeys_d / movesKeys_m (w P f p q) in M :=
  ⟪∀ k ∈ w, ∀ j, entry_sat_l(k,j,f) → ∀ x ∈ P, ∀ a,
    label_sat_l(q,k,x,a) ↔ label_sat_l(p,j,x,a)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Transport_d / transport_m (w P D V f g) in M using I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(g,D,D) ∧
    (∀ p q, entry_sat_l(p,q,g) → movesKeys_sat_l(w,P,f,p,q)) ∧
    ∀ p q s t, entry_sat_l(p,s,g) → entry_sat_l(q,t,g) →
      (entry_sat_l(p,q,V) ↔ entry_sat_l(s,t,V))⟫

set_predicate Homogeneous_d / homogeneous_m () bound in M using I :=
  ⟪∀ w P T R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ a ∈ T, entry_sat_l(a,b,R)) →
    ∃ X D V h, system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      h ∈ D ∧ (∀ p ∈ D, entry_sat_l(p,h,V)) ∧
      (∀ f, swap_sat_l(w,f) → ∃ g, Transport_d(w,P,D,V,f,g)) ∧
      ∀ p ∈ D, ∀ q ∈ D, ∃ f g s r, swap_sat_l(w,f) ∧ Transport_d(w,P,D,V,f,g) ∧
        entry_sat_l(p,s,g) ∧ r ∈ D ∧ entry_sat_l(r,s,V) ∧ entry_sat_l(r,q,V)⟫
end

variable (hw : M.IsOmega w) (sys : System_d pairs w P X T R b D V)
    (sw : Swap_d pairs w f)

include sw in
theoremₛ inverse_key (h : MovesKeys_d M w P f p q) : MovesKeys_d M w P f q p := by
  intro i _ j ij x hx a
  exact (h j (sw.1.output_mem_of_pairMember ij) i (sw.2.1 i j ij) x hx a).symm

include sys sw in
theoremₛ key_mono (hp : M.mem p D) (hq : M.mem q D) (rp : MovesKeys_d M w P f s p)
    (tq : MovesKeys_d M w P f t q) (st : ent s t V) : ent p q V := by
  refine (sys.2.2 p q).mpr ⟨hp,hq,?_⟩
  intro k hk x hx a c e d
  obtain_dep ⟨j,hj,kj⟩ := sw.1.2.2 k hk
  exact ((sys.2.2 s t).mp st).2.2 j hj x hx a c ((rp k hk j kj x hx a).mp e)
    ((tq k hk j kj x hx c).mp d)

include sys sw hw in
theoremₛ transport : ∃ g, Transport_d pairs w P D V f g := by
  obtain_dep ⟨n,empty,hn⟩ := hw.1.1
  obtainₛ g,fn,read := ⟪p ∈ D ↦ q ∈ D | q ∈ D ∧ movesKeys_sat_l(w,P,f,p,q)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨q,hq,law⟩ := paste Z sys hw hn sw hp hp
    refine ⟨q,hq,?_⟩
    intro k hk j kj x hx a
    apply (law k hk x hx a).trans
    refine ⟨?_,fun h => .inr ⟨empty k,j,kj,h⟩⟩
    rintro (⟨k0,_⟩ | ⟨_,i,ki,h⟩)
    · exact (empty k k0).elim
    exact (sw.1.1.2 k i j ki kj) ▸ h
  case unique =>
    rintro p _ q r ⟨hq,mq⟩ ⟨hr,mr⟩
    apply label_ext Z sys.1 ((sys.2.1 q).mp hq).1 ((sys.2.1 r).mp hr).1
    intro i hi x hx a
    obtain_dep ⟨j,_,ij⟩ := sw.1.2.2 i hi
    exact (mq i hi j ij x hx a).trans (mr i hi j ij x hx a).symm
  have inv p q (pq : ent p q g) : ent q p g := by
    obtain ⟨hp,hq,m⟩ := (read p q).mp pq
    exact (read q p).mpr ⟨hq,hp,inverse_key Z sw m⟩
  refine ⟨g,⟨⟨fn,fun p q r pr qr => fn.1.2 r p q (inv p r pr) (inv q r qr)⟩,?_⟩,
    fun p q e => ((read p q).mp e).2.2,?_⟩
  · intro q hq
    obtain_dep ⟨p,hp,qp⟩ := fn.2.2 q hq
    exact ⟨p,hp,inv q p qp⟩
  intro p q s t ps qt
  obtain ⟨hp,hs,m⟩ := (read p s).mp ps
  obtain ⟨hq,ht,n⟩ := (read q t).mp qt
  exact ⟨key_mono Z sys sw hs ht m n,
    key_mono Z sys sw hp hq (inverse_key Z sw m) (inverse_key Z sw n)⟩

theoremₛ as_automorphism (move : Transport_d pairs w P D V f g) :
    Aut_d M D V D g := by
  apply aut_of_bij_l Z.1 (KP.exists_pair kp) move.1 move.2.2
  intro p q pq
  exact ⟨fun e => (KP.mem_irrefl_d kp D (e ▸ move.1.1.1.input_mem_of_pairMember pq)).elim,
    fun e => (KP.mem_irrefl_d kp D (e ▸ move.1.1.1.output_mem_of_pairMember pq)).elim⟩

theoremₛ homogeneous_in_model : Homogeneous_d pairs := by
  intro w P T R b hw _ labels hb high
  obtain_dep ⟨X,D,V,sys⟩ := build Z w P T R b
  obtain_dep ⟨h,hd,greatest⟩ := top Z sys hw hb high
  refine ⟨X,D,V,h,sys,order Z sys labels,hd,greatest,fun _ h => transport Z hw sys h,?_⟩
  intro p hp q hq
  obtain_dep ⟨fp,i,hi,li⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨fq,j,hj,lj⟩ := (sys.2.1 q).mp hq
  obtain_dep ⟨n,hn,ni,nj⟩ := join_nat Z hw hi hj
  obtain_dep ⟨f,sw,away⟩ := fresh_swap Z hw hn
  obtain_dep ⟨g,move⟩ := transport Z hw sys sw
  obtain_dep ⟨s,hs,ps⟩ := move.1.1.1.2.2 p hp
  obtain_dep ⟨r,hr,law⟩ := paste Z sys hw hn sw hp hq
  have fr := ((sys.2.1 r).mp hr).1
  have transposed := move.2.1 _ _ ps
  refine ⟨f,g,s,r,sw,move,ps,hr,(sys.2.2 r s).mpr ⟨hr,hs,?_⟩,
    (sys.2.2 r q).mpr ⟨hr,hq,?_⟩⟩
  · intro k hk x hx a c ra sc
    obtain_dep ⟨u,hu,ku⟩ := sw.1.2.2 k hk
    have pc := (transposed k hk u ku x hx c).mp sc
    by_cases kn : M.mem k n
    · have eq := unique Z fp (li.1 u hu (fun ui => away k kn u ku (ni u ui)) x hx) pc
      exact eq ▸ high a (label_mem Z fr ra)
    have rc := (law k hk x hx c).mpr (.inr ⟨kn,u,ku,pc⟩)
    exact (unique Z fr ra rc) ▸ labels.refl a (label_mem Z fr ra)
  intro k hk x hx a c ra qc
  by_cases kn : M.mem k n
  · have rc := (law k hk x hx c).mpr (.inl ⟨kn,qc⟩)
    exact (unique Z fr ra rc) ▸ labels.refl a (label_mem Z fr ra)
  have eq := unique Z fq (lj.1 k hk (fun kj => kn (nj k kj)) x hx) qc
  exact eq ▸ high a (label_mem Z fr ra)

def homogeneous : Sentence := ⟨homogeneous_m,homogeneous_m_freeClosed⟩

theoremₛ derives_homogeneous : Derives ZFC homogeneous := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (homogeneous_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (homogeneous_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
