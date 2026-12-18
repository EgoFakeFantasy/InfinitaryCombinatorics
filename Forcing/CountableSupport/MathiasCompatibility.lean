import MathiasFusion

/-! Predensity of the sub-stems over a fixed stage of a Mathias fusion. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

theoremₛ components (pos : Poset_d pairs ω A T top)
    (ps : KPair_d M p s a) (hp : M.mem p A) : StemPool_d pairs ω s a := by
  obtain_dep ⟨_,_,h,pool⟩ := (pos.1 p).mp hp
  obtain ⟨rfl,rfl⟩ := pairs.injective ps h
  exact pool

theoremₛ tail_le (pos : Poset_d pairs ω A T top)
    (hp : M.mem p A) (ps : KPair_d M p s a) (qs : KPair_d M q s b)
    (sub : M.MemberSubset b a) (big : Full_d M ω b) :
    M.mem q A ∧ Entry_d M q p T := by
  have hq := (pos.1 q).mpr ⟨s,b,qs,shrink Z (components Z pos ps hp) sub big⟩
  exact ⟨hq,(pos.2.2.1 q p).mpr ⟨hq,hp,s,b,s,a,qs,ps,fun _ h => h,
    sub,fun _ h => Or.inl h⟩⟩

theoremₛ below_parts (pos : Poset_d pairs ω A T top) (ps : KPair_d M p s a)
    (qt : KPair_d M q t b) (qp : Entry_d M q p T) :
    M.MemberSubset s t ∧ M.MemberSubset b a ∧ ∀ x, M.mem x t → M.mem x s ∨ M.mem x a := by
  obtain_dep ⟨_,_,_,_,_,_,q',p',h⟩ := (pos.2.2.1 q p).mp qp
  obtain ⟨rfl,rfl⟩ := pairs.injective ps p'
  obtain ⟨rfl,rfl⟩ := pairs.injective qt q'
  exact h

/-- Intersect the new stem with the reserved points. The remaining
tail misses at most finitely many points of the chosen reservoir.
At a sufficiently late stage this recovers the entire new stem. -/
theoremₛ align (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (pool : StemPool_d pairs ω s a) (hi : M.mem i ω)
    (part : Parts_d pairs ω s a R i d b)
    (cover : ∀ x, M.mem x c → M.mem x d ∨ M.mem x b)
    (qs : KPair_d M q s c) (hr : M.mem r A) (rt : KPair_d M r t e)
    (rq : Entry_d M r q T) :
    ∃ u v p y z, M.MemberSubset u d ∧ Join_d M s u v ∧ KPair_d M p v b ∧
      KPair_d M y t z ∧ M.mem y A ∧ Entry_d M y r T ∧ Entry_d M y p T ∧
      M.MemberSubset z b ∧ (M.MemberSubset t i → v = t) := by
  obtain ⟨st,ec,more⟩ := below_parts Z pos qs rt rq
  obtain_dep ⟨u,cut⟩ := KP.intersection_exists_d kp t d
  obtainₛ v,un := ⟪s ∪ u⟫
  have ud : M.MemberSubset u d := fun x hx => ((cut x).mp hx).2
  have vt : M.MemberSubset v t := fun x hx =>
    ((un x).mp hx).elim (st x) (fun h => ((cut x).mp h).1)
  have tv x (hx : M.mem x t) : M.mem x v ∨ M.mem x b := by
    rcases more x hx with xs | xc
    · exact .inl ((un x).mpr (.inl xs))
    exact (cover x xc).imp_left (fun xd => (un x).mpr (.inr ((cut x).mpr ⟨hx,xd⟩)))
  obtain_dep ⟨p,pv⟩ := (pairs).total v b
  have hp := (pos.1 p).mpr ⟨v,b,pv,front_stem Z hw pool hi part ud un⟩
  have dw x hx := pool.2.1 x (part.1 x hx)
  obtain_dep ⟨n,hn,dn⟩ := ZF.finite_nat_bound_l pairs zf hw ⟨i,hi,part.2.2.2.1⟩ dw
  have am : Almost M ω e b := by
    refine ⟨n,hn,fun x hx nx => ?_⟩
    exact (cover x (ec x hx)).resolve_left (fun xd =>
      KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem hn).transitive x (dn x xd) n nx))
  obtain_dep ⟨z,tail,ze,zb⟩ := trim Z hw (components Z pos rt hr) am
  obtain_dep ⟨y,yt⟩ := (pairs).total t z
  obtain ⟨hy,yr⟩ := tail_le Z pos hr rt yt ze tail.2.2.2.1
  refine ⟨u,v,p,y,z,ud,un,pv,yt,hy,yr,
    (pos.2.2.1 y p).mpr ⟨hy,hp,t,z,v,b,yt,pv,vt,zb,tv⟩,zb,?_⟩
  intro ti
  exact Z.1.eq_of_same_members v t (fun x => ⟨vt x,fun hx =>
    (tv x hx).resolve_right (fun xb => part.2.2.2.2.2.1 x xb (ti x hx))⟩)

end Mathias

end InfinitaryCombinatorics.CountableSupport
