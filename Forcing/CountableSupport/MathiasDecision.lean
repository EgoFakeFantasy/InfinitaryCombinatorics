import MathiasRejection

/-! Pure decisions in Mathias forcing for arbitrary internal open sets. -/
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

/-- Code the same test on every level. The actual candidates
are all internally finite sub-stems, including the empty choice. -/
theoremₛ rejection_rule (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top) (D : M.Domain) :
    ∃ R, Rule pairs ω R (fun _ => Reject_d M A T D) ∧
      ∀ i s a, Passed_d M R i s a → Reject_d M A T D s a := by
  obtainₛ Y,law := ⟪p ∈ A | ∃ t b, kpair_sat_l(p,t,b) ∧ stable_sat_l(A,T,D,t,b)⟫
  obtainₛ R,rows := ⟪ω × Y⟫ using pairs
  have read i s a (h : Passed_d M R i s a) : Stable_d M A T D s a := by
    obtain_dep ⟨p,ps,v,vp,hv⟩ := h
    obtain_dep ⟨_,_,_,hy,pair⟩ := (rows v).mp hv
    obtain ⟨rfl,rfl⟩ := pairs.injective vp pair
    obtain_dep ⟨_,_,_,p',good⟩ := (law p).mp hy
    obtain ⟨rfl,rfl⟩ := pairs.injective ps p'
    exact good
  have put i s b (hi : M.mem i ω) (pool : StemPool_d pairs ω s b)
      (good : Stable_d M A T D s b) : Passed_d M R i s b := by
    obtain_dep ⟨p,ps⟩ := (pairs).total s b
    obtain_dep ⟨v,vp⟩ := (pairs).total i p
    have hy := (law p).mpr ⟨(pos.1 p).mpr ⟨s,b,ps,pool⟩,s,b,ps,good⟩
    exact ⟨p,ps,v,vp,(rows v).mpr ⟨i,hi,p,hy,vp⟩⟩
  refine ⟨R,⟨?_,?_,?_⟩,fun i s a h => (read i s a h).1⟩
  · intro i s a hi pool no
    obtain_dep ⟨b,ba,big,ok⟩ := reject_next Z hw pos pool no
    exact ⟨b,ba,big,put i s b hi (shrink Z pool ba big) ok⟩
  · intro i s a b hi pool done ba big
    exact put i s b hi (shrink Z pool ba big) (stable_sub (read i s a done) ba)
  intro i j s a t b n _ _ _ done na st more ba _
  obtain ⟨base,none⟩ := read i s a done
  by_cases nt : M.mem n t
  · have ins : Insert_d M s n t := fun x =>
      ⟨more x,fun h => h.elim (st x) (fun eq => eq.symm ▸ nt)⟩
    rintro ⟨c,p,cb,hp,pt,yes⟩
    exact none ⟨n,na,c,fun x hx => ba x (cb x hx),t,p,ins,hp,pt,yes⟩
  have eq := Z.1.eq_of_same_members s t (fun x => ⟨st x,fun hx =>
    (more x hx).resolve_right (fun eq => nt (eq ▸ hx))⟩)
  subst t
  exact reject_sub base ba

/-- The pure-decision lemma for an arbitrary internal open set D.
The negative case eliminates all extensions, with arbitrary stems. -/
theoremₛ pure_decision (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (openSet : ∀ p q, M.mem p D → M.mem q A → Entry_d M q p T → M.mem q D)
    (hp : M.mem p A) (ps : KPair_d M p s a) :
    ∃ q c, M.mem q A ∧ KPair_d M q s c ∧ Entry_d M q p T ∧
      (Accept_d M A T D q ∨ ∀ r, M.mem r A → Entry_d M r q T → ¬ M.mem r D) := by
  have pool := components Z pos ps hp
  by_cases hit : ∃ b q, M.MemberSubset b a ∧ M.mem q A ∧ KPair_d M q s b ∧ Accept_d M A T D q
  · obtain_dep ⟨b,q,ba,hq,qs,yes⟩ := hit
    exact ⟨q,b,hq,qs,(tail_le Z pos hp ps qs ba (components Z pos qs hq).2.2.2.1).2,.inl yes⟩
  obtain_dep ⟨R,rule,no⟩ := rejection_rule Z hw pos D
  obtain_dep ⟨c,ca,big,stages⟩ := fusion Z hw rule pool
    (fun _ _ _ _ sub _ => reject_sub hit sub)
  obtain_dep ⟨q,qs⟩ := (pairs).total s c
  obtain ⟨hq,qp⟩ := tail_le Z pos hp ps qs ca big
  refine ⟨q,c,hq,qs,qp,.inr ?_⟩
  intro r hr rq rd
  obtain_dep ⟨t,e,rt,w⟩ := (pos.1 r).mp hr
  obtain_dep ⟨i,hi,ti⟩ := ZF.finite_nat_bound_l pairs zf hw w.2.2.1 w.1
  obtain_dep ⟨d,b,part,cover⟩ := stages i hi
  obtain_dep ⟨u,v,_,y,z,ud,join,_,yt,hy,yr,_,zb,eq⟩ :=
    align Z hw pos pool hi part cover qs hr rt rq
  have same := eq ti
  subst v
  have reject := no i t b (part.2.2.2.2.2.2 u t ud join)
  have yd := openSet r y rd hy yr
  exact reject ⟨z,y,zb,hy,yt,fun x hx xy => ⟨x,hx,(order_top Z hw pos).1.1 x hx,
    openSet y x yd hx xy⟩⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
